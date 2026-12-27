import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s17833 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 9371927861033094037534) (lf 548875) (lf 548875)) (node (lf 16845873339) (lf 1125984577426128922) (lf 16845873339) (lf 16845873339)) (lf 16443580645) (lf 3522881)) (node (node (lf 102815008792731) (lf 111061479538700) (lf 102815008792731) (lf 102815008792731)) (node (lf 2105529) (lf 134153975529546) (lf 2105529) (lf 2105529)) (lf 16846348531) (lf 3539321)) (node (node (lf 1044936280432255142) (lf 137449758998596) (lf 1044936280432255142) (lf 1044936280432255142)) (lf 1522266157846519874) (lf 69827377979451) (lf 981886979388424227)) (node (node (lf 133053390700723) (lf 884748) (lf 133053390700723) (lf 133053390700723)) (lf 138003407790235) (lf 3514795) (lf 7822131141761518780444))) (node (node (node (lf 9887797121271134789642) (lf 9372080991117006307372) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 8389107757) (lf 16375513124) (lf 8389107757) (lf 8389107757)) (lf 132506789388457) (lf 3277139)) (node (node (lf 2080595983) (lf 1044923633766301710) (lf 2080595983) (lf 2080595983)) (node (lf 127557846040777) (lf 137455329034356) (lf 127557846040777) (lf 127557846040777)) (lf 139104933028053) (lf 3506559)) (node (node (lf 1433647) (lf 115459526328402) (lf 1433647) (lf 1433647)) (lf 14832804051) (lf 1135045111048782010) (lf 981902372551442467)) (node (node (lf 3691405351) (lf 9224119712466432475150) (lf 3691405351) (lf 3691405351)) (lf 14832804045) (lf 3490073) (lf 7379535384781250838556))) (node (node (node (lf 936845490254913678) (lf 8043681238323460374586) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 4228309023) (lf 137450094542886) (lf 4228309023) (lf 4228309023)) (lf 68726792478765) (lf 3195235)) (node (node (lf 1319057) (lf 91262015537185) (lf 1319057) (lf 1319057)) (lf 14631403723) (lf 66528440148023) (lf 837756396606275614)) (node (node (lf 105015105872015) (lf 294920) (lf 105015105872015) (lf 105015105872015)) (lf 5973385289) (lf 1153060609204125884) (lf 6862891436130552741904)) (node (node (lf 1107989974287311014) (lf 945840589646364698) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 17114587355) (lf 3227943) (lf 9371927859933582409756))) (node (node (node (lf 1253401) (lf 9150666042126304673878) (lf 1253401) (lf 1253401)) (node (lf 516153) (lf 14093533252) (lf 516153) (lf 516153)) (lf 17114456239) (lf 3506545)) (node (node (lf 1035927981531660455) (lf 1157559255793827878) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 5436465225) (lf 9372058511608756486326) (lf 981879282806915107)) (node (node (lf 11879686313) (lf 945833992576417804) (lf 11879686313) (lf 11879686313)) (lf 67626206978075) (lf 2105593) (lf 6862900447727854010392)) (node (node (lf 12416622761) (lf 945840589646626842) (lf 12416622761) (lf 12416622761)) (lf 1810649) (lf 3227955) (lf 7822257243650597011486)))) (node (node (node (node (lf 40134926016521) (lf 8043618178033072422952) (lf 40134926016521) (lf 40134926016521)) (node (lf 16845856947) (lf 945847186716147748) (lf 16845856947) (lf 16845856947)) (lf 15638257831) (lf 3260741)) (node (node (lf 119857371906203) (lf 137449758998540) (lf 119857371906203) (lf 119857371906203)) (node (lf 9445588753034933305504) (lf 14093746258) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 16846315699) (lf 3277179)) (node (node (lf 12483674284) (lf 14093918290) (lf 12483674284) (lf 12483674284)) (lf 133055269994707) (lf 69827243630683) (lf 1117002666804314179)) (node (node (lf 11363464596172608782372) (lf 1044950569250865164) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 9224371956933029609626) (lf 3211535) (lf 9150296715071022415900))) (node (node (node (lf 43433863553039) (lf 8043618184630142189620) (lf 43433863553039) (lf 43433863553039)) (node (lf 12685107357) (lf 1126010965704917028) (lf 12685107357) (lf 12685107357)) (lf 132506789159081) (lf 3473749)) (node (node (lf 999887088878043278) (lf 1107974028549603342) (lf 999887088878043278) (lf 999887088878043278)) (lf 58829979623499) (lf 139104664461525) (lf 927820693310562320)) (node (node (lf 1360121175547961358) (lf 134151224066156) (lf 1360121175547961358) (lf 1360121175547961358)) (lf 7986667603) (lf 68727732084829) (lf 1080983764853276707)) (node (node (lf 7986405415) (lf 115458251046926) (lf 7986405415) (lf 7986405415)) (lf 1826911) (lf 3277083) (lf 8855274910680699322396))) (node (node (node (lf 1482909) (lf 8855419042361449857082) (lf 1482909) (lf 1482909)) (node (lf 8523341855) (lf 11945934898) (lf 8523341855) (lf 8523341855)) (lf 62129722466349) (lf 3342691)) (node (node (lf 29140078370853) (lf 1056804) (lf 29140078370853) (lf 29140078370853)) (lf 42336231399437) (lf 1684415537855774774) (lf 963857187447791646)) (node (node (lf 3288719405) (lf 13556596744) (lf 3288719405) (lf 3288719405)) (lf 8120901657) (lf 115457138711704186634616894) (lf 7526983229984559317008)) (node (node (lf 3825655849) (lf 6567788572444494970906) (lf 3825655849) (lf 3825655849)) (lf 14967038111) (lf 3424553) (lf 7527046288075924013086))) (node (node (node (lf 32437673631771) (lf 88520216551438) (lf 32437673631771) (lf 32437673631771)) (node (lf 96718788214909369626001440) (lf 16509747268) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 139654084542638) (lf 3309941)) (node (node (lf 26940786663461) (lf 97867339956274) (lf 26940786663461) (lf 26940786663461)) (lf 5436416017) (lf 113643749955258445950812216) (lf 1135001672419401772)) (node (node (lf 16174686377) (lf 10334978060) (lf 16174686377) (lf 16174686377)) (lf 50033349713947) (lf 3195139) (lf 7527055291976643887128)) (node (node (lf 16711622825) (lf 1107970178647883802) (lf 16711622825) (lf 16711622825)) (lf 1777873) (lf 3391797) (lf 9150422816960100646942)))) (node (node (node (node (lf 1812062219) (lf 8855401018067335692328) (lf 1812062219) (lf 1812062219)) (node (lf 4094124085) (lf 11945787428) (lf 4094124085) (lf 4094124085)) (lf 1908841) (lf 3539273)) (node (node (lf 1286173) (lf 78073982910478) (lf 1286173) (lf 1286173)) (node (lf 11953868503918762827842) (lf 15570141288) (lf 11953868503918762827842) (lf 11953868503918762827842)) (lf 68727597867061) (lf 3473789)) (node (node (lf 1417261) (lf 1056876) (lf 1417261) (lf 1417261)) (lf 48933972369477) (lf 13946306041455445753914) (lf 1080976068271767587)) (node (node (lf 11363716799950966136868) (lf 747675606019506190) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 8389369941) (lf 3490065) (lf 8043537106642709839900))) (node (node (node (lf 95668115996815) (lf 8855337975369133785142) (lf 95668115996815) (lf 95668115996815)) (node (lf 12684992669) (lf 11140628518) (lf 12684992669) (lf 12684992669)) (lf 9150634525732254580904) (lf 3375457)) (node (node (lf 1318945) (lf 88521021358106) (lf 1318945) (lf 1318945)) (lf 58829979607051) (lf 9298276040563618513076) (lf 783709902542848024)) (node (node (lf 11879702671) (lf 78067741605896) (lf 11879702671) (lf 11879702671)) (lf 122060287959250) (lf 68727329366109) (lf 1117024657037197379)) (node (node (lf 135802102669479) (lf 135249460641806) (lf 135802102669479) (lf 135802102669479)) (lf 6376087583) (lf 3178789) (lf 8043681221830785957916))) (node (node (node (lf 3691241497) (lf 9298276008120105762874) (lf 3691241497) (lf 3691241497)) (node (lf 17114325179) (lf 111062620389426) (lf 17114325179) (lf 17114325179)) (lf 13429788191944845393964) (lf 3244397)) (node (node (lf 1368103) (lf 17247862820) (lf 1368103) (lf 1368103)) (lf 1695823) (lf 140204310421719) (lf 900812289283219496)) (node (node (lf 3288702993) (lf 16375513096) (lf 3288702993) (lf 3288702993)) (lf 14564384921) (lf 17114783967) (lf 8043618164838932889616)) (node (node (lf 8120639541) (lf 9002758790178584969242) (lf 8120639541) (lf 8120639541)) (lf 778321) (lf 3440941) (lf 6862999530218191224862))) (node (node (node (lf 50031738724379) (lf 115459526115336) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564833) (lf 1126010965704917060) (lf 1564833) (lf 1564833)) (lf 13577380161131920359472) (lf 3309943)) (node (node (lf 57727649128487) (lf 17248436274) (lf 57727649128487) (lf 57727649128487)) (lf 14027432137) (lf 136905775456441) (lf 963865983540813870)) (node (node (lf 1378131176279400482) (lf 11140382732) (lf 1378131176279400482) (lf 1378131176279400482)) (lf 121510733439179) (lf 3260675) (lf 6346391615862070296604)) (node (node (lf 67624059232283) (lf 127553684439066) (lf 67624059232283) (lf 67624059232283)) (lf 1712289) (lf 3359035) (lf 7896125284738862252062)))) (node (node (node (node (lf 42333143965709) (lf 9371765739143089799212) (lf 42333143965709) (lf 42333143965709)) (node (lf 4094074925) (lf 13556596772) (lf 4094074925) (lf 4094074925)) (lf 66527500509225) (lf 3490127)) (node (node (lf 10478164998020239958028) (lf 9530515470) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1646665) (lf 16375513196) (lf 1646665) (lf 1646665)) (lf 1675407238955171892) (lf 3383707)) (node (node (lf 11068316686594672459788) (lf 17249026170) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 12544308438262711230546) (lf 140204578660539) (lf 963883575726948419)) (node (node (lf 16443187381) (lf 6567788565847425204238) (lf 16443187381) (lf 16443187381)) (lf 14832853205) (lf 3293463) (lf 6862999529118679597084))) (node (node (node (lf 26939175854093) (lf 9150666024534118629430) (lf 26939175854093) (lf 26939175854093)) (node (lf 4228341807) (lf 127554489745446) (lf 4228341807) (lf 4228341807)) (lf 7315742795) (lf 3490145)) (node (node (lf 270353) (lf 945844442769276954) (lf 270353) (lf 270353)) (lf 99740291233317385788735498) (lf 9298276040562678857908) (lf 837755297094647836)) (node (node (lf 1433767) (lf 78072573444104) (lf 1433767) (lf 1433767)) (lf 135254830145746) (lf 1153060609606975708) (lf 1135043453861691459)) (node (node (lf 855785096552530086) (lf 801725399423025178) (lf 855785096552530086) (lf 855785096552530086)) (lf 6375989279) (lf 3309861) (lf 8043744272225569259548))) (node (node (node (lf 152835740385304) (lf 9372026963314640552008) (lf 152835740385304) (lf 152835740385304)) (node (lf 12819226783) (lf 134152364916786) (lf 12819226783) (lf 12819226783)) (lf 16174932143) (lf 3375473)) (node (node (lf 1324087979945549858) (lf 909818394999078950) (lf 1324087979945549858) (lf 1324087979945549858)) (lf 14966972619) (lf 9372063017957968363702) (lf 1134999473396146216)) (node (node (lf 7583703057) (lf 693632409685573644) (lf 7583703057) (lf 7583703057)) (lf 14564270233) (lf 1056889) (lf 5829873772398985314328)) (node (node (lf 12416639157) (lf 801725403315453978) (lf 12416639157) (lf 12416639157)) (lf 1827037) (lf 3457327) (lf 8043600158137004769310))) (node (node (node (lf 10404224882845128286218) (lf 88520215609356) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1548449) (lf 137447141638212) (lf 1548449) (lf 1548449)) (lf 16577896691) (lf 3424633)) (node (node (lf 89462576903014139050622984) (lf 1125997774183022642) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1728595) (lf 9445854496202495295672) (lf 927841584031490102)) (node (node (lf 102266796671155) (lf 7248314380) (lf 102266796671155) (lf 102266796671155)) (lf 122610245001371) (lf 3326211) (lf 6862900449926877265948)) (node (node (lf 11585104751533025091634) (lf 137449289236506) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 1892581) (lf 3408193) (lf 8043744273325080887326))))) (node (node (node (node (node (lf 141841429446666) (lf 7379517376979811090472) (lf 141841429446666) (lf 141841429446666)) (node (lf 12819325107) (lf 9224470999834437779482) (lf 12819325107) (lf 12819325107)) (lf 16376463589) (lf 3547567)) (node (node (lf 120409073885339) (lf 115459526115340) (lf 120409073885339) (lf 120409073885339)) (node (lf 1450145) (lf 135253487173706) (lf 1450145) (lf 1450145)) (lf 16577880275) (lf 3187075)) (node (node (lf 127555698294953) (lf 13557309514) (lf 127555698294953) (lf 127555698294953)) (lf 120410953392339) (lf 68727732002907) (lf 1135009369000796218)) (node (node (lf 1482805) (lf 16375513100) (lf 1482805) (lf 1482805)) (lf 9224371956933029675210) (lf 3547567) (lf 7895918118056491204636))) (node (node (node (lf 1171471) (lf 8043618181331607306286) (lf 1171471) (lf 1171471)) (node (lf 8389107741) (lf 16509747236) (lf 8389107741) (lf 8389107741)) (lf 128108474212521) (lf 3293523)) (node (node (lf 4228112411) (lf 88520216379406) (lf 4228112411) (lf 4228112411)) (node (lf 127557846040777) (lf 137455463252086) (lf 127557846040777) (lf 127557846040777)) (lf 139104933028021) (lf 3539327)) (node (node (lf 11142112670088899641358) (lf 1157560358258262098) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 16443416787) (lf 1144052310303523002) (lf 1135024762163740707)) (node (node (lf 65424633258023) (lf 97866064740366) (lf 65424633258023) (lf 65424633258023)) (lf 16980353229) (lf 3522841) (lf 7600896313666168111132))) (node (node (node (lf 936845490254913678) (lf 8043708259921224646714) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 8523341879) (lf 945847188461338662) (lf 8523341879) (lf 8523341879)) (lf 59930564993069) (lf 3228003)) (node (node (lf 303139) (lf 91268122460196) (lf 303139) (lf 303139)) (lf 14631420107) (lf 69826975031351) (lf 900806791725080606)) (node (node (lf 12819226791) (lf 11140382728) (lf 12819226791) (lf 12819226791)) (lf 8120901717) (lf 2089087) (lf 8043483056850111528976)) (node (node (lf 1107989974220161190) (lf 84669643391002) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 14967070879) (lf 3260711) (lf 6862945487022662680606))) (node (node (node (lf 10330573028833030774792) (lf 9298239996915272777818) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 516145) (lf 15570108484) (lf 516145) (lf 516145)) (lf 139654084739278) (lf 3539313)) (node (node (lf 126455515512999) (lf 1157560355305472038) (lf 126455515512999) (lf 126455515512999)) (lf 7583965263) (lf 66528440393833) (lf 1080958476085461027)) (node (node (lf 11879686289) (lf 1044913185854963724) (lf 11879686289) (lf 11879686289)) (lf 52232909840411) (lf 2105585) (lf 7526983234382605828120)) (node (node (lf 12416622745) (lf 1044919782925172762) (lf 12416622745) (lf 12416622745)) (lf 1810641) (lf 3277107) (lf 7896044219945569435678)))) (node (node (node (node (lf 1006739467) (lf 7896107275837910876200) (lf 1006739467) (lf 1006739467)) (node (lf 138001260109979) (lf 1098969576328445988) (lf 138001260109979) (lf 138001260109979)) (lf 2023655) (lf 3293509)) (node (node (lf 981886983952629915) (lf 725164211931660302) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 565315) (lf 134154512400466) (lf 565315) (lf 565315)) (lf 16309182643) (lf 3342715)) (node (node (lf 1425580) (lf 17248698450) (lf 1425580) (lf 1425580)) (lf 133055538430163) (lf 69827243630651) (lf 1135017065582231619)) (node (node (lf 93091568025198314593337380) (lf 693632410356760590) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 6241869909) (lf 3244303) (lf 9297870667660967264284))) (node (node (node (lf 43433863667727) (lf 9371864822732938641460) (lf 43433863667727) (lf 43433863667727)) (node (lf 16980091067) (lf 1126015363751493668) (lf 16980091067) (lf 16980091067)) (lf 136904835670185) (lf 3539285)) (node (node (lf 999903581619609754) (lf 1125988427059118094) (lf 999903581619609754) (lf 999903581619609754)) (lf 50032947060747) (lf 139104664461493) (lf 981863889644052496)) (node (node (lf 11142112670088899641358) (lf 137449758998636) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 135804250415315) (lf 68727732084797) (lf 1117012562409111587)) (node (node (lf 93696104730989123407855654) (lf 127552879132686) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 6376087639) (lf 3293467) (lf 9150422815860589019164))) (node (node (node (lf 1745053) (lf 9150566947541339553850) (lf 1745053) (lf 1745053)) (node (lf 12819325111) (lf 909824986230325298) (lf 12819325111) (lf 12819325111)) (lf 68726792233005) (lf 3211625)) (node (node (lf 1315075283132653602) (lf 111061479538724) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 59928551710733) (lf 140204444672215) (lf 981871586225446942)) (node (node (lf 3288719401) (lf 14093533192) (lf 3288719401) (lf 3288719401)) (lf 14564384981) (lf 14093889002893577273406) (lf 8043492064049366286352)) (node (node (lf 3825655833) (lf 747682205102555162) (lf 3825655833) (lf 3825655833)) (lf 14966972575) (lf 3457321) (lf 8043555122140730982430))) (node (node (node (lf 50029859676187) (lf 137449759055994) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564861) (lf 16778215492) (lf 1564861) (lf 1564861)) (lf 139653413453998) (lf 3211639)) (node (node (lf 31338833174565) (lf 11945787425) (lf 31338833174565) (lf 31338833174565)) (lf 7583965201) (lf 113643749955258445145505848) (lf 1144008871808360492)) (node (node (lf 16174686353) (lf 1044919782924828684) (lf 16174686353) (lf 16174686353)) (lf 67626072694811) (lf 3219847) (lf 8043618169236979400728)) (node (node (lf 16711622809) (lf 1125984577425801242) (lf 16711622809) (lf 16711622809)) (lf 2105561) (lf 3424565) (lf 9297996769550045495326)))) (node (node (node (node (lf 5033287691) (lf 9150548923247225389096) (lf 5033287691) (lf 5033287691)) (node (lf 4094124077) (lf 557092) (lf 4094124077) (lf 4094124077)) (lf 66528037642313) (lf 3244363)) (node (node (lf 33537051025421) (lf 747686058359308302) (lf 33537051025421) (lf 33537051025421)) (node (lf 1459208065542299714) (lf 134155988795496) (lf 1459208065542299714) (lf 1459208065542299714)) (lf 66528305913909) (lf 3506557)) (node (node (lf 26941055082509) (lf 2105452) (lf 26941055082509) (lf 26941055082509)) (lf 51132995625029) (lf 13946297033705294348346) (lf 1080976068271767619)) (node (node (lf 12416622771) (lf 9529753614) (lf 12416622771) (lf 12416622771)) (lf 6241820701) (lf 3522833) (lf 8043555121041219354652))) (node (node (node (lf 927837191354318991) (lf 9150485880549023481910) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16980091053) (lf 1107976775717650470) (lf 16980091053) (lf 16980091053)) (lf 9150666052579047833768) (lf 3408225)) (node (node (lf 270367) (lf 10805788698) (lf 270367) (lf 270367)) (lf 99739700883462732043010058) (lf 9298276040563618382004) (lf 927825091357073432)) (node (node (lf 1450159) (lf 78069889089544) (lf 1450159) (lf 1450159)) (lf 1108007568621101266) (lf 68727329366077) (lf 1135039055815114787)) (node (node (lf 105015642841255) (lf 137448483930126) (lf 105015642841255) (lf 105015642841255)) (lf 6376054863) (lf 3195173) (lf 9371864809538799108124))) (node (node (node (lf 5838725145) (lf 9372080998813587701818) (lf 5838725145) (lf 5838725145)) (node (lf 12819292335) (lf 115460666966066) (lf 12819292335) (lf 12819292335)) (lf 17114734823) (lf 3309933)) (node (node (lf 30239724216359) (lf 1157522971909570598) (lf 30239724216359) (lf 30239724216359)) (lf 44535523139599) (lf 140204310421687) (lf 981877083783626787)) (node (node (lf 7583703085) (lf 16778215432) (lf 7583703085) (lf 7583703085)) (lf 14564368585) (lf 9445881521099733975230) (lf 9371864802941729341456)) (node (node (lf 3825541145) (lf 9224119719063502241818) (lf 3825541145) (lf 3825541145)) (lf 761945) (lf 3359023) (lf 8043591150937750011934))) (node (node (node (lf 32437673615371) (lf 10805411848) (lf 32437673615371) (lf 32437673615371)) (node (lf 2105535) (lf 115455969345604) (lf 2105535) (lf 2105535)) (lf 16175145169) (lf 3342711)) (node (node (lf 57728185999399) (lf 909824992068845618) (lf 57728185999399) (lf 57728185999399)) (lf 16174948557) (lf 9445854497302812360888) (lf 981880382318559267)) (node (node (lf 1378133375302656034) (lf 11945787404) (lf 1378133375302656034) (lf 1378133375302656034)) (lf 138003542139091) (lf 3285391) (lf 6420178592157042720796)) (node (node (lf 67624193450011) (lf 10335649818) (lf 67624193450011) (lf 67624193450011)) (lf 9445732885817342951584) (lf 3391803) (lf 8043699237328807100446)))) (node (node (node (node (lf 42334217707533) (lf 8043618180232095678508) (lf 42334217707533) (lf 42334217707533)) (node (lf 4094074909) (lf 14093533220) (lf 4094074909) (lf 4094074909)) (lf 1621361843598065704) (lf 3162451)) (node (node (lf 12684861595) (lf 17248141326) (lf 12684861595) (lf 12684861595)) (node (lf 57729259970569) (lf 16509747308) (lf 57729259970569) (lf 57729259970569)) (lf 139104664576213) (lf 3408255)) (node (node (lf 11068532865974057410596) (lf 945866983227408458) (lf 11068532865974057410596) (lf 11068532865974057410596)) (lf 12544308438262711230532) (lf 1144052860663513306) (lf 981897974504865827)) (node (node (lf 1098981675520925874) (lf 747675608032788494) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 14832853197) (lf 3326231) (lf 8043591149838238384156))) (node (node (node (lf 82209907429036952849072140) (lf 9372026953419035902006) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4228341791) (lf 11140956198) (lf 4228341791) (lf 4228341791)) (lf 8255266891) (lf 3514795)) (node (node (lf 1319071) (lf 1157540563290570778) (lf 1319071) (lf 1319071)) (lf 120410416455883) (lf 2023543) (lf 981870486713819164)) (node (node (lf 12819226767) (lf 1125977980355592200) (lf 12819226767) (lf 12819226767)) (lf 5973401685) (lf 1153060609606975676) (lf 1144052852273938499)) (node (node (lf 9076653869361651925158) (lf 84666959036442) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 8523603999) (lf 3326245) (lf 8855419025868775440412))) (node (node (node (lf 152837887868952) (lf 9372062992111659581512) (lf 152837887868952) (lf 152837887868952)) (node (lf 17114325167) (lf 135251876560946) (lf 17114325167) (lf 17114325167)) (lf 17114652879) (lf 3408241)) (node (node (lf 1324087980348203042) (lf 945847192018108454) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 13893197967) (lf 9372063017957968232630) (lf 1144006672785104936)) (node (node (lf 11879702701) (lf 78069889089548) (lf 11879702701) (lf 11879702701)) (lf 16711884953) (lf 1056881) (lf 6862891440528599253016)) (node (node (lf 12416639145) (lf 9224173762259030786074) (lf 12416639145) (lf 12416639145)) (lf 1827033) (lf 3506479) (lf 7379535385880762466334))) (node (node (node (lf 10404368998033204142090) (lf 88521021014028) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 2105533) (lf 115462277578826) (lf 2105533) (lf 2105533)) (lf 16846332147) (lf 3449251)) (node (node (lf 89464347826477860678582308) (lf 1318980) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 50033618231379) (lf 2056315) (lf 981884780365135907)) (node (node (lf 1089973376620331187) (lf 13556596748) (lf 1089973376620331187) (lf 1089973376620331187)) (lf 138003407855819) (lf 3350935) (lf 7379409283991684235292)) (node (node (lf 12685107379) (lf 1044919783193903130) (lf 12685107379) (lf 12685107379)) (lf 1990885) (lf 3440961) (lf 8855419026968287068190))))) (node (node (node (node (node (lf 22541666230281) (lf 8855256902879259574312) (lf 22541666230281) (lf 22541666230281)) (node (lf 16845889723) (lf 11140382756) (lf 16845889723) (lf 16845889723)) (lf 1908967) (lf 3178821)) (node (node (lf 120409073901723) (lf 141301337702412) (lf 120409073901723) (lf 120409073901723)) (node (lf 2105521) (lf 137452510462026) (lf 2105521) (lf 2105521)) (lf 16577880243) (lf 3219847)) (node (node (lf 12550791341) (lf 17248632906) (lf 12550791341) (lf 12550791341)) (lf 133605361361107) (lf 68727732002875) (lf 981894675969933347)) (node (node (lf 31339638579237) (lf 16509747212) (lf 31339638579237) (lf 31339638579237)) (lf 8191345281055680184474) (lf 3178765) (lf 8043492070646436053020))) (node (node (node (lf 25840603766799) (lf 9297996778346138517550) (lf 25840603766799) (lf 25840603766799)) (node (lf 12685107381) (lf 16778215460) (lf 12685107381) (lf 12685107381)) (lf 136905372803273) (lf 3342675)) (node (node (lf 6375596059) (lf 141296774512654) (lf 6375596059) (lf 6375596059)) (lf 127557846040777) (lf 136905641205973) (lf 711647910458277904)) (node (node (lf 1360121175547961382) (lf 1126015366369067090) (lf 1360121175547961382) (lf 1360121175547961382)) (lf 1098999269854716114) (lf 2072701) (lf 1135024762163740739)) (node (node (lf 7986405427) (lf 9530015758) (lf 7986405427) (lf 7986405427)) (lf 14832738461) (lf 3195163) (lf 7822257242551085383708))) (node (node (node (lf 114361021759633) (lf 8043735281518988918842) (lf 114361021759633) (lf 114361021759633)) (node (lf 4228243487) (lf 9002956955159259398182) (lf 4228243487) (lf 4228243487)) (lf 68727060930637) (lf 3260771)) (node (node (lf 319523) (lf 294945) (lf 319523) (lf 319523)) (lf 1679437) (lf 1684415537923153974) (lf 927828389891956766)) (node (node (lf 11745419407) (lf 11945787400) (lf 11745419407) (lf 11745419407)) (lf 5973385241) (lf 14093889002893577470046) (lf 6346391609265000529936)) (node (node (lf 1515577) (lf 1098962979258662938) (lf 1515577) (lf 1515577)) (lf 14967038159) (lf 3309863) (lf 8043537107742221467678))) (node (node (node (lf 118759605141657) (lf 9372081016405773746266) (lf 118759605141657) (lf 118759605141657)) (node (lf 1056831) (lf 884804) (lf 1056831) (lf 1056831)) (lf 139654084739246) (lf 3178869)) (node (node (lf 126456052433063) (lf 1125991177113255974) (lf 126456052433063) (lf 126456052433063)) (lf 5436465169) (lf 66528440393817) (lf 1080958476085649452)) (node (node (lf 16174686381) (lf 78072573444108) (lf 16174686381) (lf 16174686381)) (lf 67626341195803) (lf 3162371) (lf 8043492068447412797464)) (node (node (lf 16711622837) (lf 84669643653146) (lf 16711622837) (lf 16711622837)) (lf 2105565) (lf 3309875) (lf 8043618172535514284062)))) (node (node (node (node (lf 1812045835) (lf 9371846801737359360040) (lf 1812045835) (lf 1812045835)) (node (lf 16845856923) (lf 1107976775717404708) (lf 16845856923) (lf 16845856923)) (lf 1892519) (lf 3342661)) (node (node (lf 119859250954395) (lf 78067741761550) (lf 119859250954395) (lf 119859250954395)) (node (lf 614467) (lf 135254024044626) (lf 614467) (lf 614467)) (lf 2007157) (lf 3391869)) (node (node (lf 1523884) (lf 17248878696) (lf 1523884) (lf 1523884)) (lf 133055538446547) (lf 69827243499579) (lf 1144024264971190339)) (node (node (lf 11363716799950966136882) (lf 6125012664882062114830) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 8389369947) (lf 3440913) (lf 9371657643955939688476))) (node (node (node (lf 9961593105864873598986) (lf 8043618185729653817398) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12685058221) (lf 97867675353126) (lf 12685058221) (lf 12685058221)) (lf 9150666052579048063176) (lf 3391835)) (node (node (lf 8191210140627843104910) (lf 747686059164614682) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 58829040082955) (lf 139104664330421) (lf 1134986279256612880)) (node (node (lf 1360121175480778766) (lf 1157562559697469558) (lf 1360121175480778766) (lf 1360121175480778766)) (lf 135804653068499) (lf 68727732019293) (lf 1135026961187029027)) (node (node (lf 101717107957927) (lf 9530343438) (lf 101717107957927) (lf 101717107957927)) (lf 6376087631) (lf 3391773) (lf 9297996768450533867548))) (node (node (node (lf 1745077) (lf 9298140900131284402234) (lf 1745077) (lf 1745077)) (node (lf 12819325103) (lf 97863783186482) (lf 12819325103) (lf 12819325103)) (lf 13429788193594314408012) (lf 3309929)) (node (node (lf 1315079681179164706) (lf 115459526115364) (lf 1315079681179164706) (lf 1315079681179164706)) (lf 59928551661581) (lf 140204444672183) (lf 981871586225709086)) (node (node (lf 3288719377) (lf 15570108424) (lf 3288719377) (lf 3288719377)) (lf 14564384969) (lf 14093889002893308837950) (lf 7527046280379342618640)) (node (node (lf 3825639465) (lf 91269800181786) (lf 3825639465) (lf 3825639465)) (lf 17114587295) (lf 3506473) (lf 6862972508620426952734))) (node (node (node (lf 32437539397643) (lf 10804822024) (lf 32437539397643) (lf 32437539397643)) (node (lf 1564857) (lf 945866977925742660) (lf 1564857) (lf 1564857)) (lf 1974385) (lf 3252619)) (node (node (lf 22542605918217) (lf 11946696754) (lf 22542605918217) (lf 22542605918217)) (lf 14027448525) (lf 113643749955257345633878072) (lf 819750794189783086)) (node (node (lf 1466419) (lf 91262015537164) (lf 1466419) (lf 1466419)) (lf 67626072629275) (lf 3227907) (lf 8043699234030272217112)) (node (node (lf 1531963) (lf 111061009776666) (lf 1531963) (lf 1531963)) (lf 1777825) (lf 3424567) (lf 9371783745845017919518)))) (node (node (node (node (lf 5033385995) (lf 9372026945722454507560) (lf 5033385995) (lf 5033385995)) (node (lf 4094124061) (lf 111055641018404) (lf 4094124061) (lf 4094124061)) (lf 66528037642281) (lf 3293515)) (node (node (lf 51129237069837) (lf 88520216051726) (lf 51129237069837) (lf 51129237069837)) (node (lf 1459212463588810818) (lf 135255500439656) (lf 1459212463588810818) (lf 1459212463588810818)) (lf 68727329169461) (lf 3539325)) (node (node (lf 59927477723173) (lf 17248977012) (lf 59927477723173) (lf 59927477723173)) (lf 64327135158341) (lf 13946306040904549089338) (lf 1135019264605519907)) (node (node (lf 12685058227) (lf 945833992576598030) (lf 12685058227) (lf 12685058227)) (lf 6241755165) (lf 3211543) (lf 6862972507520915324956))) (node (node (node (lf 113261375897743) (lf 9150548930943806783542) (lf 113261375897743) (lf 113261375897743)) (node (lf 16980091037) (lf 111061815083046) (lf 16980091037) (lf 16980091037)) (lf 9150666052578913616040) (lf 3440993)) (node (node (lf 270365) (lf 17248239642) (lf 270365) (lf 270365)) (lf 99740291179273090748661770) (lf 9150688575524852891828) (lf 981868287690563608)) (node (node (lf 12819226791) (lf 9529573384) (lf 12819226791) (lf 12819226791)) (lf 135254427492562) (lf 114852675792889672658288700) (lf 1135039055815114819)) (node (node (lf 135801968418983) (lf 945833994321805326) (lf 135801968418983) (lf 135801968418983)) (lf 8523604055) (lf 3227941) (lf 8043708243428550230044))) (node (node (node (lf 5838921753) (lf 8855401035659521736776) (lf 5838921753) (lf 5838921753)) (node (lf 12819292319) (lf 127555295051826) (lf 12819292319) (lf 12819292319)) (lf 17114734799) (lf 3342701)) (node (node (lf 10846928735012546469922) (lf 91270270189606) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 1504253957957607438) (lf 140204310192311) (lf 1080956277062393896)) (node (node (lf 3288670225) (lf 1098989367538040840) (lf 3288670225) (lf 3288670225)) (lf 16711885013) (lf 1056895) (lf 9372026932528314974224)) (node (node (lf 8120639529) (lf 801725400631099418) (lf 8120639529) (lf 8120639529)) (lf 1056857) (lf 3408175) (lf 6863008537417445982238))) (node (node (node (lf 50029859659787) (lf 17247862792) (lf 50029859659787) (lf 50029859659787)) (node (lf 1548473) (lf 1108000964973576260) (lf 1548473) (lf 1548473)) (lf 16175145137) (lf 3375481)) (node (node (lf 57727112241161) (lf 945853789087875122) (lf 57727112241161) (lf 57727112241161)) (lf 14027432081) (lf 9445854497302812229816) (lf 1135002771931029550)) (node (node (lf 1378133375436873762) (lf 557068) (lf 1378133375436873762) (lf 1378133375436873762)) (lf 122610245066955) (lf 3293443) (lf 6641539521041959993372)) (node (node (lf 67623924949019) (lf 134150754304026) (lf 67623924949019) (lf 67623924949019)) (lf 876611) (lf 3350935) (lf 8043708244528061857822)))) (node (node (node (node (lf 42334217805837) (lf 9371864818334892130348) (lf 42334217805837) (lf 42334217805837)) (node (lf 8389107765) (lf 15570108452) (lf 8389107765) (lf 8389107765)) (lf 132506789404873) (lf 3195219)) (node (node (lf 990895282853224602) (lf 909815644944941070) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12101532535098593321028) (lf 16778215532) (lf 12101532535098593321028) (lf 12101532535098593321028)) (lf 139104664576181) (lf 3441023)) (node (node (lf 11068532865974057410572) (lf 111061479817290) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 134704738771155) (lf 1144052860663513274) (lf 1144027563506122819)) (node (node (lf 1499191) (lf 91268994875406) (lf 1499191) (lf 1499191)) (lf 16980353243) (lf 3408153) (lf 6863008536317934354460))) (node (node (node (lf 82209907429036952849072136) (lf 9298276005921082507318) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8523341883) (lf 134151559610406) (lf 8523341883) (lf 8523341883)) (lf 68727060930667) (lf 3539297)) (node (node (lf 1319069) (lf 1157560354500165658) (lf 1319069) (lf 1319069)) (lf 119860593524939) (lf 69827109511255) (lf 756691603313459230)) (node (node (lf 1564847) (lf 10334978056) (lf 1564847) (lf 1564847)) (lf 5973401673) (lf 9445872513900345000124) (lf 7526956208386795044880)) (node (node (lf 1107989974287311026) (lf 10335059994) (lf 1107989974287311026) (lf 1107989974287311026)) (lf 14967070935) (lf 3162407) (lf 9150566931048665137180))) (node (node (node (lf 152837888065560) (lf 9372026965513663807564) (lf 152837888065560) (lf 152837888065560)) (node (lf 17114325151) (lf 137450899849266) (lf 17114325151) (lf 17114325151)) (lf 17114652847) (lf 3457393)) (node (node (lf 100617059377319) (lf 1157540564095877158) (lf 100617059377319) (lf 100617059377319)) (lf 999913480378728590) (lf 9150697582724241866934) (lf 918828887084204067)) (node (node (lf 11879702697) (lf 9529573388) (lf 11879702697) (lf 11879702697)) (lf 1794139) (lf 2105599) (lf 7526974227183351070744)) (node (node (lf 12416639129) (lf 10335322138) (lf 12416639129) (lf 12416639129)) (lf 2105567) (lf 3162419) (lf 7527109338470707314718))) (node (node (node (lf 10404369013426366930954) (lf 10805084172) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1515697) (lf 127556905664586) (lf 1515697) (lf 1515697)) (lf 16443662547) (lf 3473785)) (node (node (lf 128105521160359) (lf 111061479538756) (lf 128105521160359) (lf 128105521160359)) (lf 1522263958689046594) (lf 69827377979499) (lf 1135007169977540662)) (node (node (lf 133053122248883) (lf 14093533196) (lf 133053122248883) (lf 133053122248883)) (lf 120410684874907) (lf 3449251) (lf 7526983236581629083676)) (node (node (lf 103916399648923) (lf 9224416956638909235226) (lf 103916399648923) (lf 103916399648923)) (lf 1990887) (lf 3473729) (lf 9150566932148176764958))))) (node (node (node (node (node (lf 40133852274697) (lf 9150404808059149271080) (lf 40133852274697) (lf 40133852274697)) (node (lf 12550824091) (lf 909818389160312868) (lf 12550824091) (lf 12550824091)) (lf 16577798375) (lf 3227973)) (node (node (lf 102265185861787) (lf 17247862796) (lf 102265185861787) (lf 102265185861787)) (node (lf 2105505) (lf 127557442535506) (lf 2105505) (lf 2105505)) (lf 16846315731) (lf 3244411)) (node (node (lf 12483674284) (lf 14093533217) (lf 12483674284) (lf 12483674284)) (lf 119861130461395) (lf 68727731871803) (lf 1080973869248479299)) (node (node (lf 64324987412517) (lf 16778215436) (lf 64324987412517) (lf 64324987412517)) (lf 9224371956933029675162) (lf 3244301) (lf 8855148809891132719132))) (node (node (node (lf 43432789811215) (lf 9371783754641110941742) (lf 43432789811215) (lf 43432789811215)) (node (lf 12685107373) (lf 945866977925742628) (lf 12685107373) (lf 12685107373)) (lf 136905372803241) (lf 3391829)) (node (node (lf 855771900802187406) (lf 1098966829294845966) (lf 855771900802187406) (lf 855771900802187406)) (lf 1663051) (lf 136905641074869) (lf 783705504496336912)) (node (node (lf 1360113478899384334) (lf 1126027460996972648) (lf 1360113478899384334) (lf 1360113478899384334)) (lf 1761367) (lf 68727732084845) (lf 1144031961552699427)) (node (node (lf 4228309031) (lf 111060204470286) (lf 4228309031) (lf 4228309031)) (lf 16980353181) (lf 3244315) (lf 8043618171436002656284))) (node (node (node (lf 12147990681) (lf 8043744288718243676218) (lf 12147990681) (lf 12147990681)) (node (lf 8523341871) (lf 9076743931454231822374) (lf 8523341871) (lf 8523341871)) (lf 68727060930605) (lf 3309923)) (node (node (lf 417827) (lf 1318948) (lf 417827) (lf 417827)) (lf 59928551710789) (lf 1684412239320891446) (lf 963857187447529502)) (node (node (lf 1450033) (lf 557064) (lf 1450033) (lf 1450033)) (lf 5973286937) (lf 14093889002893577470014) (lf 6862900443329807499280)) (node (node (lf 3825655861) (lf 1125984577425539098) (lf 3825655861) (lf 3825655861)) (lf 17114587351) (lf 3326247) (lf 6862963501421172195358))) (node (node (node (lf 1269787) (lf 9372081028500401651824) (lf 1269787) (lf 1269787)) (node (lf 466993) (lf 16375513156) (lf 466993) (lf 466993)) (lf 131956832059566) (lf 3277173)) (node (node (lf 1384489) (lf 1157562554328760358) (lf 1384489) (lf 1384489)) (lf 5436448841) (lf 66528440393785) (lf 1135001672419213347)) (node (node (lf 11879653521) (lf 1098956382188716044) (lf 11879653521) (lf 11879653521)) (lf 67626072694859) (lf 3187075) (lf 7527046284777389129752)) (node (node (lf 12416524441) (lf 1098962979258925082) (lf 12416524441) (lf 12416524441)) (lf 1810593) (lf 3326259) (lf 8855274911780210950174)))) (node (node (node (node (lf 5033271307) (lf 9371864816135868874792) (lf 5033271307) (lf 5033271307)) (node (lf 9224227824150620029082) (lf 1125991174495322148) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16577781927) (lf 3457353)) (node (node (lf 119859250970779) (lf 88520215789582) (lf 119859250970779) (lf 119859250970779)) (node (lf 680003) (lf 137453047332946) (lf 680003) (lf 680003)) (lf 68727597867093) (lf 3416479)) (node (node (lf 1523886) (lf 1319020) (lf 1523886) (lf 1523886)) (lf 1744981) (lf 67627146502203) (lf 981896874993221667)) (node (node (lf 11363716797751741530148) (lf 84671925010446) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 6241869853) (lf 3457297) (lf 6862945485923151052828))) (node (node (node (lf 113811198828687) (lf 9297996782744185028662) (lf 113811198828687) (lf 113811198828687)) (node (lf 16980091061) (lf 7748434242956652068902) (lf 16980091061) (lf 16980091061)) (lf 9150666052579048063144) (lf 3318163)) (node (node (lf 999903581619609742) (lf 1157516374034399258) (lf 999903581619609742) (lf 999903581619609742)) (lf 58829979639883) (lf 9298276040563618513108) (lf 711652308504789016)) (node (node (lf 11879702695) (lf 98312) (lf 11879702695) (lf 11879702695)) (lf 1108007568621101266) (lf 68727732019261) (lf 1144034160575987747)) (node (node (lf 135802102669491) (lf 134149948997646) (lf 135802102669491) (lf 135802102669491)) (lf 8523604059) (lf 3490077) (lf 9371783744745506291740))) (node (node (node (lf 116560313417880) (lf 9371927876426256826426) (lf 116560313417880) (lf 116560313417880)) (node (lf 12819325087) (lf 1125997771565334578) (lf 12819325087) (lf 12819325087)) (lf 13429734148749316948012) (lf 3178861)) (node (node (lf 1315079681447600162) (lf 10805411876) (lf 1315079681447600162) (lf 1315079681447600162)) (lf 14765654221) (lf 136905775308983) (lf 1134993975838007326)) (node (node (lf 7583703087) (lf 884744) (lf 7583703087) (lf 7583703087)) (lf 16711885015) (lf 17114816759) (lf 8043555114444149587984)) (node (node (lf 3825639449) (lf 7748380193164053757978) (lf 3825639449) (lf 3825639449)) (lf 778329) (lf 3391789) (lf 8043564129339985739806))) (node (node (node (lf 50029725442059) (lf 111061479538696) (lf 50029725442059) (lf 50029725442059)) (node (lf 1564849) (lf 111057922768964) (lf 1564849) (lf 1564849)) (lf 13577380161132188794928) (lf 3277175)) (node (node (lf 57727112241189) (lf 11946434610) (lf 57727112241189) (lf 57727112241189)) (lf 16174948559) (lf 136905775554793) (lf 927837185984978990)) (node (node (lf 32439284441139) (lf 294924) (lf 32439284441139) (lf 32439284441139)) (lf 104576584825608357357895706) (lf 3252619) (lf 6198817663272125448220)) (node (node (lf 33539064487963) (lf 115459056353306) (lf 33539064487963) (lf 33539064487963)) (lf 2105553) (lf 3473719) (lf 8043681222930297585694)))) (node (node (node (node (lf 24740957921293) (lf 9372062974519473537064) (lf 24740957921293) (lf 24740957921293)) (node (lf 8389107771) (lf 115454224400420) (lf 8389107771) (lf 8389107771)) (lf 62129453998121) (lf 3342667)) (node (node (lf 10478164998020239958042) (lf 10805690382) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1459212463857246274) (lf 137454523727976) (lf 1459212463857246274) (lf 1459212463857246274)) (lf 1675407239156768820) (lf 3359103)) (node (node (lf 59926403915789) (lf 17248993398) (lf 59926403915789) (lf 59926403915789)) (lf 102762974726248130400632900) (lf 139105067032763) (lf 1135019264605519939)) (node (node (lf 16443154611) (lf 1107963581577854990) (lf 16443154611) (lf 16443154611)) (lf 8389369885) (lf 3277079) (lf 8043564128240474112028))) (node (node (node (lf 9346855575561) (lf 9298140897932261146678) (lf 9346855575561) (lf 9346855575561)) (node (lf 4228341815) (lf 115459861659686) (lf 4228341815) (lf 4228341815)) (lf 8255283307) (lf 3473761)) (node (node (lf 270361) (lf 909815645750247450) (lf 270361) (lf 270361)) (lf 99740291233316286277107722) (lf 9298262528114529304756) (lf 1134990677303123992)) (node (node (lf 11745419407) (lf 909805195020582920) (lf 11745419407) (lf 11745419407)) (lf 135254830153943) (lf 114852675792889672121417788) (lf 1144046255204073539)) (node (node (lf 135802505322663) (lf 747682203089272858) (lf 135802505322663) (lf 135802505322663)) (lf 8523604047) (lf 3260709) (lf 8043735265026314502172))) (node (node (node (lf 5838921759) (lf 9150548940839411433544) (lf 5838921759) (lf 5838921759)) (node (lf 17114325175) (lf 11946262578) (lf 17114325175) (lf 17114325175)) (lf 17114734767) (lf 3285391)) (node (node (lf 1324083581899038754) (lf 17248337958) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 14027448523) (lf 9372063017957968363734) (lf 1116985074618228776)) (node (node (lf 7583703081) (lf 127550597431304) (lf 7583703081) (lf 7583703081)) (lf 14564368537) (lf 1056893) (lf 9372080975723843518480)) (node (node (lf 8120639513) (lf 97866870046746) (lf 8120639513) (lf 8120639513)) (lf 106390194915959185433296928) (lf 3440943) (lf 7896026205547059920926))) (node (node (node (lf 50031738740763) (lf 137449758998536) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548465) (lf 1126015363751493700) (lf 1548465) (lf 1548465)) (lf 1153054011328954544) (lf 3408249)) (node (node (lf 57727112224777) (lf 1157560356110778418) (lf 57727112224777) (lf 57727112224777)) (lf 16174948497) (lf 9445854497302006923448) (lf 981883680853491747)) (node (node (lf 102816619602099) (lf 111055641018380) (lf 102816619602099) (lf 102816619602099)) (lf 138003676356811) (lf 3318163) (lf 6715326497336932417564)) (node (node (lf 11584834534455804051482) (lf 135250265948186) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 194620672196642) (lf 3375425) (lf 8043735266125826129950)))) (node (node (node (node (lf 9887797121270329483274) (lf 9372026947921477763116) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 4094009373) (lf 884772) (lf 4094009373) (lf 4094009373)) (lf 128108608430249) (lf 3227987)) (node (node (lf 1302559) (lf 945844441963970574) (lf 1302559) (lf 1302559)) (node (lf 12101532535098593320968) (lf 135256305746036) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 139104933028069) (lf 3473791)) (node (node (lf 12617908397) (lf 1126010968322555978) (lf 12617908397) (lf 12617908397)) (lf 14564368595) (lf 1144052860663316666) (lf 1144030862041055299)) (node (node (lf 3825655847) (lf 7748380186566983991310) (lf 3825655847) (lf 3825655847)) (lf 14832853149) (lf 3424537) (lf 8043600157037493141532))) (node (node (node (lf 82209907429036952849055752) (lf 9372080996614564446262) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4228309039) (lf 135251071254566) (lf 4228309039) (lf 4228309039)) (lf 68726792478797) (lf 3162467)) (node (node (lf 1319065) (lf 1125988427864424474) (lf 1319065) (lf 1319065)) (lf 13826097355) (lf 69827109511223) (lf 783713201077731358)) (node (node (lf 1433743) (lf 1044919782924828680) (lf 1433743) (lf 1433743)) (lf 5973401625) (lf 1153060609606779068) (lf 5829873768000938803216)) (node (node (lf 1107986675685277862) (lf 909811792090529818) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 14967070927) (lf 3211559) (lf 9298140883638609985564))) (node (node (node (lf 152837888065566) (lf 9372081008709192351820) (lf 152837888065566) (lf 152837888065566)) (node (lf 516157) (lf 13556596804) (lf 516157) (lf 516157)) (lf 15503843503) (lf 3482023)) (node (node (lf 100067236446375) (lf 1157552658723962918) (lf 100067236446375) (lf 100067236446375)) (lf 1712209) (lf 9372063017957162926262) (lf 918828887084392492)) (node (node (lf 11879702673) (lf 909805195020582924) (lf 11879702673) (lf 11879702673)) (lf 51133398212635) (lf 2105597) (lf 8043483061248158040088)) (node (node (lf 16711622839) (lf 909811792090791962) (lf 16711622839) (lf 16711622839)) (lf 1826977) (lf 3195187) (lf 7600896314765679738910))) (node (node (node (lf 10404369013426501148682) (lf 1318924) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1515681) (lf 13556875338) (lf 1515681) (lf 1515681)) (lf 16443662515) (lf 3506553)) (node (node (lf 101166882300070) (lf 115459526115396) (lf 101166882300070) (lf 101166882300070)) (lf 1522266157712302146) (lf 69827377979483) (lf 963872580610506787)) (node (node (lf 133053390684339) (lf 15570108428) (lf 133053390684339) (lf 133053390684339)) (lf 138003407855771) (lf 3482023) (lf 7600770212876601507868)) (node (node (lf 138001394393267) (lf 1098962979259252762) (lf 138001394393267) (lf 138001394393267)) (lf 16242229476) (lf 3506497) (lf 9298140884738121613342))))))
set_option maxRecDepth 524288 in
private def p17833 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc2ba86468c7f18fc48b4805824215aa31fc3291215163e2b1858e8b3b20142ce81a511a5163e40885a510a9142e2b0855d0092163c40b841710b51416282850b0c7d178e2f183009007158c2b08803107220c420a8832900b06a42ce48038ac6158440288070826200a410cadb01b1205e2b0855d0b1e205a409c4131025207e32483f6903b157c40c882d09fe20ba40ac50d0a0e18fa407c28104e620360e081808c230314432458b804e00a43e7402d814200b40018abf0b15168e05a81d300c512a6031829f0c22168a24dc49b09520ffa400c16300811fb6047830d079202ba021c2f702d6010a11ac2350a7d1f06178839b07e511c62ad84708c27157c0f284a309e914de242830c872b088c29b4099817200641ca809880f3000c30980788f6711f4191830a8f5f04dc087463f87de157c2ae83e5059e18fc42f46118c0618422c8c63b0b211e360ac82eb00751d5e23c84010eab101c1ff45af8c7616ba2c9c5930f821ebc03b878c8b27164c3f6806b109d164e03880691001012641d855d0ac60fbc1428287008a1d5459280490ac6157440f859315b91d4e1f783eb0549172e32f85ca8b3f19ec2cf45fb8bf609a22bec0b70af9168631d85a08b03160405b85a100c5163e2b1855d0b1e104c3ab458f8ac615743a988588aff15fc2c7466b8992177c342866a8cbb07d441e45718ae2000a2c9c5630abe15742c9865d10cd1d5e20c88148ea71054406465d8892208231fc55f0aba158c43383ef050e0a1413d8045023e1d5c410801b0892221a2c9c5630aba164a2cec8f70342238a2c9c4450896207a2c1c13701c501262ae855f10be158c42e828504f6012408f881d088e21d2040c5830b25012614082850aba012440780ff0abe217c2b1885d07de0f94143827b023e011440e8753088e221c00b80370f66229404e8137020e020401840498aba157c42f856310ba0fbc143828504f6047c022881d0ea6111c46888870192005c41580490f6506460c885e90b39183e31f83f6886b15fc32e4433886a0fe421944b98cbe183a259c4b907f612ca41dc3ef07ca0b3a2c6c13901c915f601f858d0afa167c03148198aba157c41f85631076244c2238819164b0a1413d811e8d1b1a3c346460b8c5e182a591c5830b4518161fb860516431a0c31f4b1f84f609cc068820e841712241058180963b0a3400982b496370c04310c0030c42195c2b84b198816118a58bc16101fd2c5613983dd01592c4e118810c96230f5c2a486970c6111de2b184768bf317e41344b0f860e0c242438388945728ac13444db89b60ff426f4b0d890a05fa585c5830c7919e62be86788b9f1a3c2e74189846e0622313c68f0c4d18e62c0863907ad2c26134854d145717dc34bc6990d2d16563428594945328ac1b48a28831308440e3816f04d22c240c445e98d1e17a2584c5e90d1e17e2583c07f0c3e169e33685a6960b04d40874b03885613e2580c24b021d17ae33d85ea95ff12041ff4afd88f60ffa57dc22d03352be620483fe95ef08b40b08288814f02ec053435987461502032c0bf06b2019257ac0bf00c92bce05d824f014d2bb657685be95e32bac30f4aef88160ffa2e0c02d0b8219b42c54ad38a9e102c27045f18d3217c2554c209021d15362aa854c920b155c1cb8269013217e42d6c68f0b591a1e2ad847104d2197432f85fc8c4719b434345778c4612642bb86688c9f1a0c327486595b6035a320c64107ed214e2e185978cae165a281c55f0aba140c282850b0a1e219224ac4830929140e2af855d120a213c2818852920b142427e884c81a3157c2ae8ae501a115b62b6800290c32b242de4613957e169a2d2c5630ac221822bdc0030aeb15dc2ba41718af6171a068c0d102e212042c4c40b092915ce00880a100fe00b42d286850b1105c62b1855f0aba23c40b8846308d20ff4090851d03da15be0d0856b818a15ac06d417191e2158c2af855d02e2147c28d81ed07fa11940908917018a068c5698ace82e323c40688273050206ec1ae856f06f6242c48b81a30c2603142af855d03da147423d810f122a04840b880db0ae6170a309c1a3018a0ca456c456f86ba0b44478855f0aba0f941ee8385090e14740f68aa9122e22d44828015159e17842b78613057210e448948398ac6158420b84191071218620b841910c12bb6342861c95d719b43094ae9801a2b9e14b85678c0a159c2b2c56500052b3e0628ace8b7715ec2dd4ae58912082428e42ff851e0bfa571cab90c352ad60018ab5019d2b861478491091e05cc56b82fe95bf18bc3114add8036221a2f1c5e307ed19161fb82ff0bc71914249c6570c4105c614785610abe178c310817109260bfa56dc3f70b7e1a143204ad9851e0c040ba8ad78c4618bc2f24ad581de0362561c0c5034620f61fb8ac302e912562b0855d050209cc0dc84d88927124c24a883c8ad716fc2b585df02e92b4e06d8ad1955e177a567c1a302e92b3632283f695971774564c6830b612b1e0c381728b0b1a0c2c24ac5851a10e455d4ac38c8a2b0632b85e2957f19b42b64ab395660ae230ac62f0c292af614682c7056d2aee15b8ab39566184a55cc6830c092ade0018ab58b621a0c2b24ab38ade190e32183f695630cc426b4aaf8d0a16fa556c5630aba2aae09c846495530a344824aa7818a036a552c0c702e1) (ReplayFast.packedGroup 6 0x43c15f802f10270964056480f890e0dfc185480d86520bf231bc19d0c6d200e1638297056e2006187835d06151fb60d180d88f1b06a406c4753880a0ffa34cc19d154d1a3e0d281748d0b08b40ad82888d07221444182888cf722ec45c82888cdf0c5424c466d85e611da333c66f0b8518c619486308ccb28ac2a545ff853617fa32fcaeb056d19761ae82fe8a170bd42854657858e0a5a328cac10ae1192e55b80ca8387077c27941bf838609b40df464982422a9a169c2d30a81191e07a80d886430c84185463f8c9e183a31ecac90c5d18ee243830c8acf159c149463783062a9231ac47b0c6710041ff4619834a1862318c1a900bd18be07680ca8c5b06a45534619830e2a92301c57b0bca2a92300c1db037917fe16382928bfb150c23545f781ee032a2b4c0370ada15a400f45f5954a2b2c06745f38c721a82226c52508da11322f6caf1056d179e17e8ae3052d0ad616582b48bb311b422744a9868e12a22d8c0c30b61174e05a89048b470d142d143958aae0e522e4c1e115ed15862b08b02852f0a2c14b44ed8ab213b2275c55909d5025e05a80968a9315542a4454b8aaa152a2a2c5550a89151e2aa854685230a2c148429585160a52149c28b052513a62ac84e88197030c06540cd8186033201fc0b9007d00ee05c803a80c702dc03145358aae14d215ac28d05690ade14682b685670a3415942b9851a0ae2237c55b08dd171e31d8618800717d400145c18bea179a2cdc5f50b3516ae31785aa8b3318bc2cc45bf8cbe17622d4c67b0bd91696347862c8b3b1a3c2f945898cae199a2c3c6570b5115e633686508ad319b42c345638d0a192a2afc6830cc90fde32383f687af18f41eb455d8c6e0f5a2a9c63507ad150631983d68a7f18c41eb42698bfe09a229ec5fd04d1000e2bc80028a7715a400142fd851e0bf2180c28f060100f605c803c8a73031c5634173818e05ca06cc0c501b1035606280d481af031406b42358abe08d2285c0c11001141605c878c8a07078458b43598abe0d6227ec1e115f50116060804480830304020409d817a0272057c0bb015d02ae05d80aa89f3157c2a044f78ac213e227ac56109ed13ce2b084f489bf158427940a9817602a2056c0bb0159136e2ae8552898b157c29f44958abe14f2217c55f0a750fbe2af85388087030402143eb8cf617221f2c26907ae2c2c30043dd8bee09a2198c2690c061802197c0c515a900b6008802c85bb00541638ac4850f048408742858d32174a140c1ed0222043213dc207021d09ce0638ad881b70b0c042803481a304dc072404d841a043a024c2850ac615741f783dd155a118c232813f05ba012402680d1050a0a1c139849509060df410387ec81a30a14556804d01a2013414285610aba0fac1ee881281a30a142b0855d07d60f74140827303720cc2026c285155a235c1f7855d050a158c23183dd08ca04fc16e804901a22ab41398281009a06ec0628121122e246447881a301b6171c2df85f50d0a19242ef827b06fa20540f6856a84f703142858833159d03462af855d041a206428f404d850a15742b18465018a01240908aad0ac2200c103804d01a210bc1ff80e70916246428580d70b8e17d4324883081a30a0413983fb101901362ae82850ac611940248207100603140908aad0ac2157c407847f0916142c48b890d12322454271804d033a036c2e385f50c9219cc1fb84c50a0a13f4428404d922e0fac1ee832f0ac218fc2d2883480930a141ee8aad0ac2157c1f2827b04e60134024859d092a1d5c06888d3115e237447080c70b12120410788e7070e136a068c5610abe0f941ee80c501a22c7c1c3891911e222d448a890b09b707d41b5884b15c22132024c04d0aba0a1455685610abe167424a84db11a6237406380490902136426b851b0a3a0674193835d03da2b62024c285092a234c46e88af11be15841f783eb07ca0f7413d8273041e239c1c381f506d6012442584130542210226dc04d050a2ab42ce84950ac215741f283dd018a034458f83871232140c41784db0cb90cc619884de8b3b0a14556855d0ac6118c1688465024204fc026859d0b8101362ae82850ac6118c232813f02420b4455685610ea6122c02684d9033a170646b80c5113622d400880a10b82036a026c28507ba1d4c2458aad07d60a04139833703820c24026817c906320c44894753850a15842ae83eb07ba1d4c409c48515611d4e2ae82850ac6119409f8803050e2c54556889b07d60f7419783e5070e18fc3a98923125a22f405088129007157c2ae8ae48ea718fc140827303820fac1ee8331116a169405087d68a170a3c48542858a160a141408405081a0402285c40d0816245c202850b1219163e27184c68a171d4c205850b07d60f741408273066e0704401858e8ea710143a944db864e067426d481d86fa0b0a337c6570cdd033e06180ce8d13195c34448038986200a40cc38101a1204e1b587f89017081c0c0458f8ac2163c40545a58352235a2c7c5610b1e16944094175818e05d2405c58f10ae105440545b1819e0fdc59085b0902b207440a855f1032207428088368093158c2af804910c6140442448338a0a0fda418c43707ed1976478890b051e246432e88b4905f242c1478919116a0dac2f1482b818e20f240bc0db0aeb000c2ba85c49023031c32e480787ee)) (q (ReplayFast.packedGroup 6 0x7c40f9867d8aae075c1a4815905d60cc4294c6810cc613a4293846e867713ec1ef827104ce136c25d83e704f2131405d80bd08220cec0f881f30a5219f43de80690ff919f627f84bb016215640eb834909d619f4340843506621d9421380a5018202ec3a58339029a1fec22b87ce8ecb030405d854d00d21d2c19c82e50ff611543fa454d818202f43a1833905ca1eec22a87b48a530f9c13c84fb098a02ec05e850d0f7e14a429687571251143603483970ffd13fe05d80bd017e1d94034875e884f15640eb834910ba13aa19dc0c1017602c405e80bf0fca1d4442687a70ed6212c2ab839703ae0d24275867d0cfe10d419c884908aa210c1dc82e50c71099e1f3827909f6131406080bb017a0fc414180bf0b26155428684ff0fca1d4442687a70ed60eec1cb833b02b205540a688491012209423b842708521164425884110860d2400382e9004e099a19dc0bd0f4e0f9c13c84fb098a21341cb822301761f941dd8249017e1dac06087510aaa02c41f8828306760cc435186810a9a12ec5b0884908ee1044487884b084a2104174834707c9243e1f3827909f6131442680bf0ed60d242768527121d2d8605883310cc602fc3b580c10ea20fb413f82eb06720f94208834909ea212a19dc0bb0fca0eec12480bf0ed603043a8855507da09fc05881d30396075c0e78809105a212c414889b10920bac5b084f516a612ec26788450a9a211c19d85f296c310442158471108219841a3863891370fc4141842708ed15fe01e857f0a79143605d80bd0a1a140444d44ff817602f427f8887910e1faa5afc1d903812d76230852296b7056c08f4b5983f60432247c343091e13a21cfc39f01392d5e2b084da96ab0cf41d983d696a7079425384f6808b058c0224b518022000a220c44109312d3e1ed836b160d2d3616082ed05852cfe103810c82770f3426d4131827604c4144490582fe07640c0488b819e0a040b9463b85da121c34284870c762414185460585161812322c28f0c890e1659f83e707be222c17c8385070602f405d820d010d2d2e2e08b469693045c0654b3f96762cfa5a3caa702ea2d1609088a49687103409c846696830ca4139419b8336013a59fc87f0016225a59ec1ed010d2cde1f883e7059d222e59b8b3d1672002c59d888a967b2cdc008800d10f22cee06080bb027e0b6c019488b913e0df4445475388021d4a252c309094a135a430c86101952ce613f8279050609c4341837d10f52cde0188b37113a002c4404b37801e004c43c4031818202ec09f8030966b06845534b33827e043a258c4ef096118fe293863e9663088c29a4b2f87da0f7c2078336965b11fc0be46518ca205d2595c30f009d2ca61878183009d193624481ff0a390a5614d84e3052a193420d43db86d60c0219cc15905d611c219ac33907b60cd2593c3cd015d2c96145828d14bd02b624580ad15e60602056c48b04aa0f2405683c306190cce1b582fe837b0ccc24581bc95c70bf457182948c9b182c3264b2182b60a2258fc2db057d2c660ec8048962f09741e680ac962b0e742624b11880e2bfa585c2f316312c0e280850d0e592c061e0851909b52bee12d8251021d2bde1298b0095eb147c578c52308f613e2572c25709b51f061de87c090630b241494733841a118428f4715906214d2126c35b15e90576086810b049a0574144471185360a4a373c40d01a11b8e115810c8dbb1b8c38886dd088e1c52371c6e30892111437346e38dc6112c3994ae1826e1034071c0e30f5d2b761bd863a95b7043c113810a95b304bc0b2810a95ab04e40854acb8136021a563c0c3018e284255fc40d08d51f061a687c081c7038c085824b03b628aa556caad021d0f2612a83c9015d2ade1e180ae9567093c0574ab187960f342354aad821628ae0b08227051124b620680e2924702ec05e8207010d246606080bb122d245648a8296918f030c4634917826e00c248acae305fd18f607680d70b7b18f42de491389160c22486c139021d242e1e480a8920b0d2c47bc3c507e523c6205854f09ad239e244817e810b093c1e180850155238e21d836d057123861468ab291bf12240be48dd818a06842ba48d7869e13d22b0c4050c6906f6116822704ea09ac0bf81bc83d307a42b041d183a2124427448d3878e095c26a84da91a308cc262441d88ee131420e88bd8c6a13e224ec49d07fd22ee1bd82c0916b1204577468587360e84185404980921a123e0c0490f81172602485c887e701241f9428980920a22457c0a1034a1f5a261c4c3060122960f6810e913721943ff488780d61eb2413c00b0af52096412882709fe208a442c1110215220e1dd82491621181630282968f970dfc04447c78ee21f2c03887c690eb083408640978d2616bc04b460581861812410c0c51041219e0d08aa490cb213403487be90c711fc1ff485f86d20bfa42ec6790aa5216e566885995822a9242bc1210215023e103808e8bc70ca42f1485586fa0b02428c7e30faa01543b0484f823e043241fc323061120f629983e49077121c1ff463f8c7e114241cc0ef01ad206640c8172906f0a3455d4835833a060c0be48338d121452418c68d0a8120be1b383008ad3002c2b4481995ae0bfa2d9c5b3155e03622bac57501b116062c08268805f00bc0574267817215742a9857f0b3e00f41338062902b) (ReplayFast.packedGroup 6 0x129c0f4423b87da09fc05d86a30d2a152425d84f3091a128418d421387da0f7c13f8271099613d45ab84f2838702ec05e8237047a1f640dd859280db02ec0f9806901821d2c10a84ff017a01b43e2800502aa074c0e1859304261fec175857d017602f413c8283002e047c3e34213818202ec3a580b108aa115c3fa80330f9e0b942c5823910d215fa0e1c4ff03a6030405d80690e9608540588555047a08ea036c0bb03e601a4060874b09fe07c405880bd04f20f9c148806d04c2072c0eb81cf0fb21ff43e9889b0ff60bac0dd8593038612ec26787f9076a152435086390a1a07e625184f8838702ec03480c10e9608541f6827f0c2613d40e1850d0ffe104424685350d2210d419c41bb87da0f7c13f8271099a13d45ab81c280db07cc03480bb00da07c405e81f9047208dc11e87cf0fb2164c06e84570ff6084c3ff846106ca0f7c13f827109b606ec244852086cb231c2a7892b087a11141618837123d084e13c83e709f20d8424741f983e601a414880c101761d2c0f880b1017a09e41f381f9029a05643e787fb064a116422b87ef0fea164c57a82e9076e13142a5850d0be507e60f980690522030405d874b042a13fc0f883ed01620cc42fd86950b3e0a943f782130fa607e43fe81e9091a128c286831b8a6a1ffa0fcc1f300d202ec10987d309fe03043a580b1052208542fd859f04d20a943f783250ff616bc1ee85f1066218ac34a86cd00da231c13c83e703f213e424684ad0fee0e4c04c4213816207cc0348291042a17ec2cf84ff0426018a04cc0990ace0c6a0fcc1f3042a01a40f880bb017a14343ff83950a6a1244223848d0fa61f1c27e816d03f10c961f88283085211da152c00700c50a4605d855b0ab21fec44d87fc842702ec0f9806901821d2c27f827907e20f9c14180070fde084c2ad85570ff610743ff421383e602ec03486cd118e13fc060874b00da000c30680070fde060c10a81f107da02c41f883e704d216bc04c82130fee0a4448082a50846107c1ff8635090e0c92109c0bd017e2caa0f9c0bd04f20f9c05f81f30f7e13e410984a30942013a11dc00502aa1602109c3e704f202f40f987bf09f202ec3c2823b09fe0fc414187bd06ca11dc3dd842709aa084c08f879289ab02f4060874302b20d240eb8559091a02ec3c280b106620f74340828509da10543c884d5004a009c3cb84610f69135605d80bd0f0a0144094879f0f2e123e13f828301ba0402213c0bd03e61efc1f3827915e213121b2c3e704f2131427c847b0a460d861ef82710eae2d5a0f9c0bb017a1e1411d80c10e8613fc292821703e61ef40eb834906c2147c1b28411084e05340ac879708ae1eea213c5250a3e075c2ab80bd01821d0c05d878501620cc41ee8663050a153434387bb08aa115c3da8797004e04a21b2c1d7017a03043a180b107e20a0c23b87bb02b20bac1b28686872312042904365817a0a0c1f884770f76104c3d882a187da0fc415043618aae02f4060874301761e140f883df01620fc4141827112560d8426d859307760d9420884770f7605643324365817602f43c283bb0aae03043a180b106ca1eec0ac82eb06620f94340853109d90d9605d80bd0f0a0eec2ab80c10e8602c42a5869d0d421a8c33c833109da053429887970c72116417287b486c3155c05e80c10e8607c405d80b109760d8420884eb0cea1a0434b8331029a05643cb87bb08ae151c2c94361897607c44958557017a03043a183ed017602c41f883e7050611dc49387bb02b2105422383310f221e4c35186810a8e13a424781d10b2612343db879b09fa0c94242818109aa14da0f9c2170aae149405d80bd0f0a08ec060874309fe07c41f6827f01620fc414181f30a3e164c1b0847709ea13dc3dd84bb091a05642a3869b0d461a341988535039e0e443cd84a70f6d0d860f880bd01821d0c43b8007000a1ec4215879084cf001443b41f38a4a0fb41ef827f04e207cc26d84f308f614820f9c0bb017a1e1427f84cd00a21e7a0f8c3df017a09c427d826709b607c426684cb03e60d8427f836500d21ee402b879e86cb02ec3ec80550ff10d8605d87e5108e015c41641f389f60f9c13c84c5017602fc0f9826306c201ac4284361817602f43bc826580a21e720f9c0bb017a09920f8c26707ce09e427d84c5017602f40f881f304cb01dc03885070f1507ce27d83df04e2136c25d80c1017a19f40f9836104ca01ac3a082eb05ca1ea422a87a286c3098c1a481d707ce09e427d84c50a52155c1b28361018202c405e83f10506109c31c84110cfe11dc274852b07ca0cec035874102b21ea219dc0c101761d1c0ac87e683e70f9c13c84fb098a14a413183df04e2136c25d833b03e519f605d80bd0fd201ac3d54529817602f4443433b818202f4132806b048a1d043ca82eb08ae1ea2132c0c101761d1c17582e50fce11543ef4263817602f405f875b00d61d820f9c26304c209941b28361017602c405e83f105060d242138639082219fc330847709d2149c23787e700d61ea20f8c4fb07be09c413384db09760f9c13c84c5018202ec05883f1050602fc19d84770ebe07c43f28751109a1dac42588490aae088c0eb834902b20bac29480a3066107c606080bb016207c40f984ff00d21ff43ff874b0cfa1fea3afc0c1016202f405f87a70f7e1ef43a1875f0f76))) (q (q (ReplayFast.packedGroup 6 0x30439f80bf0eb207c405883d105ca0ba43bf877b08aa116404985930ee61e2411e814d03ae199201dc06d03e2030405d80b1017a09e41f883e70506098c03587790e8e07a401f867d03ae00ec1e882eb05ca0ba43f387df0fb6115422c841d0b261f342948247029a088c332403b80da098c01f867d0692075c0f480bb017a01ac3bc838f01821d1c058803b0b260ebc1eb8b2300de0a940f987db000a0c943e1406f80da098c01f867d069202c405d80bd00d61de41c781e90076164c1d786390cc21a4c35080c10e8e07c413c83e70fce0ce40dd854b0a8a131412f84e30a6a14a201dc1e900da098c01f867d069202ec05e806b0ef20e3c058812b07ae0204060874703f21f7c03784570f9a05340148103007501be05d806b03d201b4131803f0cfa0d2405e8779071e02c409583d71646075c060874707da0fc403741f983d201b4131803f0cfa0d2405d80bd00d61de41c780b102560f5c59181d701821d1c1f683f108aa01be03782a505461f6a0f9cb2300c504ae03680bb00d60eb43ef8461021d01be208806b01761f9c03680bd0ef20e3c060874703e2025419c85290cb61a341ca844701321f1a01fc1e9017601ac03680bd025600fc03783ab075e1f8c109859283d302ec03580bd04f20fc41f382830ab615542ab87e70b261fac23b836109f100fe05d806b017a1de4036826307da09fc1a2833f068e1f843f187db0426164c049833b020600fc27a84f716a6133c25087d10faa14a410e81cf0486174a01fc093067602ec3f3812b01821d1c208842b0f86001401f85910cc211c2081c0bb01821d1c05e877907e20f9c00c810281270fc41418092825702ec060874707e20a0c17582e90fce1f6c049c42508ed01be03680bb017a01ac3bc838f01821d1c13180b107e20a0c31c854107ae1a4c2d68627164601bc3f38477113610943e187db03a60a92037c06d017602f4035877900de0e3c13181f104f20fc41f38093091a13e42948395088a040e16787dc813309e4141811e812702ec0608747017a1de436088c704f20f9c59887eb09f2128425187e10fa2073c10d82a5013101ae06080bd00da01ac3a081030f520bac0ac80bb0126164c2aa80a30762098c0f883ed04fe02c413c83e70a961a7c350843508e210440dd84c50a520e3431c83490cfa04ac27b41bb84f20f9c57a412b891a1a6c34686a1016202f41c685350c7208741a28799094e1e92081c0bb017a024c2c9855501460304036806b0e820ec413181f107e20a0c23b8411012a152c294851f0d3a1a84351838d125619e4081867d1136099c3c74103818202f43a080b103ae0d2427686390a660b9419887a3029a11643ca40938146030405e806d00d61d041d881f107da09fc05d80b107e20a0c04987a908ee115c2298455012a1e543d1803303d214a40a6802505ca228c45585570a9e158445484f3114e19f427284e71079024e05180bd00da01ac13181030376030405e806b0e821e5401282eb02b2156c35c80750762098c46380b10692024c31c85db0cc204ac238841500a215d2049c0bd07da030405d83f1071a1eb404a81e908b600cc04988a0820701b405e806b0762098c22e81e9020606ee33e81bb04c9040e1a4810283d302f413c83e7071a0e2c3d687a50387126c27c4103818202f43a082eb02b2156c1f680b107e218e433084710822024e20982a30f4101b605d80bd00da1f94049884902060924122859308ae208a081c0bd00da1e9c05d87e507e20a0c049884908ee02544328223072e02fc3b581c310960d240eb81f301821d440f880b10206164c1dd854b0d421a8c31c833105ca053442184591045040e060875101761f94058845708aa208c421814d07720b941f2409584f20f9c262856109f1024e05f806d0ed6070c425834903ae07cc05e87a701821d4405d87e504fe02c413c83e70506056417581e910ca131427c847b03f2025410d821f012620a440d857d09560014404850315f2040a0fcc0bb01461f9204ac0a505d605641f28269012a1644050850483d30294111839705d605641a481d701460f920e1c1f300da02fc3b580bd0f4e03043a880bb0fca07c41f6827f016209e41f381f90386074c0e581cf101220b4414889b037621242c982eb077608ec27c84f303d2219425d8841072e0d1c441423b817e1dac05e87a701761f94058848d094e128c422886507260d1438a41f380da02ec3f281f1017a09e41f883e70506156c2aa855710d621242c9886508ee114c45e41c380da09040fc81c3017e1dac05e87a701821d4405d87e503e20fb413f80b104f20f9c14182690bf2168411d868d1082098440480050b4621140f984f909ee21942128397072a2124223811f10350986036824103f2070c060875103e2226c13082eb1091090605d87e5017a09241208593037620b20fcc0bd00da1e9c05d87e504f20f9c10d8223105207e44324261817e1dac05e87a701821d4405d87e507da02c413485f90d1a08ec42081e903e621141c98345014a0f9211dc5a1068e0a920f9c48d094221941cb8534838703043a8815502b2202444d884880db07c406080bb016202f427f81f300d208543a5806d079e0f541e98345067e0d1c1a487f70ff21fbc3fe81c30426164c11d8261066205540ac87c5064a1fea130c3ed0176074c0e787c50fa6) (ReplayFast.packedGroup 6 0x15ec27245758342180a253c1a10ca1107e548840115310bee25381748557182c56f82ab052d024620f829680c30e04160405b8306024417d804f00c2016a0cdc0bf04f202f413f819a8a83068451d44998a8212622b3c00d12bd157e2e280d88ab30a2c166800b15cd155606280c31409154e1458ae685bb0da416e454d80fe015c0ba45498b0e01fa2a3c10b03da20122a2c0a1160e0bfa256c28b002212b22a0c60b15be097e12f829680eb01d4180453f9502100453e4537943a10045104535850205d2299c1170ad114c657b8afb09c113f621c84fc8a572ac40554529802a0da421c8abc89fb0b1c27e451f81de192a24fc49f05590abe15783008a1b07b4486450788aa2b440ba44ff897218a227ec01506d217b427cc31510bd13de0d08171169513ce2a7852289e303bc430883889d30b3457444e7801a000a06dcb33027e0b6c06d44e5834213562e285e5168d13360b28476895b031c255cae700060b14312865d058112a619c8ad108a9129e03f85ab0bc912861bd82c285430a8440f4499830e12621ebc18707ad12761c082c2893716cc06644998b7217944454495886e2042227c381089d12461fc848f85b62ccc09f82c30a3211aa239c0ef0b721714238c0cb069220e2230c8af1465115607784548887186c3128ac9088511760158aa688b7153c2324455834203620dcc4f115ee06e20d8c1b101c9114e0c180cc889f01341068b5c81c724641fc813701c60342221c5c111150a9618a81870549022e18a808a88830fdc321860f0c1615e45648293089e105c06543ed87da113a21fc59500e6017a21ec19d0b1910d606c8ad1067110b62e0868a885708240864429862a09461b4801504a1109e09f810a884b048434c442385860afc1ae82c51229107e32f8606845b07ec116810c883b149c28943ed8af216d21ebcaa50bea177c0888395955e192408542e982660a22156c3fb07f20e52152c2ad054a0ba21eacad705f90f4e129804887a310e4163833a879f26bc18a89a88787092c14440f781ee0a521ddc2c3169a23da0a1c3f90286039412b846a87730f0c05443b784b202ba0afc15f00810ec6073819d01c10eb619583f28757033442c85b685e311cc1788432873b04e456d43998a86136212fc25f05fd0e562a784d88117061c17e808b0c362b2455c80cf08960a5a1c9c0c3103e16ec076862f069218421c8c39907420b021c7c0ef07150e3600a8002871706a406c86670b1d0d96104815886c303b431780d70693044442b434786f622ec31d82c2868b2b242ee8538867f2bb417e427384e62a9219dc369002a2aea155c2ab05fd0ce60c38866864b081c0bf431b88720b1c30242e9852e183430485bb0b12110406742ad81860a2c566881f0c0a16242dd84990896033a154c2a9055a0942152c443087e033c33785890b6d0a8e4d9843713590a860b8882b05232d145534273833a1372134caf703be06e2133c1f506d609ca132c18704c707d41b5881884c31894199425f86ba0b1416042518c420bfa124c0c710b5090e1458566846f031c58d40b7816e12a2080c237020109061708b54847b031c5a8423b851615b211ac0c30af501ae203806a843b0e5c598421b89160c32109cae10dcd07e600a88e283e7120456941f1890223c20f4c139157d04ee12e813a83af097459341d184a22c020e1c3a311a106ee245818082b3122c0bf412b874e08d2081c39d0929040610881c70a7902c609f8032812b136c049c47915dd022e0c3857705f902062af849880e3030405e874f00321e4a037c2db058501b623f819702fd01ae20084ef085900ee05d80bd011600ec459403f886e18fa01dc3ed04fe030405d80b1017a09e41f380bf03e201b401d807700e21d6439f803f0f0e156c0ac82eb00d601bc2c981bb047a13142a5878b0d361a7c34b838d042e1a3421a853f0a6a11c41a4848d082213dc3c4406f80d602f4036803b00ee030405d80710e7e00fc3c382eb0ab602c413c83e700de020404a83390cc2024c31c409580da00ec03b807100de01ac05e80c101761cfc01f878705d605642ad80bf0eb207c41f6827f016209e41f382830822025425d854f098a24ac3c5838d042e111c2a085530c721f1c34686790a6a123427b878903ae10540e882690ede1dd411b84fd0eee06d40804095882202f405d83ed04fe13d43c4841305421dea049c38d07161e2c0e18780810302f406080bb0e7e117422d877300661dfc014889680df02f405d80bf0eb20cfc1a4878304261e22035c0bd00da00ec038807701760eb43bf83af0b2609e41f3845b00d6085c108878b0eea13e4255849c80d700ec036807700e202ec05e83af0b260eb43bf84610ee608e405f875907561e0c109878903ae030439f803f0f0e0bac0ac83ed01620fc4343841108260a8c3bd403f80da00ec0388077017602f401f83af075a164c22a877e807f01b401d807700e201ac01f80bb017a0fc41418477012a1e2c10b838d0aae030439f80bf0eb207c41f6827f016218e41eb8693164614d4246806f0ef6001c040878909e60e4443b4081817602fc05e875903ae018a037c06b017602f4060873f017e1d6404983250f121dbc0eb800500c501ae05d80bf017a1d641a383490ef6024c3c4403f807602ec036807700e202f41f8828308ee02543c582170aae)) (q (ReplayFast.packedGroup 6 0x16e2568139021e07b402d42878126264a09bc075012604dc0d8c011028300344ae413780ea103c063828b0aca15c45648ac10272043c08581ed022205d41d880ca8127103c09b89190362050203ac0750126031c1458a3f065206942a5899d04cf2ccc16d81ed05860d742e9407581260a2c03a826684d303bc2c74267851606440068984812709a450281a101260fec1fc82690516064400882670922264a133c06702da28940fa82670ad60c9c090810f15b614c4107409384d2281445a81a104d228940fa81750bca2b7c1998093062a288202dc0c7002215c45608597061e028402d4269850e01cc51c829104d2031c1458265147a12444ce80110aca2b241a481ed021a04442fb89428693153c06380110ae22b041fd833f02ea0d740ce849f0a350bf622a80ef0b86163c5608534852309a4039828b050e29040db899d07f204fc16d810b08ce0afc0b2866c850f01cc1458191001a0a1a134c8b504d10a1e0d0828702ea07b4086810f02220484278897e850f177c557845512fd09a6049807304ca28f45508a93034207d428341b98a9e07a202dc33f00f2016c0b941b7818e1522039c07300ce05b4063828b03720ca40d2854b04ce09a40db420588120812134c4090c6a09a20dbc28b0652069403b800d13060c542c581b705f909a62db89b2837301cc20481b9051609a454f840100ce05b40638afd154616dc1b581f50be109a60dc8067018e0a2c18a85b3062a06e424c8a2284c703b42ef85dd155e2b2406a83490c5d01ce039828b04c60ca40d2826700ea15845204075834a031c03a85c50bca0a42131c073037228fc2b081a105162a8c24a8a9a83e30c5419c85c104bd01ce13483150372019c063828b03e2098c19481a50b160bf42a581ed0c3a16542d780730c61098e06385b283e307c40dc826904c60be419a831502da06fc033828b050e0ca40d2858b0bce07b416282c106ee20543eb807380e601da143c1b91445098e18a826307aa126454142738c5a2d14347426983722a7c1458077001a260a0f8c1b904d207c4132828683e306e4134827303e10a1e2f68a2484d32a7c2d08aa084cb0c5424c41f184ca2a120dcc26903e212040dc84ef0802005420380c70516167c11b82510bca0c9c18784dd0c6e15fa134c1b9018e0a2c1e880c7051610a454c4263818e0a2c2148015051628f411dc1a1094e07b414380c70516005440b41f1837207c41b48015051615e411d8269061e289421d826284e713f427c86250b8215040ba81f51539098e20081f5085907c620381b9002a0da40f88443047613bc23c8401018e0a2c131830f0afe060c11b857b064e17941394263880205b413182ff0c02189211dcaa103ea08ea0f8c0150516110c0f8840108f20da400a8269061e15fc0c182a5148207d421d842c854b031c2ba4269818e09420f8caa10b4628f20dcc269037210440f8853f14fe0a9450c41f1962209a20a0c583026e050455641b9880e18d40dc854f080e04e41ce810b08ca11d408f41b9962206e418a80c7093212ac4b741b982da031c1458a3d034212444d7854b064e07c40dc81f284d309a4542875715420c5406384ab130d09a61cc8401080e10441fd81f506d605b425884e50c060ccc1ed81a1062a0c9c0ba841f0bc210dc31185150a86138413484d687330f3c2fe826484c713bc23c81f506d6101c19982630c3e18940c186230b8210fc0ba8525033a0e6428845fd88f21d521e7c093080e12c41e744e58c3e189431185c102ea06842a0841d14790f3e0fa836b05f20a2c30181a102ea17942f08adf0c460ccc18a84a700222a641e784370bf9099650c8265150112c60fa836b00ce05b406385b709620c5413284e51325180e502826514791516008850f8142068417d44e583ea0dac0088544885b11e42bf85f3030614940b9842d0a2512c6145833f135d10fe23c84b0840b246409b87af0b06042c10280fd14550aae14583f70556201a0dbc43f0c39064606284e480c706440314141836e0504072450986520c0428785090cd605d212fc60d0c4a097a11bc01506d208da300c067158e17045a889b314ba16dc3d7840f03da1a3c55144e78516139a2fec13f05b617f428a45f388f213bc257441d886e10722f8c33f136116de09b8adb0b6d0346068858315ee18022f6c5a11445174e0d28b408b6f1ebc068824b041d11c60b884708b6b240c10989a6887b103421e45b393ee094454145af966626721c5c329071501d603a857a871f0ca41c745ad818a030c4db44ab801a0a2c25545ab81422d3a2a3c54702190a461488ace80eb0ca42cc8adf00e9168e0fa84a687ab0ca418a83d50c3101de19481a5018e15c411b85971582017c03b868e8b43069419482668b3f0a2c2bd4579862a031c2bc44a7818e129a11dc0c7051608ec2b882370a9b169c560854c8887061c22184f884cb0c541324593862a19122c7c5b301950fb61f680ca8b1b044409084f088e303bc238407580ea18c22a5c011014216342b8454986d607d419fc011014215242b841298c5a0ca419f40a5865218c431681a907b6132405180a1014a03642a5814b0d3e16fc094458d8b2e017a2c5c32907aa1a3a2c0c4790aff13bc25a42a1818a0a822bec1a1102d15e6145825088830a2c1668117088115de14580c515cd13a614584e889cb) (q (ReplayFast.packedGroup 6 0x3140618ac7008e0274504804109760ca40348720813b122c0be406985f20cd2020c6fb00d21bcc11f80470dee071c06380c5008206aa034c13f0009011e05c8047000a2b1c463822d0261011e002804703c22b1c463810f04062ab2023c6fb0de608fc0118ac70186031c06286d30296072409185d707d616a407d81ab01be064c56381970976104406180c509be282c271872a808317bc2df80050046031409f812d0de500e61d3809c800b2b1c06180c50082264400280dd079206d410d8721132e0ca44ca40058082030c563808f13161b2c44880c5132222340238039000a02bc46380a300d20a240e281ad0df6014435a81eb03c6079c39586f70da603fc10882190e02041437040ff8186031c062853d0bf217ec2e585e90b5203ec0c584e3035501a602080c3158e023c4c586cb03f61c0403486bb04622d645634041808204e400240dd808e02bc56388c703aa05e405c8195051102e60c98ac68083011c0578ac7118e010436580b901ba0a2407f820703ad03fe37d8ac7018603140c08179090a12240f28a0d02761cac25f872e81bb2b1c0fd80b9021a2b1c0fd870104ea1bec06180c5118623040238039000a231c02481890ded02e602380af158e231c06180c50792086c3908a0901ba0a240fd8b130171037656380c3018a06bc1948a0c817302340534041958e027c0478040808f001456380c3018a096409a808f04ce1b2a020c0a10b5900e6002813d00821aac0aa86d3000a05443708105158e231c06180c50b9205e406e8991007225b2020c0410e52054c0ab86e10da600140828ac7118e011c06e81350b9205e2023c005020a02bc56380ff0a06076c0bc40058de600140a7814d0e52010435540058de604940578ac7118e030c06281190d5607dc36580250246175c1f585a9008e07ec1018289038a02e437d81db03ba1b4c35a800501f102e60e28ac7018e03140d5805700a212ec39086b503d61cac25f872f078e08da023c6f3018a049408c86ab03ee1b2c01281230baa167414280b9015e05ac46380c70e02059c35d810102561cb42ab821707ba07140238288820308c40834047818e1bcc09281f70d96031408c86ab004a048c2ea859d0e02059c35d85bf050a02e40b5811b0df61c04095872d0aae085c08083dd0dee072c02386b482371c04379812502321aac0fb86cb004a2b1c047816b018a095c0d9872f131a2684034811b160507de0ea810e83af09b405341d5958e081c5794125958e091c11c82450e5e1c043658207162d046637980c502320492020c0af05ee01020b5caa9158d04665638aa9050a1964057810b023201020b3c069042a07da08cc3e305be0bd417b870f0e5211bc22288d10e5902be563826f028e09dc09980af0d5605ac0b1816704a21b4c08c80a70d95046656382510de6031405982450232049208dc12b0d750466394855b0dc2030c2ea82850b9e075c35d821f07ba046408d81cd03aa007422386f70e561c3c39684a306b1075e37080c3013a0e941d3872d0dba088408d40af82661bcc13b8147158e031405786d302c205a437082510e52098c3658025048a048c2ed85910a0a005c00d86bb0e1e0e9404e40af84de09f405781d704be1cba13ec27d00ca04cc37980c30d9600944984065800a1ad400480650e09099e2d680a11321098e13780a684bf0ea41e5871b04be04cc379425f85ca051c0628029048e04942ed85c705a909461038106847b1214577423b880a061211bc2030412136a109c2c106160c341d081f186960eea0f7c00f05920ada0e9c36b067d0616200886281b70c5412f4093889e127202ec28b032201740d080590a8e04441348093137901d603a8a1e81ab0e9416740b785b6108a02ec05d00b20a2c4de81910127036c4c9800b12dd01d621b8a2480bb06840f88059016e253402e826701b6024a02ec1a10a8e04442fa8185016e0a2c0c882a103e2016415380750652017427b83130622189433983010a12132426383af09da0dbc2d2867680eb253403a800b01a901d603a89aa839f030c29941b9851a0e320dbc4010be5050648c8212826f10e440140d593061d5c4c240b781da098c0ba81ed021e043409081110b7a0352049c9f50eae27da03ac9af0eae26c202ec25f15c6179c2cd85c105ce017455281cf016d01ce09c892c80c70b64161405b8242034202cc28b00ea0164286813680b301d402c805b018e0a2c5418329034a152c2da405980e60a2c049823d036e185c02c81410a52018c54e414180b60a2c04981b7150a01cc02c8063881e04e40dc854f08ca0bbc56c847680b3031c1458093002214ec5578595047a185c31280a100b601cc0a0813704a213e429481ef062208dc5488a3b03420a9402c864711ba074c031423781260a2c063807300b600440a0823d0c2e14a429d8aaf1522115451d4141832228d2049c07500b60a2c049813703da1ebc06382dd1359024e04989a680eb016c03a8a19051604dc0f68015018e043c09082dd14760346063857c80eb016c03a80d1051604dc0f68015018e043408882dd0a3e28ea09bc369002a031c11b856d0a9a15c2068ca3500ef068417e407580b601cc1458a7d1472005411d405b851601dc02d807480ef01d4206813700ea05b414580d11362050403b4145828a0b6c2958034826f0a2c03a8137050e) (ReplayFast.packedGroup 6 0x78a01dc8b1001a24041ef80c101760f9c0d588fd07120db421d803b03c6000c09886170b4e0ae415b807d05a20074019810500e1006606080bb017a1f243b880190e8905ce0f288b280b707b402d40e5851623ea02dc2790506213a028c0bb017a016c59e88fb0516016c02881af070a03940f288f302e6129c46c4173870a041c2f2843d02e9039602d88fb035e0e141ae80e511da0a2c05e80bf0006046431285e505fe2ca40b940e580b606b447d81af00ce23d41c2828b018202ec59c84a711b6245c44f81bd10e1014602d80bb017a01441c2808880a321fc02d88fb00a2067414582c90371014606080bb00b623ec14582c9036607fc05e81b903ce015402887490efa1fc400b8b2f0f92041407241e7818202ec48b80bd017e1d743b1873d002e1d9c0828769004a225a0d9c2130366079a0dcc13115d606e40f3c8f90876079c15b4213894e239421d81e703ed07fe05d80bd010d06e60dc817480b70f7c06080bb04f20f9c138820f00760d741c482bf021e0b44090805b11d222c448081f50ae6225448b856f11a9016e476827104f2083c1ef83e700760e2415f828b04e209e410783df07ce00ec1c4810f070a07fc02d8139115907fe145812105a2030405d802d03fe07d4455891701a223920ffc4a7167604e444941f783660ada0f8c19706c907a62dd812c83cf0d740d741e586fa06ba0f1c8b1020222520eec1870755075e146800f0231075600784390569074e2448209030106ee10481ba839b04fc02641c1851e070418041cb83da10720e4c0ed038b028c06641c1800618920dec03704e209fc13c82830d06233447f80c107e20f9c490811f059e0b3408b874c837304642f24109859604220dac89d10de03fc44041b395d604c20d7c0bb017a02220d6c3df017602f41f38089010e08341c141ab851a240a051c1190b71001600280a2831f00144134069800a01a20c6c0050555062e00284e68313001416e417b800a13a20bbc0050b2505ae00285e282cf00142a54163800a15620adc005088105660028b5082af001455a4155800a2b9a0a9c0050675054600281b8807f001401f414f800a0aa20a6c005100d052e00288e0828f001441b413b800a14ea09ac0050ac904c6002856c825f00142b8412d800a207a095c0051599049e002860e824b00143214123800a0fda08dc0050c810466002857a80070014001402d800a00b203cc00500f104260028ac4820f00142cf4101800a0cfa07fc0050ad103f600281d281f7001412140f9800a154a06fc48502f9024616480908047122c127802281bb13d446b83550611031e1a883570611030e0e3816f031902be0ff88e68147209c2af408f83b20f0a034c28f0af501960ec842b07a62aa2023c13d05d100be017804706d20dac538404794ee0db4536402f93d627841b389de800b011c017800506ba2b1c10484890a46231c032806902f6095c0868b21021d01a6017816b00ca00bc002835d158e08242448523118e096c0344065805e2b1c10484891209011e563802f091200141ae8209008e1482017c005158e231c061802f011e019406280a3013a06ec10180c701ba02ba063c40d011d028e56380c3000a00bc03280c509160d7418688d3011e06d40d981ad01720d2c46380a303d2031c1e2828903f606f408440c7881a03e2051c08f158e06cc0d688c7025e0a240fd80c3000a00bc03280a3018b03144e389c106ce26fa062ca2906da0dac5134065811e103406f8065158e023c06388c709b612140da80c502f90196563808f018e00141ae8b4d118e03ec07e8289035a04e4032846481fb0e7404740fb825e03e656c846481bf00141ae806281bb04e404740c784062c12062c4db081e04e4057c0e10b92042a047c02f000a0d7456388c7018603142d68a0f06da0dac50380af141100be002835d158e231c047802f01ba031c12a80df00922cfa06fc27b158d03765638193005f2b1c103800506ba023404788c7018603140ac817904aa09ec086815b04620a240d68a0f14120d9c50382c3079600ba063cac7000a0d740478207118e05e413d810d04b2012205cc48b061502be2458212807b0e440f840058aaa02bc563803d0406001446381d10272103424281b501c22ab40f0817c815f04e4563803d040607ec46381e9081a11941778ad9051206b4032c0e101fa11da020c13f006900f6002810f007a2ccc486804100c9028e1168158808304f409984fb018603144c88ac7118e028c05089b7159604341448041120a2834057847f1412040c19480c709b60cd405c40c787820ef405cc7230e4e140437f40a3827a04340208ac7014602be0dd8b5f02b1010656388c7090a010458640a3818a030c5048a0d06520cd43634065818603144868065141d01a6024842a80cb24340878ac70912231c099813d0302239c0ec81c10512153c117864c808f08cc5ac40419632060201ecb33021e096455b8004804709540c04005800a04fc563804100d205dc37b820303f6001401188c7008e06bc144810b028e231c06180c51456058c0b286d30d561ca40e6806505d603e401e85910b99011e3798ac7008201a40bb86f70406011c00280230186031450681c10186031c06281c503be076c39586d30296049c2eb83eb0bd603ec271818e80d32ccc002404782820012020c0050282))))) (q (q (q (ReplayFast.packedGroup 6 0xc5a0a1c28b14c9039e29386ce81630fa4167409f851629944ba81171425001e00386ac80bf11143724037814200dc352405b8916016c024404180be0104145828f14c20cac1968b2505ae018602883910335017e020828b051e29842418b2500be28c4207881d07fe27740a189a512162b5409c82bf0a16096202fc0e7164a0a2c12a8a6b00820a3c530832b057e120c1fa840b103a2774161835d040e090c179846308ce150c090851501ae05c43454041851629a45928041066e0f6412b404180820cd40b4828b07d20d341a78477080a10841ff847d0916299c52481a503b9016e0ed81fb0406016c030404184aa01041e38afb09b501061458b25066a039c1938041078a0b6c16b8337134a0f8402f8a31081a2aaa02fc78d035217142cc805f01422774167885480830a2c40e846308d227742068121146202c404f80a100822692003c6b7000e1c2a12dc25b0e621c2420b86d684b7096c36884130da9096e20c84150e0d096605086c50d4a00a435f4257877a023a12ac28b051e2984146828b00f2297a129cb5b021d093e145828f14c109362438373064109161de83c50579090e14581ed03ea012452441dd851610c407381dd142502f621c80bc844b185c112424189a62b92103c375040d04a618a8128847303b40664237802a004c4ac40b3864602ca118c5250cdd08b61458127025a2b240b880cd01b2060c0ce809c81bb10ec09640b5851a004c08c40b387f60c2c200817f037a037203dc0b3016a01ea0efc5b90b8a0d82051c0a30c5d03762458309013a12cc0ef84cf01b908a61fd813100062bac112c60d026d07861198b5a83b7076c0f0809c808b01bc58f82db166604fc042810b008a00ca111c323080508860858adb02ca047a10fc1a309a9082e006820a843b19e4275421780d20a3c0914215834610d2109c5bb08e1084614684390259082e08b8156840f0dc4028406b858e195c149830f053201aa0ffc19d01bd064e00a819281cb10ec07240978446025a020c2db008105ee243817a83fb10042c041bd845606f20a7c28d029d07e62778479080212bc117858083ef0cf414f4097843a0e5c04b41eb947e0ca451b41e7866209020dbc98d133201644cd416b851e05aa035c1b7089a01aa0ddc3bd066e0f841c4409b837601941b24087813607f404341e589060c320f1c485017505e6103817883b30a2c50941c186b607ac27a41bd8a2e2c520a3c00f028d0656077849a828b0a3c09340af832a02ba0a1c3f9028a0b6c0a141b987f20ff425a41b5832e2cb2058c1a90161020e24481aa807308a4041803880fb089403e41b38816116a0d7c43702561a2420e41ad87f20afc161866d0736118c0e885510a320e1a0d5c209009305fc02481808337120c185830906e20cac028404983b20124087419388760db40a3408d90ea1634026408981122acc046404b901e0dfc106804b011905f607780cc82f70dec1854175843600f405c403f851a0b2c01f41738912082c032832481fb097407e415382a610ba0aac00f02a9057623e883e82a708cc37140ff83d6093207ec3cd0155011617a804481cb0d9c0a340c3893a01341c08732818320cc09540bf8422030a05ec28d029902ee4058325040e09ec0c98049821a094c02440b1954e214c02f4099890213ca023c0f50529005e00b8046807b005c01e408f802e0eea032c01700c901f600b808e80f3005c1a34071802e1f02030c01702b9016e00b8a2a8093005c0244051802e0fca01dc01709060b0c5a6830d05b20eb2018cab9024d007621c82b6802f2cdc00b401b89160c8c0cb84b6803310dc091401791f600ec00b806105820afc018835d05a2225c14588b302022d140164017807602ec05e80170f9606b200bc8b3007600c443f800d0032005c164801b01f20c3c215819a80370a2c05e80bf022203e4187804f0306055c43680ff111d005e43f8031113a028400b80e5051606d200bc0c1017602f400d877d002e1d2200dc0c1017602f400e801b0e7d00660188051113a028404c8019123a045c465405180620b2423d818b0c1a185c006828b017a02fc0aa80fb061e013c0c18051119e14a409b88cc80a3003406080bb017e055c08b88a3014221cc3b180070e9100ee02d803b00f20144038828b018202ec444888106da040443c81510c2e07e416880b080a301e4028892310f501e6038807d00f2003c00688b680f30f7c1f3807100fa0e2401d828b00b6014406080bb00f2245c07e88b7117e22b4164843b03ee0d9c45c80b9061e15da07ec07100fa014401d80bb07be0f9c1c4828b017e03f40bd817502e624941b4815282e710ec0b9417b80a200ec038807d07be0f9c1c480fd123e05f448d80b9061e05ec48e417d817602fc1b5815383821fcc029876c81fb0b24072c2cd123901e61ef83e707120a2c07e82c9116e227405080e500f2122c186801d064e059c0ce88cb02fa060c0ab40fd851609fc13c828304e206ac07e88b7117e19ec21d836703ed03f60a980e581fa246c072892481fb040407e8369123d054e44e88ab113e10ec0a941ab87be0f9c1c4817581720c3c07c417386da07da072c36d020101f6491805080e301444918b1f00e20f7c1f382c102e60e1a038c03b0516016c160835d0202225a01dc05b00a2248c43e803b05820d7407289231676) (ReplayFast.packedGroup 6 0x409d4135800204d2098c001026104be000812e825b0004096412b800204aa093c001024d0496000812482470004091411b8002046a08cc0010231000e0008002805b00040164143800216c209cc001105500c60008439062a00c432b40c793de031c4ee40e180020532063c9ed018e26f441d80e113e6040e239893d0c1617fa070c9fb01c2003c4b54053800207a402940c7818e27ba073c4810355031e06389bd13e627b421c89f50136275c0c38001025a16ec11c893c81c3000411440d380020a92063c03d0173100458840b18002072201dc001025a16ec076803b106a0332032c001072500f64fb803d00ca00044f689f9087604ac2498329105d02b621d817680cb01944fb40ab8002046c054caaf08a901964e68065007a27b404289bd033a00ec49e40a1817206ec489409f81de0142047c32f127d019601e89ef13da02144de80650002046c557893d01da1fb44eb4085887601c621c8a0080cb000409685bb013a060c06781110002046c55788570c59015e4ff833913b100f601e8057037d018616481471002181202fc05b13fd015e244805680b70c5402a4057841201940bf403d807a27da02ac18d029e03e415889148087100441d403d939a27b401e89bd03a627c44f9804313ad014e4f889f513ae061c0be403d93da01540e9863500a610e44ec803d13fd014e000811b155e275c00081a300a5015600089c30872074c4dc81a302362abc029caa7024222945614051835200d2021c1a3087201060778034807b068c1eb403b81da00d201bc001006a04b40ce85bb08a62cb201ac001104100ce0008248804f0004157812280470004308400789060c2c01e81e480030a341458a5f049e008c16082bf0516009c23e803514ca000408681bd000d0006011885505160afc160802713ba00ec535847d06ba0b440008111006610041218a6303b213c451880e30ae62692019c023004e00cc18e80368067009c23e83ff0046215414582bf05820dc44ee803b14d60d741688001006601044898a4903ea15cc58f89a48083008c1a78036806b0bbc22c810b0ea61332013c023057e00d422c8027021500d601d8153004e0102003c023000e00d4223844b0e2500d601180348083008c1458a6b14ca299c2938007006b1c5c2248734804f00ec0a9802310aa00041458a6b13ba299453385270dea0414381824303ea122c524400780461ba402f86de80030a341458a5f051e0a2c530803b14d6008c58f8121128e0104028800104362b6c02d803706a60d5c1aa831d004e299c081804314ca149c003400180a201041458121114a014c518840d05160a3c524802314c2215458f82c1051626944ee80a1051e2984000835d060a0ee401a82fb0d9229a40ce805509ba03fc357405385160a3c530802310aa04844528a4913ba2c7c4d282c106ba014a028c041051e0a2c0118a610242244c52488a5057e0b041df82d706ba0142029c0010a1d0146147828b0046298442a89dd163e26940cd803514d10106011828b051e298442a8b1f048a00dc020828b128e27744d2834d069e009c054804301421b0c35280090d7900ee01188ba806f0afc16082d7040d00d600080a1034a0bea019c3fd0372023c257402987360e84183402380462c92012c051069e0d545874023807601c4127803504360dd44898025103a00dc01182f5063e081a011c033004602aa013c28b00c1009614589a5004e00d401d8071049e2074056821b091600a438c86c5004a1aa417a8207018e014c3594029804e00d401d8071049e2074056821b1226122c34284a1051600a401582f5040e0c745358a6714ca0fbc0734027806a00ec038824f103a02b410d848b006e1bbc37886bf00ae009c35382f5040e031c02986b080af0a2c4d24035806e01c401d824f09422074042810f15b6083c12580350de21afc02b86ec806b00ec0388037010a093c40e84a1021e2b6c107824b006a1c6436280570df100d601b8035010a0a2c085850b134a00a601580290d4900d601b8071006a021601b8071010a043a01bc13f006d02562458048810b0214161403780e2093c01b8375058500de04a8071049e20744098036812b0bd40af403780e20a2c4d28947049e20744ee803712e9023e11784c480e30b641458a65051e298415d82ed00762b740f2830d060e29ac534847d0742299c1f780510a4e0d543928739098212f437e82410e7500ee145828f14c201c401d83d906ea023a038c3e10161018612d843314c500ee14580710a860a3c5308337065a120c19586850076018415d8b0a80e3010412a828b051e05a41e3809508da298457d84db0996134419586850076018403882f104b6298a04ac0d3078e09544698143013e010416283a307de131409c826b0129034e12a828b14d6234c0a1809f0082070c53385270dd21b6439a86fd05e6133422b84050dea03840698a30838709544698143013e010416281c302730a2c1fa83f90802076453183ed01de28c409c80e0838709541e38afb012905a60a1809f04aa0a2c14786eb03861cec0b4873705e613342028a6b14c2149c53381db88fa18ca0b4c255013e1bac0e1873b02860a2c1478a6b14c2149c53387b304aa027c37581c30e76050c1458a6b0a5a149c1478a6100821b6c15d807106061c74386871f05c6105c1a0829d09fe)) (q (ReplayFast.packedGroup 6 0x2bc2088487080a20ec31a80b1030e01ea057c01102762abc029806f01da1fb408c85b9150602e411c8187150101be008812f158201bc2438947018e253a037c06f06720c9c0ae8954813705c42e08272811f2a54008812f1582121c03783390a9e102c45a8327094a2a4a03dca67018e107a015c13b155e014c22a8a7c804f07b41ae8100803b014c002801d0022121c04d8a49018e295a00ec09b14a10016029800514c2021400e897712f210e410b401d8006185c52f8a6506d20b2c00e400580a602140018617017e00144be8a7b03de10e45444005810a000c30b800512f614a44c04005810a04bc2c3807b0006185c24981190b8a16e405782c90a52055407d82b306220c4c1708027076602f404781a50196035c10c8113000a036444c823f038e079a002c07b000a08fc0e3802b07ca01fc0b788ee817b0ecc17080ef01da07dc25c89110ab902be04281190cd2016452880bd025e124c03380af073e0bfc1878315150201b40cb8517096603fc02740bf80a6021400186170232179405f897d135229ec164836306be03e407d83410106294c06183391515030e4838909091a0c64544862705a6075205fc35d010a04643348369017a016452840bd891208240bf806d0a42060c1188a80810b0054008856680df06840af405380f2014c50d80ab00f201bc4f78053815602144ee805d00a502ae026887503c2030a042c06f01560212056c1a302d102ae02c8a12810b01bc0418a1080af04642f2818700ae14e203ec00d0022258a037c06f091e02b403e8083015602f40428059134502f602c8a5481670d1406740ad80de18d403e8083091e02cc0568265030e29940cd8974815b29240568a568167296402c8a66815b02b4132831502c6268a056c98304ca25ca052c1a102d101be03e8405014a102c599813f05b601bc10081d10216047c0b28468814b06c4205805f036225fc4d58a95031e04ec09785c50ce2165424980a4815726940428a62811f01a40d285c5030603640ce88de80fb01e403e808314a501f603c807d12fa0034055808f150d02ae0068407151a02a608c821e814302a406c408f81de053203ec07d00f2023c31a8a8b0022020c529818701a501f603e8079010a023e24789a8810b004402f407d950e20ec111817a80d7102c4fb403d802e00f4038405f823211ca01ec06b13da005c02f89bd01de275c20589f7034600f401a405f80be005a030c017081627b400b807d137a02140478061087610344e9406187fa01844b4408580d626f403e89ed014227dc4eb81a3010a0102050c06b137a01f44f6808501de046c557822d0f1a27a203ec01700fa01c2047c40d139501f600b840b13da01ac4de809b13ae01f401e804080fb068c4fb406b80d627c2038c40d139901ae202801680bf0ff40d5401b80361ecc036822b1629015e140815280a7020c4eb4033830e00ca017c0130179005e017801713da26f44ee805313f227cc1638141131e004c0724053802e27b402989f113e610e40ad896880a727b4102898f002627cc21c82c7028e000c3298617163a2b5416881110bb22d0a01bc36702d500be4f789dd005e27b424189f3018e003c4b4402f93de27744f68037010a00bc4f881230c1627cc2ff893c806f121c00b89ed1076038c01b89dc8087065c059402f93de277401789bd13ee27b44fc8043000217044eb861903b627d2021c9ed01420c3c18d89f2805f27bc4fb89bd005e27b402189e513ce10e4095809b158218644ea4043890e005c4f68205006d00f621c89f2806f27cc4c780318026031a017c04313dd005e4e6801700ae01ac0178031006e26ec4f189d50952279a01bc9ed00e227e421d80528063005c017806b13da00c44dd89eb13c6275421d80aa806300f402b8017005e01ac4f689bd006210ec1b3814502562b2424989f101de05f403e80cb105e0c9c10c80ef0876048c30a81ef02362abc23c848d107200d40a4819d023a13842e885430bd602fc060403193b627f407789ed0342021401a402f80d6005c02b82f9007a27b401889bb005e27ac4f1843b0256124c08d8aaf090a0cbc417819d064e13842a180c103da0602018c03d00d6015c00b89ed006e01c4018843b00bd01c617c89ed138e031405689c4806f01ac01e8485002e27b44de8037087600ec08d8aaf032e037c0ce808e806f27f40778071006d01ae4ee801700ae00f44f6808500d600c41b3817713e901ae04281451572193c03589f2806328040188a0280af277402b89ed137a27cc08189f080af27bc00b803d137a039c4f6808500ae275c09181270256182c3278ac100d60ce44fa405781ce27b4042812b15821d5c02b40e793da0214241803b1279037655c8126818f000c11240a98232171200bc9dd007a26f44f6801701ce27c44f9807d8872046c05489d680bf049c56489f101de05f401a818303fd005e01e80c713da005c4f6805f006227d200bc4ef0902015418781fd03f206642a7801709b206cc087847500f9000600080dc8147000405141a5800207120cdc0010415064600081ae82ab00040aa40c18002030200cc001003100160008004831f00040c74101800204020c6c0010321034600080d082d3000415041678002129a0afc00102cd056600081ce82af00040ac41538002055a0a6c00111b9051e00082348277) (ReplayFast.packedGroup 6 0x10406c843b0b8a023c4fc4047880a0ff453e8a5101de02ec0da89ed033a09a404281110022109c4d34039803200740228007080a0ff402e8047042600e4096819d036a01b201cc2130c1a102c20283fd07f20654134818302220434085845f057e0b0c1628297061e06e425b81c10072013a023c0071356295405d89f100220214076894c80570114003401d808e102c2068a31147e00744ce813f166601140f68a35009201c4015804d148210ec1b3808c803b011c2068a31080a28e400e8a35147610e416380bd128501260c48a3a803b10342058a3f07fa016c0358a2d0106012452081ed003901ae02c8a3080b701c420683fd012629042028a39146228ec21b8a0502b625c2015c3fd00e202ec5164019803200ac023c40d146d00ae20680191462103451e8315081628fc2028a39140a03dc4a140198816101400c8a611426298c534838f14cd006600c84051526102c5108005154203bc54f8051086e2a6200cc01900fa011c077840b00b60284015821504ca2a0a015c31508160ff41fc838b1506296c05d806b0172024401540a181de00141c58aa2808f0c542058a23008e250203ec0190816286c0028a8f151a06a40208069886e2a2200cc019080a2a1a00cc40b080a0ff418a8a1d12fe2a540028a97003229f44a680ed042a295405d81df008a27c403e8068803310ec00c408b9396273c04589d0813325c4005899c81230c5405b4085814220d40d2406386ea018a040c527086e0204093406f886e2992021c04300dd01fe5278437149901ee551843715350096042802513d901b652b843714b900661b3801880cf0b440d64031809600c2014c3370051012e21d8439153900c60618a84805708f44d8401d8022034200cc00f0121004e0ba809506ba072a003c993000e286c0398a0500e6006400e80531432004c0188a111426014c50c813115d6287c21c82c7015a0adc0158a22803b289400e8a1100ce01ec50c401d944a05b423f80bb137a012c21d836b036a067403681ed002602d4098801d0b8a169c22e807e803300640298a1900262884509831501f2053c070406780260d9c4b78109143d00660338a21144a284c5088a1f0a4e0c5421b8019025a04ac56f81710b120ccc33789bd030609ec212817880f701745094067944a028c052404b8476019a018c20900d900ae1ae836900560262003c073140a00c40258a2300f602cc4de8053144a07d4003835d0a8901ee01880730096288c05989bd004e2842025ca050096068c50f805300f62892025ca0500a628941538a1100ce122c0ba809506ba07b42088405143e0ffc0c88536806328640188a1f090e004c0638a12806328640258a13143e120c018404b943228940398a051446034c0258a1081a7289450c8a130916287c1638193017626f2013c175004e0252068c3290b550316090811104a1030e21b8a7e803f045c166801e80e72b541ce811f02c201ca05fc2cd02b102f606e87108173055c13040b386fa001a058c27b16b62cfa057c47f017501d65ad811f021e09bc107406780ce2864502805300e9028e21b8a1e812f06740bc4067943a231450c8a11119228140298a2500ce286c04b84bb024604ac0968adf0d1205c40518a1302ee288403681b5143e07b40ce85130a2a14bc06c8301154e03cc07883b5048e2c22051c053144a0dac0f189bc812f28145088067143628745118a13025604b42498171101a0c5451081b5033a191c4a0406780ce26f4509812d031625ba047c01500d1015e02b8a4480df01bc538408d8256124c09c84c301810226109800080f710dc0b4407781aa0222037c43714dd019e1be817480ab00440fa8166803707c400d404b81360002021c439087629e2017c1070245006e021801a804b003c11b4021891602ea00ec01506d2052a002c021003a014c53e802500960094010802f000a0074026812101a2003c4c44025805e014c012803c804301dc017400580420154002801d14c5015602980548043014c52f8005805e001402980590041015602f808d002a00f2017c08300a600bc02f808d007a0054528402f8106007452a402b841a00f2012c015031900860e6803c803b00140e68053007a00740028083002a04fc5998561021607b408880a3128a00844a8401d80a600f400e80048043061c059401d92f600344a4813f110a028a002c02b005e009400e8053000a00f427d804d10ea0234090811112c618f4007802112ad0096017802b004a00ac00e8053000a00f4026812100aa256a012c01d00a6001401e8025009a012c090896100ab003c0684025803a0014029803d00aa0c54187820d009a21d4088806703060094007896704a611ec2008233096d019e06781530b76003c1088964805f00ac02989a6805700740298005007a00ac026812112f602d42e28b34805700740298005005600f2010c1350b0a000c32a84390596045c22881530042061c04b402b80160134012c12101a1007600e8025134600bc52b402580a600140b9803c803b014c002803d02e62942002c005003a014c24389a7134a005406389ac803b0074008800500a601bc03d802b002204ec55780ed0fda0934033808f1072191c0708121033a10e454d840b0a9e22d40d981f3055a11ac19682ef004901ee008813b155e11544a6406f803a0044002805300de))) (q (q (ReplayFast.packedGroup 5 0xb60018126804b000c091401780060192009c073133a000c01689af000e122c01d8127024a2ae45758623002624dc05d89391266009409b4013802e24ec0098938805b00b42458752805b00b4039899c805b00b40ce89ab00060104003402d813a060c0018007024e2b240be89aa8057000c05240278006050a00ec0eb033e126a00bc073133a0014003400b81c2000e0398003001628c2001c0170016000c02280071476267405f89708017000c00e81df0232005c02980450546002c01384371301009e00b8053008a0a8c0058986803b00ac00bc073006a00740184011954e060c04b400180c2000400b4003802200c403980030022290421b8a3a803324bc0c78934800700444a98437130210dc013802d006e000c52b818d00ba002c4da4003800200b401b8007003227cc006805f00062a2454880db030a2a6200cc01904f602c41db8086804f018c21b802d002200e44f982a300aa009c52b4039903a0df442a82d700ed00de037801114d500b60088045006100460398011006e01e40558053010603f42a7804503d60cd401680fd139a00e4516402d837e28bc4e7899f115e291a008c043084e001c008803700a628c2008c427006e01e4008887500a610ac01689cd00b228b2016c875021a109c579810b02660004090842b00a628bc52189cf133e291401e802d0ac2019a008c875006e014c2158079091a004406d8265036e055c4e44043806e014c0418a2d006e014c51d803700f20004021810504421192021c079008a001c05580010106043c09e80a7007a0fec28e823304a500f60298aff15fa07ac19a808b146e00e60df81b700b21182008c039139e00444cf4037803a00da01cc057145d00de0398035806a10e451a403580e628ea00ec0051432012c0028439143d006616c83790585000601a8001003a00642058a17000a29dc53a8a73086e027a01ac001081629a4000801d006a284c0028a6a806b000401a89dd06d6299421b816a806b13ec00c8001003a0ff405d8039006a10ec01b403987fa02ec27d801900020074022800701de00e403f80508073068c0378040806b285452580ef0346010c01a4019800210145314001880a0004543801d000200640028a8f042601a4096401994360006000801d081610145118a95000a084c03d812c80030074000800500a6001c50c813f01060134508803d002a02a2000c01d080a006401c8047143a001c5128a1916660d9c000843b03da25040b8811b018203d414d86470ac612fc20d4047808e00c40564047880a0ff40238049152e295421d80bb0246023c4f840498092022452e404981de0ff405d81b5033a) (ReplayFast.packedGroup 4 0x3bc07480190342069c52e88ef11d629543ab8a5714b2045429380810bf6125c1a1821c803300b45648013019e04440048395006100060048007054e00dc0a88001005a2b240188aaf0006120c00980191016060c0ce80cf018a2a9a001c02508fa004c0048015034200cc0018a9e802b001c153800b002a0004010801a8007000c0044025804a002400382a70016005400080210006006a012c009000e0a9c0058015000200840098a5b034200cc01e8a9f0ea62a5200dc0070016003c4b9401989160c92009c96f004a075c003c01300122864003848b00762522009c019000e122c05d8045002600dc00b815712790066003809503da05d41ae800900a6289400d8a210322287a003c00714a2002401b801901362a0a00cc00714a2002450c80370b8200c45578455067229f43ab8a80800f018c003881d05ae215405982cf07c200a2003c01902160484022800680330114015810f0242001e0048007004a008c076801880570024029822700e9007e0158008802f005c004c0731462007c51a8971001e28144a1802d0b0a2b2455c8831001228ea00fc073008a02640054009803e00245a44003800602b201ec003008100ee001803a8073000c0954033800600ca01bc003025900d6006800a8047000c011402f800600ba018c0030235)) (q (ReplayFast.packedGroup 2 0x5c0014005928e005c5094003929600060048001002600f40038003002a00cc005800f13061d5c4bf400180020024003802d1592000c00980050342297400c80cb01de29543ab8a5714b200fc4b940198012006400981110192215c0114019800200240168ac90072162400184bb0026001400e80cd019e) (q (ReplayFast.packedGroup 1 0x1c0048b3f04f604440908037004e05c40084007801228440f180af04f6288c51081210251000e00189bd001a00ba001c017006a24f2000c0011436) (ReplayFast.packedGroup 0 0x50002000c4b78017125d000e00f8003000e002400b89448013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17833 : (runProg 6 (evenMask 217) (s17833,get4 s17833 0) p17833).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 53] [63] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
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
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h11 h35 h50 h51 h57 h66 h69 h73 h74 h75 h85 h99 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u74 (R u66 (R u65 Z63 65) 66) 74)
  have u70 := (R u74 (R u66 (R u65 Z66 65) 66) 74)
  have u82 := (R u74 (R u66 (R u65 Z69 65) 66) 74)
  have u98 := (R u74 (R u66 (R u65 Z70 65) 66) 74)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s17833 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z5306,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u85 Z1501 85),(R Z7482 u118 118),(R u85 Z1501 85),(R u85 Z1501 85)⟩,(R u113 Z2550 113),Z3619⟩,⟨⟨Z647,(R Z6070 u70 70),Z647,Z647⟩,⟨(R u96 Z1654 96),(R (R Z7773 u35 35) u99 99),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u113 Z2930 113),Z3864⟩,⟨⟨(R Z1037 u82 82),(R Z6566 u98 98),(R Z1037 u82 82),(R Z1037 u82 82)⟩,(R (R Z2109 u9 9) u57 57),Z3109,Z4533⟩,⟨⟨(R (R Z1306 u73 73) u81 81),(R (R (R (R Z7004 u35 35) u70 70) u99 99) u118 118),(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,Z2341,Z3337,Z5066⟩⟩,⟨⟨⟨(R Z272 u2 2),Z5508,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u32 Z1534 32),(R (R (R Z7536 u35 35) u82 82) u99 99),(R u32 Z1534 32),(R u32 Z1534 32)⟩,Z2667,Z3703⟩,⟨⟨(R u11 Z735 11),Z6146,(R u11 Z735 11),(R u11 Z735 11)⟩,⟨(R (R Z1865 u98 98) u99 99),(R (R Z7795 u35 35) u99 99),(R (R Z1865 u98 98) u99 99),(R (R Z1865 u98 98) u99 99)⟩,Z2984,Z3885⟩,⟨⟨Z1148,(R Z6634 u118 118),Z1148,Z1148⟩,(R u74 Z2169 74),(R Z3156 u117 117),Z4673⟩,⟨⟨(R u11 Z1374 11),Z7106,(R u11 Z1374 11),(R u11 Z1374 11)⟩,(R u112 Z2385 112),Z3437,Z5138⟩⟩,⟨⟨⟨(R Z403 u70 70),Z5712,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u32 Z1578 32),(R (R Z7604 u35 35) u99 99),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2743,Z3767⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6349 u82 82),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R (R (R Z1922 u69 69) u97 97) u117 117),Z3009,Z4211⟩,⟨⟨Z1191,(R (R (R (R Z6797 u35 35) u68 68) u82 82) u99 99),Z1191,Z1191⟩,(R u48 Z2253 48),(R Z3210 u118 118),Z4757⟩,⟨⟨(R Z1411 u75 75),(R Z7404 u82 82),(R Z1411 u75 75),(R Z1411 u75 75)⟩,(R u112 Z2430 112),Z3501,Z5186⟩⟩,⟨⟨⟨Z565,Z5857,Z565,Z565⟩,⟨(R u32 Z1628 32),(R (R (R Z7734 u35 35) u98 98) u99 99),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u119 Z2833 119),Z3831⟩,⟨⟨(R Z984 u81 81),Z6440,(R Z984 u81 81),(R Z984 u81 81)⟩,(R u48 Z2035 48),Z3051,Z4349⟩,⟨⟨(R u96 Z1238 96),(R Z6894 u70 70),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2305,(R u112 (R u96 Z3309 96) 112),Z4926⟩,⟨⟨(R u96 Z1450 96),(R Z7446 u98 98),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2477 112),Z3557,Z5261⟩⟩⟩,⟨⟨⟨⟨Z160,Z5368,Z160,Z160⟩,⟨(R u85 Z1510 85),(R Z7494 u82 82),(R u85 Z1510 85),(R u85 Z1510 85)⟩,(R u113 Z2605 113),Z3637⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R Z6098 u70 70),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1658 96),(R (R (R Z7777 u35 35) u99 99) u118 118),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u113 Z2937 113),Z3870⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R Z6575 u35 35) u99 99),(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,(R (R Z2133 u73 73) u97 97),Z3119,Z4579⟩,⟨⟨(R Z1328 u10 10),(R Z7016 u70 70),(R Z1328 u10 10),(R Z1328 u10 10)⟩,Z2345,Z3384,Z5070⟩⟩,⟨⟨⟨Z310,Z5603,Z310,Z310⟩,⟨(R u96 Z1548 96),(R Z7545 u82 82),(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2673,Z3712⟩,⟨⟨(R Z772 u75 75),Z6162,(R Z772 u75 75),(R Z772 u75 75)⟩,Z1879,Z2989,Z4019⟩,⟨⟨(R (R Z1172 u21 21) u55 55),(R Z6678 u118 118),(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,(R u11 Z2205 11),Z3164,Z4693⟩,⟨⟨(R u11 Z1380 11),(R (R Z7138 u35 35) u99 99),(R u11 Z1380 11),(R u11 Z1380 11)⟩,Z2401,Z3446,Z5144⟩⟩,⟨⟨⟨(R u74 (R u66 Z502 66) 74),Z5743,(R u74 (R u66 Z502 66) 74),(R u74 (R u66 Z502 66) 74)⟩,⟨(R u32 Z1582 32),(R (R (R Z7688 u35 35) u98 98) u99 99),(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2750,Z3774⟩,⟨⟨Z894,(R (R (R Z6367 u35 35) u82 82) u99 99),Z894,Z894⟩,Z1931,(R (R Z3025 u51 51) u57 57),Z4231⟩,⟨⟨(R u32 Z1203 32),(R (R (R Z6848 u35 35) u68 68) u99 99),(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R u48 Z2261 48),Z3234,Z4775⟩,⟨⟨(R u32 Z1418 32),Z7412,(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u112 Z2434 112),Z3510,Z5213⟩⟩,⟨⟨⟨Z621,Z5883,Z621,Z621⟩,⟨(R u32 Z1642 32),(R (R (R Z7739 u35 35) u98 98) u99 99),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u119 (R Z2837 u117 117) 119),Z3848⟩,⟨⟨Z990,(R Z6494 u98 98),Z990,Z990⟩,(R u48 Z2048 48),Z3075,Z4363⟩,⟨⟨(R u96 Z1245 96),(R (R (R Z6937 u35 35) u70 70) u99 99),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2313,Z3319,Z4970⟩,⟨⟨(R u96 Z1457 96),(R Z7451 u98 98),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2481 112),Z3564,Z5265⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),Z5404,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1520 32),(R (R (R Z7513 u35 35) u82 82) u99 99),(R u32 Z1520 32),(R u32 Z1520 32)⟩,Z2628,Z3660⟩,⟨⟨Z671,(R Z6115 u82 82),Z671,Z671⟩,⟨(R Z1734 u2 2),(R (R (R Z7782 u35 35) u99 99) u118 118),(R Z1734 u2 2),(R Z1734 u2 2)⟩,Z2959,Z3877⟩,⟨⟨Z1095,(R (R (R Z6583 u35 35) u99 99) u118 118),Z1095,Z1095⟩,Z2138,(R Z3128 u57 57),Z4605⟩,⟨⟨(R Z1333 u10 10),(R Z7082 u82 82),(R Z1333 u10 10),(R Z1333 u10 10)⟩,(R u48 Z2360 48),Z3397,Z5083⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5668,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1559 96),(R (R (R Z7588 u35 35) u98 98) u99 99),(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2678,Z3758⟩,⟨⟨Z777,(R Z6310 u98 98),Z777,Z777⟩,Z1891,Z2994,Z4067⟩,⟨⟨(R u85 Z1177 85),(R (R Z6734 u68 68) u82 82),(R u85 Z1177 85),(R u85 Z1177 85)⟩,(R (R Z2237 u75 75) u99 99),Z3175,Z4711⟩,⟨⟨Z1395,(R (R Z7143 u35 35) u99 99),Z1395,Z1395⟩,(R u48 Z2405 48),Z3488,Z5152⟩⟩,⟨⟨⟨(R u11 Z518 11),Z5750,(R u11 Z518 11),(R u11 Z518 11)⟩,⟨(R u96 Z1602 96),(R (R Z7697 u35 35) u99 99),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R Z2759 u50 50),Z3813⟩,⟨⟨Z936,(R (R Z6384 u82 82) u118 118),Z936,Z936⟩,Z1977,Z3037,Z4275⟩,⟨⟨(R u32 Z1215 32),(R (R (R Z6853 u35 35) u68 68) u99 99),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u112 Z2275 112),(R u119 Z3254 119),Z4854⟩,⟨⟨(R u32 Z1426 32),Z7420,(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u48 Z2458 48),Z3530,Z5236⟩⟩,⟨⟨⟨Z628,(R Z6002 u68 68),Z628,Z628⟩,⟨(R u96 Z1646 96),(R Z7747 u98 98),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R Z2865 u55 55),Z3856⟩,⟨⟨Z996,(R (R Z6500 u35 35) u99 99),Z996,Z996⟩,(R u112 Z2067 112),Z3087,Z4399⟩,⟨⟨(R (R Z1278 u9 9) u57 57),(R (R (R Z6962 u35 35) u70 70) u99 99),(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,Z2326,Z3323,Z5058⟩,⟨⟨Z1476,(R (R Z7455 u35 35) u99 99),Z1476,Z1476⟩,(R u112 Z2485 112),Z3589,Z5279⟩⟩⟩,⟨⟨⟨⟨Z262,Z5453,Z262,Z262⟩,⟨(R u32 Z1530 32),(R (R (R Z7531 u35 35) u82 82) u99 99),(R u32 Z1530 32),(R u32 Z1530 32)⟩,Z2648,Z3686⟩,⟨⟨(R Z697 u10 10),(R (R Z6135 u35 35) u99 99),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1818,(R (R (R Z7788 u35 35) u99 99) u118 118),Z1818,Z1818⟩,(R (R Z2971 u50 50) u57 57),Z3881⟩,⟨⟨(R Z1116 u21 21),(R (R Z6600 u35 35) u99 99),(R Z1116 u21 21),(R Z1116 u21 21)⟩,(R Z2159 u10 10),Z3147,Z4627⟩,⟨⟨(R u74 Z1349 74),Z7096,(R u74 Z1349 74),(R u74 Z1349 74)⟩,(R u112 Z2375 112),Z3428,Z5116⟩⟩,⟨⟨⟨Z356,Z5702,Z356,Z356⟩,⟨(R u32 Z1574 32),(R (R Z7599 u35 35) u99 99),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u49 Z2687 49),Z3762⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6322,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z1897,Z2998,Z4147⟩,⟨⟨(R u119 (R u85 Z1187 85) 119),(R (R Z6743 u68 68) u118 118),(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,(R (R Z2241 u75 75) u99 99),(R Z3205 u118 118),Z4723⟩,⟨⟨(R Z1407 u75 75),(R Z7400 u82 82),(R Z1407 u75 75),(R Z1407 u75 75)⟩,(R u48 Z2410 48),Z3495,Z5178⟩⟩,⟨⟨⟨(R u11 (R (R Z533 u3 3) u9 9) 11),Z5785,(R u11 (R (R Z533 u3 3) u9 9) 11),(R u11 (R (R Z533 u3 3) u9 9) 11)⟩,⟨(R u96 Z1606 96),(R (R Z7702 u35 35) u99 99),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u119 Z2823 119),Z3826⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z6418,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,(R u119 Z2017 119),Z3047,Z4307⟩,⟨⟨(R u32 Z1221 32),(R Z6886 u70 70),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 Z2286 112),(R u48 (R u32 Z3283 32) 48),Z4904⟩,⟨⟨(R u96 Z1440 96),(R Z7439 u118 118),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2472 112),Z3540,Z5253⟩⟩,⟨⟨⟨(R Z639 u9 9),(R Z6030 u70 70),(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1650 96),(R (R Z7762 u98 98) u118 118),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u113 Z2921 113),Z3860⟩,⟨⟨Z1010,Z6530,Z1010,Z1010⟩,Z2083,Z3104,Z4483⟩,⟨⟨(R (R Z1301 u73 73) u81 81),(R (R (R Z6996 u70 70) u98 98) u118 118),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,Z2336,Z3327,Z5062⟩,⟨⟨(R Z1488 u21 21),(R (R Z7460 u35 35) u99 99),(R Z1488 u21 21),(R Z1488 u21 21)⟩,(R u113 Z2506 113),Z3615,Z5298⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z5353,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨(R u85 Z1503 85),Z7487,(R u85 Z1503 85),(R u85 Z1503 85)⟩,(R (R (R Z2574 u82 82) u98 98) u118 118),Z3620⟩,⟨⟨Z654,(R Z6074 u70 70),Z654,Z654⟩,⟨(R u96 Z1655 96),(R (R Z7774 u35 35) u99 99),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u113 Z2933 113),Z3866⟩,⟨⟨(R (R Z1041 u68 68) u82 82),(R (R Z6570 u35 35) u99 99),(R (R Z1041 u68 68) u82 82),(R (R Z1041 u68 68) u82 82)⟩,Z2110,Z3113,Z4547⟩,⟨⟨Z1307,(R (R (R Z7006 u35 35) u70 70) u99 99),Z1307,Z1307⟩,Z2342,Z3339,Z5067⟩⟩,⟨⟨⟨Z300,Z5537,Z300,Z300⟩,⟨(R u32 Z1535 32),(R (R (R Z7537 u35 35) u82 82) u99 99),(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2670,Z3704⟩,⟨⟨(R u11 Z736 11),(R Z6150 u118 118),(R u11 Z736 11),(R u11 Z736 11)⟩,⟨(R (R Z1869 u68 68) u99 99),(R (R Z7796 u35 35) u99 99),(R (R Z1869 u68 68) u99 99),(R (R Z1869 u68 68) u99 99)⟩,Z2985,Z3886⟩,⟨⟨(R Z1169 u21 21),Z6648,(R Z1169 u21 21),(R Z1169 u21 21)⟩,(R u74 Z2172 74),(R Z3157 u117 117),Z4685⟩,⟨⟨Z1375,(R (R Z7119 u35 35) u99 99),Z1375,Z1375⟩,(R u112 Z2388 112),Z3439,Z5140⟩⟩,⟨⟨⟨(R Z404 u68 68),Z5727,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u32 Z1579 32),(R Z7613 u118 118),(R u32 Z1579 32),(R u32 Z1579 32)⟩,Z2744,Z3769⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6351 u82 82),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R (R (R Z1923 u69 69) u97 97) u117 117),Z3018,Z4215⟩,⟨⟨(R u119 Z1192 119),(R (R (R Z6809 u35 35) u68 68) u99 99),(R u119 Z1192 119),(R u119 Z1192 119)⟩,(R u48 Z2254 48),Z3211,Z4763⟩,⟨⟨(R Z1412 u75 75),(R (R Z7406 u82 82) u118 118),(R Z1412 u75 75),(R Z1412 u75 75)⟩,(R u112 Z2431 112),Z3503,Z5197⟩⟩,⟨⟨⟨(R Z591 u10 10),Z5864,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1629 32),(R (R (R Z7735 u35 35) u98 98) u99 99),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u119 (R Z2834 u117 117) 119),Z3832⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z6444,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,(R u48 Z2038 48),Z3054,Z4353⟩,⟨⟨(R u96 Z1241 96),(R Z6895 u70 70),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2310,(R u112 (R u96 Z3310 96) 112),Z4928⟩,⟨⟨(R u96 Z1451 96),(R Z7447 u98 98),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2478 112),Z3559,Z5262⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),Z5376,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1511,(R Z7498 u82 82),Z1511,Z1511⟩,(R u119 (R u113 Z2612 113) 119),Z3639⟩,⟨⟨(R Z668 u69 69),Z6110,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7779 u35 35) u99 99),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2939 113),Z3872⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R Z6576 u35 35) u99 99),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,(R (R Z2134 u73 73) u97 97),Z3120,Z4583⟩,⟨⟨Z1329,(R Z7068 u82 82),Z1329,Z1329⟩,(R u48 Z2349 48),Z3385,Z5071⟩⟩,⟨⟨⟨Z320,Z5624,Z320,Z320⟩,⟨(R u96 Z1549 96),(R Z7551 u82 82),(R u96 Z1549 96),(R u96 Z1549 96)⟩,Z2674,Z3715⟩,⟨⟨(R Z773 u75 75),Z6166,(R Z773 u75 75),(R Z773 u75 75)⟩,Z1880,Z2990,Z4029⟩,⟨⟨(R Z1173 u55 55),(R Z6686 u118 118),(R Z1173 u55 55),(R Z1173 u55 55)⟩,Z2218,Z3165,Z4697⟩,⟨⟨Z1382,(R (R Z7139 u35 35) u99 99),Z1382,Z1382⟩,(R u48 Z2402 48),Z3447,Z5145⟩⟩,⟨⟨⟨(R u74 (R u66 Z503 66) 74),Z5744,(R u74 (R u66 Z503 66) 74),(R u74 (R u66 Z503 66) 74)⟩,⟨(R u96 Z1599 96),(R Z7689 u98 98),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2754,Z3794⟩,⟨⟨(R (R Z906 u2 2) u50 50),(R Z6370 u82 82),(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,Z1934,Z3031,Z4233⟩,⟨⟨(R u32 Z1206 32),(R (R (R Z6849 u35 35) u68 68) u99 99),(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u112 Z2269 112),(R Z3235 u55 55),Z4779⟩,⟨⟨(R u32 Z1419 32),(R Z7413 u98 98),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2436 112),Z3512,Z5217⟩⟩,⟨⟨⟨Z622,Z5951,Z622,Z622⟩,⟨(R u96 Z1643 96),(R (R (R Z7740 u35 35) u98 98) u99 99),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u119 (R Z2839 u117 117) 119),Z3852⟩,⟨⟨Z991,(R (R Z6497 u35 35) u99 99),Z991,Z991⟩,(R u48 Z2050 48),Z3077,Z4367⟩,⟨⟨(R u96 Z1247 96),(R Z6940 u70 70),(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2314,Z3320,Z5007⟩,⟨⟨(R u96 Z1458 96),(R Z7452 u98 98),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2482 112),Z3566,Z5266⟩⟩⟩,⟨⟨⟨⟨(R u1 Z207 1),Z5405,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u32 Z1521 32),(R (R (R (R Z7522 u35 35) u82 82) u98 98) u99 99),(R u32 Z1521 32),(R u32 Z1521 32)⟩,Z2645,Z3665⟩,⟨⟨Z679,Z6118,Z679,Z679⟩,⟨(R (R Z1735 u2 2) u50 50),(R (R Z7784 u35 35) u99 99),(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,Z2962,Z3878⟩,⟨⟨Z1107,(R (R (R Z6584 u35 35) u99 99) u118 118),Z1107,Z1107⟩,Z2141,(R Z3130 u57 57),Z4607⟩,⟨⟨(R u74 Z1336 74),(R (R (R Z7086 u35 35) u82 82) u99 99),(R u74 Z1336 74),(R u74 Z1336 74)⟩,(R u48 Z2361 48),Z3399,Z5097⟩⟩,⟨⟨⟨(R Z350 u69 69),Z5669,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1560 96),(R Z7595 u98 98),(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2679,Z3759⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z6314 u35 35) u99 99),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z1893,Z2995,Z4091⟩,⟨⟨(R u119 (R u85 Z1178 85) 119),(R (R Z6738 u68 68) u98 98),(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,(R Z2238 u75 75),Z3176,Z4713⟩,⟨⟨Z1397,(R (R Z7144 u35 35) u99 99),Z1397,Z1397⟩,(R u48 Z2406 48),Z3489,Z5164⟩⟩,⟨⟨⟨(R u11 Z519 11),Z5752,(R u11 Z519 11),(R u11 Z519 11)⟩,⟨(R u96 Z1603 96),(R (R Z7698 u35 35) u99 99),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u119 Z2818 119),Z3816⟩,⟨⟨Z941,Z6408,Z941,Z941⟩,Z1981,Z3038,Z4293⟩,⟨⟨(R u32 Z1216 32),(R (R (R Z6855 u35 35) u68 68) u99 99),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u112 Z2279 112),Z3260,Z4875⟩,⟨⟨(R u32 Z1430 32),Z7422,(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u48 Z2461 48),Z3536,Z5242⟩⟩,⟨⟨⟨Z632,(R (R Z6010 u68 68) u118 118),Z632,Z632⟩,⟨(R u96 Z1647 96),(R (R Z7749 u98 98) u118 118),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u119 Z2872 119),Z3857⟩,⟨⟨Z998,Z6502,Z998,Z998⟩,(R u112 Z2070 112),Z3100,Z4401⟩,⟨⟨(R (R Z1279 u9 9) u57 57),(R (R (R Z6983 u35 35) u70 70) u99 99),(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,Z2327,Z3324,Z5059⟩,⟨⟨Z1482,(R (R (R Z7456 u35 35) u99 99) u118 118),Z1482,Z1482⟩,(R u112 Z2487 112),Z3591,Z5280⟩⟩⟩,⟨⟨⟨⟨Z263,Z5459,Z263,Z263⟩,⟨(R u32 Z1531 32),(R (R (R Z7532 u35 35) u82 82) u99 99),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R (R Z2652 u50 50) u51 51),Z3697⟩,⟨⟨(R u74 Z703 74),(R (R Z6136 u35 35) u99 99),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1834,(R (R (R Z7789 u35 35) u99 99) u118 118),Z1834,Z1834⟩,Z2978,Z3882⟩,⟨⟨(R Z1117 u21 21),Z6602,(R Z1117 u21 21),(R Z1117 u21 21)⟩,(R Z2162 u10 10),(R Z3152 u117 117),Z4629⟩,⟨⟨(R Z1355 u82 82),(R Z7097 u98 98),(R Z1355 u82 82),(R Z1355 u82 82)⟩,(R u112 Z2376 112),Z3430,Z5122⟩⟩,⟨⟨⟨Z377,Z5704,Z377,Z377⟩,⟨(R u32 Z1575 32),(R (R (R Z7600 u35 35) u99 99) u118 118),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u49 Z2698 49),Z3763⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6324,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z1899,Z2999,Z4169⟩,⟨⟨(R u85 Z1188 85),(R Z6747 u68 68),(R u85 Z1188 85),(R u85 Z1188 85)⟩,(R u48 Z2243 48),(R Z3206 u118 118),Z4731⟩,⟨⟨Z1408,(R (R Z7401 u82 82) u98 98),Z1408,Z1408⟩,(R u48 Z2411 48),Z3496,Z5183⟩⟩,⟨⟨⟨(R u11 (R (R Z534 u3 3) u9 9) 11),Z5787,(R u11 (R (R Z534 u3 3) u9 9) 11),(R u11 (R (R Z534 u3 3) u9 9) 11)⟩,⟨(R u96 Z1607 96),(R (R Z7703 u35 35) u99 99),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u119 Z2830 119),Z3827⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z6422,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,(R u119 Z2019 119),Z3048,Z4311⟩,⟨⟨(R u96 Z1229 96),(R (R Z6891 u70 70) u98 98),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u112 Z2287 112),(R u48 (R u32 Z3284 32) 48),Z4910⟩,⟨⟨(R u96 Z1444 96),Z7443,(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2473 112),Z3542,Z5258⟩⟩,⟨⟨⟨(R Z640 u9 9),(R Z6042 u70 70),(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1651 96),(R (R Z7769 u35 35) u99 99),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u113 Z2924 113),Z3861⟩,⟨⟨Z1011,(R (R (R Z6534 u35 35) u98 98) u99 99),Z1011,Z1011⟩,Z2084,Z3105,Z4493⟩,⟨⟨(R Z1302 u81 81),(R (R (R Z7001 u35 35) u70 70) u99 99),(R Z1302 u81 81),(R Z1302 u81 81)⟩,Z2338,Z3328,Z5063⟩,⟨⟨(R u85 Z1497 85),(R Z7474 u118 118),(R u85 Z1497 85),(R u85 Z1497 85)⟩,(R u113 Z2508 113),Z3616,Z5303⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z5359,Z158,Z158⟩,⟨(R u85 Z1507 85),(R (R (R Z7492 u35 35) u82 82) u99 99),(R u85 Z1507 85),(R u85 Z1507 85)⟩,(R u119 (R u113 Z2602 113) 119),Z3632⟩,⟨⟨Z660,(R Z6076 u70 70),Z660,Z660⟩,⟨(R u96 Z1656 96),(R (R Z7775 u35 35) u99 99),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u113 Z2934 113),Z3868⟩,⟨⟨(R u85 Z1070 85),(R (R Z6572 u35 35) u99 99),(R u85 Z1070 85),(R u85 Z1070 85)⟩,Z2115,Z3114,Z4569⟩,⟨⟨Z1309,(R (R (R Z7007 u35 35) u70 70) u99 99),Z1309,Z1309⟩,Z2343,Z3372,Z5068⟩⟩,⟨⟨⟨Z308,Z5540,Z308,Z308⟩,⟨(R u96 Z1546 96),(R (R (R Z7538 u35 35) u82 82) u99 99),(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z2671,Z3706⟩,⟨⟨(R u11 Z737 11),(R Z6152 u118 118),(R u11 Z737 11),(R u11 Z737 11)⟩,(R (R Z1870 u68 68) u98 98),Z2986,Z3983⟩,⟨⟨(R (R Z1170 u21 21) u55 55),Z6650,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,(R Z2183 u98 98),Z3158,Z4687⟩,⟨⟨(R u11 Z1376 11),(R (R (R Z7128 u35 35) u98 98) u99 99),(R u11 Z1376 11),(R u11 Z1376 11)⟩,(R u112 Z2389 112),Z3443,Z5141⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u70 70),Z5733,(R (R Z405 u68 68) u70 70),(R (R Z405 u68 68) u70 70)⟩,⟨(R u32 Z1580 32),Z7615,(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z2748,Z3771⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z6365 u35 35) u82 82) u99 99),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1924,(R (R Z3021 u51 51) u57 57),Z4223⟩,⟨⟨(R u119 Z1193 119),(R (R (R Z6830 u35 35) u68 68) u99 99),(R u119 Z1193 119),(R u119 Z1193 119)⟩,(R u48 Z2255 48),(R Z3232 u55 55),Z4769⟩,⟨⟨Z1413,(R Z7408 u82 82),Z1413,Z1413⟩,(R u112 Z2432 112),Z3505,Z5203⟩⟩,⟨⟨⟨(R (R Z616 u68 68) u75 75),Z5868,(R (R Z616 u68 68) u75 75),(R (R Z616 u68 68) u75 75)⟩,⟨(R u32 Z1631 32),(R (R (R (R Z7736 u35 35) u98 98) u99 99) u118 118),(R u32 Z1631 32),(R u32 Z1631 32)⟩,(R u119 (R Z2835 u117 117) 119),Z3842⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z6446,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,(R u48 Z2039 48),Z3055,Z4355⟩,⟨⟨(R u96 Z1242 96),(R (R Z6896 u70 70) u118 118),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2311,Z3317,Z4932⟩,⟨⟨(R u96 Z1452 96),(R (R Z7448 u98 98) u118 118),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2479 112),Z3560,Z5263⟩⟩⟩,⟨⟨⟨⟨(R u1 Z199 1),Z5381,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u85 Z1512 85),(R Z7499 u82 82),(R u85 Z1512 85),(R u85 Z1512 85)⟩,(R u119 (R u113 Z2614 113) 119),Z3641⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R Z6113 u82 82),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7780 u35 35) u99 99),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2946,Z3874⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R Z6580 u35 35) u99 99),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,(R (R Z2135 u73 73) u97 97),Z3121,Z4587⟩,⟨⟨(R Z1330 u10 10),Z7069,(R Z1330 u10 10),(R Z1330 u10 10)⟩,(R u48 Z2351 48),Z3394,Z5072⟩⟩,⟨⟨⟨(R Z326 u3 3),Z5658,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u96 Z1556 96),(R (R Z7579 u35 35) u99 99),(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2675,Z3735⟩,⟨⟨Z774,Z6298,Z774,Z774⟩,Z1881,Z2991,Z4043⟩,⟨⟨(R (R Z1174 u21 21) u55 55),Z6712,(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,Z2227,Z3166,Z4701⟩,⟨⟨Z1388,(R (R (R Z7140 u35 35) u99 99) u118 118),Z1388,Z1388⟩,(R u48 Z2403 48),Z3452,Z5146⟩⟩,⟨⟨⟨(R u74 (R u66 Z505 66) 74),Z5745,(R u74 (R u66 Z505 66) 74),(R u74 (R u66 Z505 66) 74)⟩,⟨(R u96 Z1600 96),(R (R Z7692 u98 98) u118 118),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R Z2755 u50 50),Z3799⟩,⟨⟨(R (R Z907 u2 2) u50 50),(R Z6374 u82 82),(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,Z1943,Z3032,Z4235⟩,⟨⟨(R u32 Z1209 32),(R (R (R Z6850 u35 35) u68 68) u99 99),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u112 Z2273 112),(R Z3236 u55 55),Z4804⟩,⟨⟨(R u32 Z1424 32),(R (R Z7414 u35 35) u99 99),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u112 Z2437 112),Z3514,Z5224⟩⟩,⟨⟨⟨Z626,(R (R Z5974 u68 68) u82 82),Z626,Z626⟩,⟨(R u96 Z1644 96),(R Z7741 u98 98),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2840,Z3854⟩,⟨⟨Z992,(R (R Z6498 u35 35) u99 99),Z992,Z992⟩,(R u112 Z2058 112),Z3078,Z4375⟩,⟨⟨Z1254,(R (R Z6946 u70 70) u82 82),Z1254,Z1254⟩,Z2315,Z3321,Z5024⟩,⟨⟨Z1466,(R (R Z7453 u35 35) u99 99),Z1466,Z1466⟩,(R u112 Z2483 112),Z3575,Z5267⟩⟩⟩,⟨⟨⟨⟨(R u1 Z212 1),Z5414,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u32 Z1522 32),(R (R Z7523 u82 82) u98 98),(R u32 Z1522 32),(R u32 Z1522 32)⟩,Z2646,Z3668⟩,⟨⟨Z680,(R Z6130 u98 98),Z680,Z680⟩,⟨(R (R Z1736 u2 2) u50 50),(R (R Z7785 u35 35) u99 99),(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,Z2965,Z3879⟩,⟨⟨Z1113,(R (R Z6592 u35 35) u99 99),Z1113,Z1113⟩,Z2144,(R Z3131 u57 57),Z4613⟩,⟨⟨(R u74 Z1339 74),(R Z7088 u82 82),(R u74 Z1339 74),(R u74 Z1339 74)⟩,(R u48 Z2363 48),Z3424,Z5104⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5695,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1561 96),(R (R Z7597 u35 35) u99 99),(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2680,Z3760⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6316 u35 35) u99 99),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z1894,Z2996,Z4101⟩,⟨⟨(R u85 Z1185 85),(R (R (R Z6739 u35 35) u68 68) u99 99),(R u85 Z1185 85),(R u85 Z1185 85)⟩,(R (R Z2239 u75 75) u99 99),Z3181,Z4715⟩,⟨⟨Z1401,(R Z7153 u118 118),Z1401,Z1401⟩,(R u48 Z2407 48),Z3491,Z5167⟩⟩,⟨⟨⟨(R u11 Z522 11),Z5775,(R u11 Z522 11),(R u11 Z522 11)⟩,⟨(R u96 Z1604 96),(R (R Z7699 u35 35) u99 99),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u119 Z2821 119),Z3817⟩,⟨⟨(R Z958 u51 51),(R Z6410 u98 98),(R Z958 u51 51),(R Z958 u51 51)⟩,(R (R Z2002 u35 35) u55 55),Z3044,Z4299⟩,⟨⟨(R u32 Z1218 32),(R Z6860 u68 68),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u112 Z2280 112),(R u48 (R u32 Z3274 32) 48),Z4900⟩,⟨⟨(R u32 Z1431 32),(R Z7434 u98 98),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u48 Z2466 48),Z3538,Z5247⟩⟩,⟨⟨⟨Z633,(R (R Z6012 u68 68) u118 118),Z633,Z633⟩,⟨(R u96 Z1648 96),(R Z7752 u98 98),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u119 Z2873 119),Z3858⟩,⟨⟨Z999,Z6506,Z999,Z999⟩,(R u112 Z2071 112),Z3101,Z4415⟩,⟨⟨(R (R Z1280 u9 9) u57 57),(R (R (R (R Z6992 u35 35) u70 70) u98 98) u99 99),(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,Z2332,Z3325,Z5060⟩,⟨⟨Z1485,(R (R Z7458 u35 35) u99 99),Z1485,Z1485⟩,(R u49 Z2500 49),Z3613,Z5287⟩⟩⟩,⟨⟨⟨⟨Z267,Z5480,Z267,Z267⟩,⟨(R u32 Z1532 32),(R (R (R Z7533 u35 35) u82 82) u99 99),(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2660,Z3699⟩,⟨⟨(R Z721 u70 70),Z6138,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R Z1839 u35 35),(R (R (R Z7790 u35 35) u99 99) u118 118),(R Z1839 u35 35),(R Z1839 u35 35)⟩,Z2979,Z3883⟩,⟨⟨(R Z1119 u21 21),(R Z6610 u118 118),(R Z1119 u21 21),(R Z1119 u21 21)⟩,Z2165,(R Z3153 u117 117),Z4647⟩,⟨⟨Z1360,(R (R Z7098 u35 35) u99 99),Z1360,Z1360⟩,(R u112 Z2377 112),Z3433,Z5127⟩⟩,⟨⟨⟨Z378,Z5705,Z378,Z378⟩,⟨(R u32 Z1576 32),(R (R Z7602 u35 35) u99 99),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2736,Z3764⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6344,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R (R Z1919 u69 69) u97 97),Z3005,Z4191⟩,⟨⟨(R u119 (R u85 Z1189 85) 119),(R (R (R Z6784 u35 35) u68 68) u99 99),(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,(R u48 Z2247 48),Z3207,Z4742⟩,⟨⟨(R Z1409 u75 75),(R (R (R Z7402 u35 35) u82 82) u99 99),(R Z1409 u75 75),(R Z1409 u75 75)⟩,(R u112 Z2428 112),Z3498,Z5184⟩⟩,⟨⟨⟨(R u11 (R (R Z536 u3 3) u9 9) 11),Z5813,(R u11 (R (R Z536 u3 3) u9 9) 11),(R u11 (R (R Z536 u3 3) u9 9) 11)⟩,⟨(R u96 Z1608 96),(R (R Z7704 u35 35) u99 99),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u119 Z2831 119),Z3829⟩,⟨⟨Z967,Z6424,Z967,Z967⟩,(R Z2025 u99 99),Z3049,Z4333⟩,⟨⟨(R u96 Z1232 96),(R (R (R Z6892 u35 35) u70 70) u99 99),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2295,(R u112 (R u96 Z3300 96) 112),Z4912⟩,⟨⟨(R u96 Z1445 96),(R (R (R Z7444 u35 35) u98 98) u99 99),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2475 112),Z3553,Z5259⟩⟩,⟨⟨⟨(R Z643 u9 9),(R (R Z6062 u70 70) u98 98),(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1652 96),(R (R Z7770 u35 35) u99 99),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u113 Z2927 113),Z3862⟩,⟨⟨Z1024,(R Z6538 u98 98),Z1024,Z1024⟩,(R (R Z2107 u9 9) u57 57),Z3107,Z4507⟩,⟨⟨(R (R Z1304 u73 73) u81 81),(R (R (R Z7002 u35 35) u70 70) u99 99),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,Z2339,Z3333,Z5064⟩,⟨⟨Z1498,Z7478,Z1498,Z1498⟩,(R u113 Z2512 113),Z3617,Z5304⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z5360,Z159,Z159⟩,⟨(R u85 Z1509 85),(R Z7493 u82 82),(R u85 Z1509 85),(R u85 Z1509 85)⟩,(R u113 Z2603 113),Z3635⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R (R Z6084 u70 70) u118 118),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1657 96),(R (R Z7776 u35 35) u99 99),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u113 Z2936 113),Z3869⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R (R Z6573 u35 35) u99 99),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,(R (R Z2131 u73 73) u97 97),Z3115,Z4575⟩,⟨⟨Z1316,(R (R (R Z7008 u35 35) u70 70) u99 99),Z1316,Z1316⟩,Z2344,Z3375,Z5069⟩⟩,⟨⟨⟨Z309,Z5541,Z309,Z309⟩,⟨(R u96 Z1547 96),(R Z7539 u82 82),(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2672,Z3708⟩,⟨⟨(R Z771 u75 75),Z6158,(R Z771 u75 75),(R Z771 u75 75)⟩,Z1871,Z2988,Z3995⟩,⟨⟨(R (R Z1171 u21 21) u55 55),Z6670,(R (R Z1171 u21 21) u55 55),(R (R Z1171 u21 21) u55 55)⟩,Z2189,Z3163,Z4689⟩,⟨⟨(R u11 Z1377 11),(R (R Z7137 u35 35) u99 99),(R u11 Z1377 11),(R u11 Z1377 11)⟩,(R u112 Z2390 112),Z3445,Z5143⟩⟩,⟨⟨⟨(R u74 Z497 74),Z5738,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1581 32),Z7616,(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z2749,Z3773⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z6366 u35 35) u82 82) u99 99),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1930,(R (R Z3023 u51 51) u57 57),Z4229⟩,⟨⟨Z1201,(R (R (R (R Z6839 u35 35) u68 68) u98 98) u99 99),Z1201,Z1201⟩,(R u48 Z2260 48),(R Z3233 u55 55),Z4773⟩,⟨⟨(R u32 Z1414 32),(R Z7410 u82 82),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u112 Z2433 112),Z3506,Z5211⟩⟩,⟨⟨⟨Z618,Z5871,Z618,Z618⟩,⟨(R u32 Z1636 32),(R (R (R Z7738 u35 35) u98 98) u99 99),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u119 (R Z2836 u117 117) 119),Z3847⟩,⟨⟨Z989,Z6448,Z989,Z989⟩,(R u48 Z2041 48),Z3056,Z4361⟩,⟨⟨(R u96 Z1244 96),(R Z6898 u70 70),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2312,Z3318,Z4957⟩,⟨⟨(R u96 Z1456 96),(R Z7450 u98 98),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2480 112),Z3561,Z5264⟩⟩⟩,⟨⟨⟨⟨(R u1 Z201 1),Z5389,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1515,(R Z7500 u82 82),Z1515,Z1515⟩,(R u113 Z2616 113),Z3656⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R Z6114 u82 82),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7781 u35 35) u99 99),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2958,Z3875⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R (R Z6582 u35 35) u99 99) u118 118),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,Z2136,Z3125,Z4601⟩,⟨⟨(R Z1331 u10 10),(R (R Z7073 u35 35) u99 99),(R Z1331 u10 10),(R Z1331 u10 10)⟩,(R u48 Z2352 48),Z3395,Z5077⟩⟩,⟨⟨⟨Z346,Z5661,Z346,Z346⟩,⟨(R u96 Z1558 96),Z7581,(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2676,Z3756⟩,⟨⟨(R Z775 u75 75),Z6300,(R Z775 u75 75),(R Z775 u75 75)⟩,Z1885,Z2993,Z4055⟩,⟨⟨(R u85 Z1175 85),(R (R (R (R Z6722 u35 35) u68 68) u70 70) u99 99),(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R Z2236 u99 99),Z3167,Z4705⟩,⟨⟨Z1390,(R (R Z7142 u35 35) u99 99),Z1390,Z1390⟩,(R u48 Z2404 48),Z3456,Z5147⟩⟩,⟨⟨⟨(R u74 (R Z508 u73 73) 74),Z5746,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1601 96),(R Z7696 u98 98),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R Z2757 u50 50),Z3810⟩,⟨⟨(R (R Z908 u2 2) u50 50),(R (R Z6382 u82 82) u118 118),(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,(R (R (R Z1976 u70 70) u98 98) u118 118),Z3035,Z4247⟩,⟨⟨(R u32 Z1210 32),(R (R (R (R Z6851 u35 35) u68 68) u99 99) u118 118),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u112 Z2274 112),(R u119 Z3248 119),Z4808⟩,⟨⟨(R u32 Z1425 32),Z7416,(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u48 Z2457 48),Z3528,Z5230⟩⟩,⟨⟨⟨Z627,(R Z5998 u68 68),Z627,Z627⟩,⟨(R u96 Z1645 96),(R (R Z7743 u98 98) u118 118),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R Z2864 u55 55),Z3855⟩,⟨⟨Z993,(R (R Z6499 u35 35) u99 99),Z993,Z993⟩,(R u112 Z2064 112),Z3080,Z4391⟩,⟨⟨Z1255,(R (R (R (R Z6950 u35 35) u70 70) u82 82) u99 99),Z1255,Z1255⟩,Z2319,Z3322,Z5057⟩,⟨⟨Z1472,(R (R Z7454 u35 35) u99 99),Z1472,Z1472⟩,(R u112 Z2484 112),Z3577,Z5272⟩⟩⟩,⟨⟨⟨⟨Z261,Z5416,Z261,Z261⟩,⟨(R u32 Z1523 32),(R (R Z7524 u82 82) u98 98),(R u32 Z1523 32),(R u32 Z1523 32)⟩,Z2647,Z3670⟩,⟨⟨(R Z694 u10 10),(R (R Z6134 u35 35) u99 99),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R (R Z1737 u2 2) u50 50),(R (R Z7786 u35 35) u99 99),(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,(R (R Z2968 u50 50) u57 57),Z3880⟩,⟨⟨Z1114,(R (R Z6596 u35 35) u99 99),Z1114,Z1114⟩,Z2157,Z3141,Z4615⟩,⟨⟨(R u74 Z1343 74),(R Z7093 u82 82),(R u74 Z1343 74),(R u74 Z1343 74)⟩,(R u48 Z2364 48),Z3427,Z5110⟩⟩,⟨⟨⟨Z354,Z5700,Z354,Z354⟩,⟨(R u32 Z1573 32),(R (R Z7598 u35 35) u99 99),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u49 Z2686 49),Z3761⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6318,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z1896,Z2997,Z4115⟩,⟨⟨(R u85 Z1186 85),(R Z6740 u68 68),(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R (R Z2240 u75 75) u99 99),Z3182,Z4719⟩,⟨⟨Z1404,(R Z7398 u82 82),Z1404,Z1404⟩,(R u48 Z2409 48),Z3493,Z5173⟩⟩,⟨⟨⟨(R u11 Z531 11),Z5776,(R u11 Z531 11),(R u11 Z531 11)⟩,⟨(R u96 Z1605 96),(R (R (R Z7700 u35 35) u99 99) u118 118),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u119 Z2822 119),Z3823⟩,⟨⟨(R (R Z959 u3 3) u51 51),(R (R Z6416 u35 35) u99 99),(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,(R u119 Z2006 119),Z3046,Z4303⟩,⟨⟨(R u32 Z1219 32),(R (R Z6869 u68 68) u118 118),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u112 Z2281 112),(R u48 (R u32 Z3280 32) 48),Z4903⟩,⟨⟨(R u32 Z1432 32),(R (R Z7435 u35 35) u99 99),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2471 48),Z3539,Z5252⟩⟩,⟨⟨⟨Z634,(R Z6026 u68 68),Z634,Z634⟩,⟨(R u96 Z1649 96),(R Z7753 u98 98),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R Z2892 u118 118),Z3859⟩,⟨⟨Z1005,Z6528,Z1005,Z1005⟩,(R u112 Z2076 112),Z3103,Z4449⟩,⟨⟨Z1281,(R (R Z6993 u70 70) u98 98),Z1281,Z1281⟩,Z2335,Z3326,Z5061⟩,⟨⟨(R Z1487 u21 21),(R (R Z7459 u35 35) u99 99),(R Z1487 u21 21),(R Z1487 u21 21)⟩,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z3614,Z5293⟩⟩⟩,⟨⟨⟨⟨(R Z270 u2 2),Z5505,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u32 Z1533 32),(R (R (R (R Z7534 u35 35) u82 82) u99 99) u118 118),(R u32 Z1533 32),(R u32 Z1533 32)⟩,Z2664,Z3701⟩,⟨⟨Z724,Z6142,Z724,Z724⟩,⟨(R Z1843 u35 35),(R (R Z7794 u35 35) u99 99),(R Z1843 u35 35),(R Z1843 u35 35)⟩,Z2983,Z3884⟩,⟨⟨(R (R (R Z1147 u70 70) u82 82) u118 118),Z6626,(R (R (R Z1147 u70 70) u82 82) u118 118),(R (R (R Z1147 u70 70) u82 82) u118 118)⟩,(R u74 Z2166 74),(R Z3155 u117 117),Z4671⟩,⟨⟨(R u11 Z1368 11),Z7100,(R u11 Z1368 11),(R u11 Z1368 11)⟩,(R u112 Z2378 112),Z3434,Z5133⟩⟩,⟨⟨⟨Z379,Z5707,Z379,Z379⟩,⟨(R u32 Z1577 32),(R (R Z7603 u35 35) u99 99),(R u32 Z1577 32),(R u32 Z1577 32)⟩,Z2742,Z3765⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6346,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R (R (R Z1920 u69 69) u97 97) u117 117),Z3006,Z4199⟩,⟨⟨(R u119 (R u85 Z1190 85) 119),(R Z6787 u68 68),(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,(R u48 Z2249 48),(R Z3208 u118 118),Z4751⟩,⟨⟨(R Z1410 u75 75),(R Z7403 u82 82),(R Z1410 u75 75),(R Z1410 u75 75)⟩,(R u112 Z2429 112),Z3500,Z5185⟩⟩,⟨⟨⟨(R u11 (R (R Z538 u3 3) u9 9) 11),Z5816,(R u11 (R (R Z538 u3 3) u9 9) 11),(R u11 (R (R Z538 u3 3) u9 9) 11)⟩,⟨(R u32 Z1627 32),(R (R (R Z7733 u35 35) u98 98) u99 99),(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u119 Z2832 119),Z3830⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z6428,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,Z2030,Z3050,Z4335⟩,⟨⟨(R u96 Z1235 96),(R Z6893 u70 70),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2304,(R u112 (R u96 Z3306 96) 112),Z4916⟩,⟨⟨(R u96 Z1446 96),(R Z7445 u98 98),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2476 112),Z3555,Z5260⟩⟩,⟨⟨⟨(R Z644 u9 9),(R (R (R Z6066 u35 35) u70 70) u99 99),(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1653 96),(R (R (R Z7771 u35 35) u99 99) u118 118),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u113 Z2928 113),Z3863⟩,⟨⟨(R (R Z1036 u68 68) u82 82),(R Z6542 u98 98),(R (R Z1036 u68 68) u82 82),(R (R Z1036 u68 68) u82 82)⟩,(R (R Z2108 u9 9) u57 57),Z3108,Z4529⟩,⟨⟨(R (R Z1305 u73 73) u81 81),(R (R (R Z7003 u35 35) u70 70) u99 99),(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,Z2340,Z3335,Z5065⟩,⟨⟨Z1499,(R Z7480 u118 118),Z1499,Z1499⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),Z3618,Z5305⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17833 ok17833)

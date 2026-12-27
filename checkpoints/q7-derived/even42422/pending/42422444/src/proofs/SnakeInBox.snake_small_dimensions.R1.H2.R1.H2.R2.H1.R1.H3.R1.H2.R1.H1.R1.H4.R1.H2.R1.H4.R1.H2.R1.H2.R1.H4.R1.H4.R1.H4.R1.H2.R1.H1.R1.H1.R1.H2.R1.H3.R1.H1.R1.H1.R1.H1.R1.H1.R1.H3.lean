import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s17696 : Store4 := (node (node (node (node (node (node (lf 1597575) (lf 16778535034) (lf 1597575) (lf 1597575)) (node (lf 12819325083) (lf 7305712385186817523750) (lf 12819325083) (lf 12819325083)) (lf 1827025) (lf 3441021)) (node (node (lf 1252047979033116695) (lf 909824986230177800) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1459212463857270853) (lf 1126035154961088580) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 66528305913909) (lf 7895990173451506008088)) (node (node (lf 127005338443943) (lf 1107962482066489356) (lf 127005338443943) (lf 127005338443943)) (lf 16174948559) (lf 140204578889919) (lf 6641584558137745408030)) (node (node (lf 1482805) (lf 1044946171204288534) (lf 1482805) (lf 1482805)) (lf 67626072694859) (lf 3375425) (lf 9150485875051465343020))) (node (node (node (lf 112711552868493) (lf 78066802081800) (lf 112711552868493) (lf 112711552868493)) (node (lf 8389107757) (lf 1125991174495895590) (lf 8389107757) (lf 8389107757)) (lf 15638241445) (lf 7600977371862391160848)) (node (node (lf 102265185861787) (lf 1107994367903711240) (lf 102265185861787) (lf 102265185861787)) (node (lf 57729259987013) (lf 134153975529546) (lf 57729259987013) (lf 57729259987013)) (lf 2023543) (lf 9150404799263056248856)) (node (node (lf 128105521160357) (lf 1098955282677858316) (lf 128105521160357) (lf 128105521160357)) (lf 1089990970954113218) (lf 3416479) (lf 7822320294045380313118)) (node (node (lf 1499191) (lf 90170288537626) (lf 1499191) (lf 1499191)) (lf 120410684874907) (lf 3260747) (lf 9150485880549023481910))) (node (node (node (lf 113809185431687) (lf 108856348950536) (lf 113809185431687) (lf 113809185431687)) (node (lf 8523341879) (lf 9002920932959310135346) (lf 8523341879) (lf 8523341879)) (lf 136905372803273) (lf 7895918115857467949080)) (node (node (lf 17044242358287) (lf 7305550241306580729868) (lf 17044242358287) (lf 17044242358287)) (lf 113263389532354) (lf 113643749955258445950812216) (lf 7822347312344609701912)) (node (node (lf 12684992653) (lf 891790796243107854) (lf 12684992653) (lf 12684992653)) (lf 65426781003847) (lf 3195163) (lf 7896017203845363302440)) (node (node (lf 1107989974287311014) (lf 9224263834251578359834) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 8389369933) (lf 3440993) (lf 88520215609352))) (node (node (node (lf 114908697059469) (lf 11006148616) (lf 114908697059469) (lf 114908697059469)) (node (lf 1564861) (lf 13556596804) (lf 1564861) (lf 1564861)) (lf 1153054011328954544) (lf 8043537104443686584344)) (node (node (lf 1319057) (lf 9224110704167666089996) (lf 1319057) (lf 1319057)) (lf 1695823) (lf 1144052860663316666) (lf 6641584557038233780252)) (node (node (lf 11879702673) (lf 801731996492808214) (lf 11879702673) (lf 11879702673)) (lf 5973401685) (lf 3424553) (lf 7527172394363048755240)) (node (node (lf 12416622745) (lf 1098968476817063972) (lf 12416622745) (lf 12416622745)) (lf 8523604055) (lf 3178869) (lf 1157560354500165658)))) (node (node (node (node (lf 565257) (lf 738667307118723080) (lf 565257) (lf 565257)) (node (lf 138001260109979) (lf 11140628518) (lf 138001260109979) (lf 138001260109979)) (lf 1777873) (lf 3473791)) (node (node (lf 118759605141657) (lf 1098976173398310920) (lf 118759605141657) (lf 118759605141657)) (node (lf 179225630408775) (lf 115462009143366) (lf 179225630408775) (lf 179225630408775)) (lf 136905641320629) (lf 9371729699350954491928)) (node (node (lf 1035927981531660455) (lf 108861046964236) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 16174948553) (lf 1056895) (lf 7527028273677414498334)) (node (node (lf 11363716799950966136868) (lf 127550597431318) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 104576584825608357357961242) (lf 3506497) (lf 7822320302841473335342))) (node (node (node (lf 112161729937549) (lf 78069889089544) (lf 112161729937549) (lf 112161729937549)) (node (lf 12685107357) (lf 1044932977064706098) (lf 12685107357) (lf 12685107357)) (lf 15638257831) (lf 7379400274593406222360)) (node (node (lf 119859250970779) (lf 1098989367538040840) (lf 119859250970779) (lf 119859250970779)) (node (lf 128107668906183) (lf 16375513196) (lf 128107668906183) (lf 128107668906183)) (lf 69826975031351) (lf 7600896311467144855576)) (node (node (lf 12550791341) (lf 78069889155086) (lf 12550791341) (lf 12550791341)) (lf 64327135158341) (lf 3383707) (lf 9298059819944828796958)) (node (node (lf 65424633258023) (lf 91269800181786) (lf 65424633258023) (lf 65424633258023)) (lf 8191345281055680184474) (lf 3162451) (lf 7896134305132256542774))) (node (node (node (lf 113811198828687) (lf 180232) (lf 113811198828687) (lf 113811198828687)) (node (lf 12819325087) (lf 11946262578) (lf 12819325087) (lf 12819325087)) (lf 9150634525732254580904) (lf 9297870665461944008728)) (node (node (lf 52228882882575) (lf 891789696731103244) (lf 52228882882575) (lf 52228882882575)) (lf 59928551710789) (lf 9445854497302006923448) (lf 9298086838244058185752)) (node (node (lf 1360121175547961358) (lf 9530015758) (lf 1360121175547961358) (lf 1360121175547961358)) (lf 65426780905495) (lf 3326235) (lf 7379517376979811090472)) (node (node (lf 3825655833) (lf 137449289236506) (lf 3825655833) (lf 3825655833)) (lf 14832853197) (lf 3195235) (lf 111061479538696))) (node (node (node (lf 12147990681) (lf 801731996492808200) (lf 12147990681) (lf 12147990681)) (node (lf 2105535) (lf 1108000964973576260) (lf 2105535) (lf 2105535)) (lf 16443662547) (lf 9371702677753190219800)) (node (node (lf 98967590600869) (lf 9076545758776975998988) (lf 98967590600869) (lf 98967590600869)) (lf 114912858300559) (lf 68727732084845) (lf 7895963154052764991516)) (node (node (lf 16174686377) (lf 11140382742) (lf 16174686377) (lf 16174686377)) (lf 14564384981) (lf 3440941) (lf 8043681228427855724584)) (node (node (lf 1531963) (lf 8560181053094384680996) (lf 1531963) (lf 1531963)) (lf 17114587355) (lf 3375481) (lf 909817295487451172)))) (node (node (node (node (lf 11208351879) (lf 891789696731021320) (lf 11208351879) (lf 11208351879)) (node (lf 4094124085) (lf 891803992932794406) (lf 4094124085) (lf 4094124085)) (lf 1892581) (lf 878300893584719896)) (node (node (lf 50031738740763) (lf 557064) (lf 50031738740763) (lf 50031738740763)) (node (lf 113812943986823) (lf 13288439878) (lf 113812943986823) (lf 113812943986823)) (lf 136905641074869) (lf 7896017195049270280216)) (node (node (lf 1384489) (lf 909804097791148044) (lf 1384489) (lf 1384489)) (lf 185823237144659) (lf 2105599) (lf 8043537107742221467678)) (node (node (lf 12148170917) (lf 884758) (lf 12148170917) (lf 12148170917)) (lf 138003542139083) (lf 3211591) (lf 7379517383576880857140))) (node (node (node (lf 43432789811215) (lf 9529573384) (lf 43432789811215) (lf 43432789811215)) (node (lf 16980091061) (lf 1125997771565334578) (lf 16980091061) (lf 16980091061)) (lf 1108013067185733798) (lf 6420178589958019465240)) (node (node (lf 10478164998020239958028) (lf 1099005860212703240) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1044953874766045382) (lf 137455463252086) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 9372063017957968363702) (lf 7822320290746845429784)) (node (node (lf 1523886) (lf 738668408778031118) (lf 1523886) (lf 1523886)) (lf 14564368595) (lf 3211543) (lf 6715398561528040243240)) (node (node (lf 101717107957927) (lf 97866870046746) (lf 101717107957927) (lf 101717107957927)) (lf 9224371956382669815962) (lf 3293523) (lf 7896107285733515526202))) (node (node (node (lf 927837191354318991) (lf 84666958954504) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 17114325175) (lf 9076897060438632464434) (lf 17114325175) (lf 17114325175)) (lf 7315742795) (lf 6641584554839210524696)) (node (node (lf 999903581619609754) (lf 6567734521552385032204) (lf 999903581619609754) (lf 999903581619609754)) (lf 100344827939109294114897932) (lf 69827377979451) (lf 9150548914451132366872)) (node (node (lf 11745419407) (lf 9224263827654508593166) (lf 11745419407) (lf 11745419407)) (lf 122609976631495) (lf 3473693) (lf 8043600163634562908200)) (node (node (lf 8120639541) (lf 91270471270436) (lf 8120639541) (lf 8120639541)) (lf 16980353237) (lf 3342691) (lf 137449758998536))) (node (node (node (lf 14228357272) (lf 1044926379994693640) (lf 14228357272) (lf 14228357272)) (node (lf 2105529) (lf 1126027458379579460) (lf 2105529) (lf 2105529)) (lf 16577880243) (lf 7895981166252251250712)) (node (node (lf 1368103) (lf 8560090967907697573900) (lf 1368103) (lf 1368103)) (lf 8191291231262545068174) (lf 139105067245757) (lf 7379517370382741323804)) (node (node (lf 168228903354419) (lf 111055641018390) (lf 168228903354419) (lf 168228903354419)) (lf 14564368585) (lf 3195187) (lf 9150512894450206359592)) (node (node (lf 94905178124558541550665754) (lf 9076689887159191650340) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 14967038111) (lf 3187075) (lf 1125990075454144548)))) (node (node (node (node (lf 1677860873) (lf 9395339272) (lf 1677860873) (lf 1677860873)) (node (lf 4094074925) (lf 8560235097389424853030) (lf 4094074925) (lf 4094074925)) (lf 1892547) (lf 963877532842246168)) (node (node (lf 102815008792731) (lf 909835981346619400) (lf 102815008792731) (lf 102815008792731)) (node (lf 8486430125394151096454) (lf 9076897071433748742214) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 9298276040563618382004) (lf 7600878297068635340824)) (node (node (lf 101716168335525) (lf 115458116829196) (lf 101716168335525) (lf 101716168335525)) (lf 8929206034056162730178) (lf 3219847) (lf 7379508364282998194206)) (node (node (lf 134702591025317) (lf 16778215446) (lf 134702591025317) (lf 134702591025317)) (lf 138003676356811) (lf 3342663) (lf 7379535399074901999670))) (node (node (node (lf 1216014782356914191) (lf 84664140349448) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 1564735) (lf 9224263847445717893170) (lf 1564735) (lf 1564735)) (lf 1621361843598065704) (lf 7379409281792660979736)) (node (node (lf 12684861581) (lf 16778215432) (lf 12684861581) (lf 12684861581)) (lf 1486246156383649867) (lf 9372058511608756486326) (lf 9150485864056349065240)) (node (node (lf 11879686309) (lf 91268994875406) (lf 11879686309) (lf 11879686309)) (lf 1098999269854716114) (lf 3326231) (lf 6715425583125804515368)) (node (node (lf 135802505322663) (lf 1107970178647883802) (lf 135802505322663) (lf 135802505322663)) (lf 6241869853) (lf 3359067) (lf 9150539933640156676168))) (node (node (node (lf 26939175854089) (lf 891802890870751240) (lf 26939175854089) (lf 26939175854089)) (node (lf 9371806279240076607646) (lf 13288128580) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 68726792233005) (lf 7527028270378879615000)) (node (node (lf 270353) (lf 6567779557548658819084) (lf 270353) (lf 270353)) (lf 114362968260748) (lf 13946297033705294348346) (lf 6198817663272125448220)) (node (node (lf 3288719401) (lf 135249460641806) (lf 3288719401) (lf 3288719401)) (lf 1108004270019068102) (lf 3260711) (lf 7600896320263237877800)) (node (node (lf 12416639145) (lf 891802890871013412) (lf 12416639145) (lf 12416639145)) (lf 16980353181) (lf 3285391) (lf 141296639967244))) (node (node (node (lf 47832447049751) (lf 1107976775717404680) (lf 47832447049751) (lf 47832447049751)) (node (lf 1728707) (lf 137447141638212) (lf 1728707) (lf 1728707)) (lf 9224480056519836713138) (lf 7379481339386699038744)) (node (node (lf 161631833489447) (lf 1044912086343778316) (lf 161631833489447) (lf 161631833489447)) (lf 999912930287337614) (lf 2089087) (lf 9150485866255372320796)) (node (node (lf 102266796671155) (lf 134148203773974) (lf 102266796671155) (lf 102266796671155)) (lf 14564270233) (lf 3391797) (lf 9372062974519473537064)) (node (node (lf 16845873339) (lf 1125990074984267812) (lf 16845873339) (lf 16845873339)) (lf 1056861) (lf 3309947) (lf 1318980))))) (node (node (node (node (node (lf 1589382) (lf 639588113840177160) (lf 1589382) (lf 1589382)) (node (lf 16845889723) (lf 891803990382641190) (lf 16845889723) (lf 16845889723)) (lf 2105567) (lf 3473789)) (node (node (lf 1253401) (lf 1044932977064558600) (lf 1253401) (lf 1253401)) (node (lf 1630279) (lf 7748542346939895201862) (lf 1630279) (lf 1630279)) (lf 68727329169461) (lf 8043564126041450856472)) (node (node (lf 100616656707719) (lf 1125976880844406796) (lf 100616656707719) (lf 100616656707719)) (lf 14027448465) (lf 1153061709118423230) (lf 6715371534432717832222)) (node (node (lf 64325255864371) (lf 13556596758) (lf 64325255864371) (lf 64325255864371)) (lf 50033349713947) (lf 3408193) (lf 7379508373079091216430))) (node (node (node (lf 112711552966797) (lf 738668406630367240) (lf 112711552966797) (lf 112711552966797)) (node (lf 8389107741) (lf 134151559610406) (lf 8389107741) (lf 8389107741)) (lf 16443547813) (lf 5829873772398985314328)) (node (node (lf 119857371906203) (lf 1126008766681628680) (lf 119857371906203) (lf 119857371906203)) (node (lf 40136939708425) (lf 135253487173706) (lf 40136939708425) (lf 40136939708425)) (lf 69827109511255) (lf 9297978751853001097240)) (node (node (lf 828759099802173604) (lf 135249326424076) (lf 828759099802173604) (lf 828759099802173604)) (lf 1744981) (lf 3449251) (lf 7896107270340352737310)) (node (node (lf 31339772796951) (lf 747682205102555162) (lf 31339772796951) (lf 31339772796951)) (lf 138003407855771) (lf 3375437) (lf 9371846809433940754486))) (node (node (node (lf 96217938911367) (lf 111055640641544) (lf 96217938911367) (lf 96217938911367)) (node (lf 8523341871) (lf 9076707909254282559538) (lf 8523341871) (lf 8523341871)) (lf 132506789159081) (lf 8043492068447412797464)) (node (node (lf 34636696870935) (lf 693631310174011404) (lf 34636696870935) (lf 34636696870935)) (lf 119860459299010) (lf 136905775554793) (lf 7896134288639582126104)) (node (node (lf 103915460010125) (lf 945833992576860174) (lf 103915460010125) (lf 103915460010125)) (lf 47834326425623) (lf 3244315) (lf 8043591156435308150824)) (node (node (lf 1107989974220161190) (lf 111061009776666) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 6241755165) (lf 3490145) (lf 90170758299656))) (node (node (node (lf 792721505079378060) (lf 1098968476816801800) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 1564857) (lf 1098989367538040900) (lf 1564857) (lf 1564857)) (lf 1153054011328954544) (lf 8855193843688383250456)) (node (node (lf 1351717) (lf 747674508521160716) (lf 1351717) (lf 1351717)) (lf 44535523106831) (lf 1135045111048782010) (lf 6715371533333206204444)) (node (node (lf 16174686383) (lf 91264028819478) (lf 16174686383) (lf 16174686383)) (lf 8120901719) (lf 3506473) (lf 7600959370658021179432)) (node (node (lf 12416524441) (lf 1107975676206022692) (lf 12416524441) (lf 12416524441)) (lf 8523604047) (lf 3211639) (lf 90170758561828)))) (node (node (node (node (lf 303117) (lf 747674506507681800) (lf 303117) (lf 303117)) (node (lf 16845856923) (lf 1107976775717650470) (lf 16845856923) (lf 16845856923)) (lf 2105561) (lf 878288798956634136)) (node (node (lf 1269787) (lf 1107983372787269640) (lf 1269787) (lf 1269787)) (node (lf 179226167279687) (lf 9224317901636362715206) (lf 179226167279687) (lf 179226167279687)) (lf 139104664576213) (lf 6715425574329711493144)) (node (node (lf 1035923583082487942) (lf 9002902897670079692812) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 14027399313) (lf 1056893) (lf 7600815249972386922526)) (node (node (lf 101716973740197) (lf 1099005860212703254) (lf 101716973740197) (lf 101716973740197)) (lf 121510733439179) (lf 3178821) (lf 7896107279136445759534))) (node (node (node (lf 112161730035853) (lf 891790796242665480) (lf 112161730035853) (lf 112161730035853)) (node (lf 16980091067) (lf 97863783186482) (lf 16980091067) (lf 16980091067)) (lf 16577781959) (lf 7600761203478323494936)) (node (node (lf 1286173) (lf 1107996566926999560) (lf 1286173) (lf 1286173)) (node (lf 118761216090310) (lf 16509747308) (lf 118761216090310) (lf 118761216090310)) (lf 1684412239320891446) (lf 7896044216647034552344)) (node (node (lf 12483674284) (lf 9529638926) (lf 12483674284) (lf 12483674284)) (lf 12544200349672429731908) (lf 3244303) (lf 7379472340983537303592)) (node (node (lf 65424633258007) (lf 801725400631099418) (lf 65424633258007) (lf 65424633258007)) (lf 9224371956933029675162) (lf 3195219) (lf 7896161326730020814902))) (node (node (node (lf 783713206245908614) (lf 134148203397128) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 17114325179) (lf 134152364916786) (lf 17114325179) (lf 17114325179)) (lf 9150666052579047833768) (lf 9371657641756916432920)) (node (node (lf 122608365592731) (lf 1044912086343401484) (lf 122608365592731) (lf 122608365592731)) (lf 42336231399437) (lf 9445854496202495295672) (lf 9371873814539030609944)) (node (node (lf 11879702695) (lf 1107963581578117134) (lf 11879702695) (lf 11879702695)) (lf 119311441748167) (lf 3375389) (lf 7600878305864728363048)) (node (node (lf 8120639543) (lf 747687702660694052) (lf 8120639543) (lf 8120639543)) (lf 16980353243) (lf 3228003) (lf 1318920))) (node (node (node (lf 14295474329) (lf 91264028819464) (lf 14295474329) (lf 14295474329)) (node (lf 1548473) (lf 127550597431364) (lf 1548473) (lf 1548473)) (lf 16443662515) (lf 6420241640352802766872)) (node (node (lf 125355869667493) (lf 9224119711366920847372) (lf 125355869667493) (lf 125355869667493)) (lf 122609439695047) (lf 68727329366109) (lf 9150341751067296202780)) (node (node (lf 1466419) (lf 97861098684438) (lf 1466419) (lf 1466419)) (lf 14564384969) (lf 3457325) (lf 9150485872852442087464)) (node (node (lf 33539064487963) (lf 891802893421166628) (lf 33539064487963) (lf 33539064487963)) (lf 14967070879) (lf 3408249) (lf 1157536165915082788)))) (node (node (node (node (lf 13355835527) (lf 909804095508938760) (lf 13355835527) (lf 13355835527)) (node (lf 4094124077) (lf 108862791794726) (lf 4094124077) (lf 4094124077)) (lf 1990885) (lf 878301993096364056)) (node (node (lf 1270046982769180699) (lf 134148203773960) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 118210990497927) (lf 134153707094086) (lf 118210990497927) (lf 118210990497927)) (lf 139104664461525) (lf 6863008534118911098904)) (node (node (lf 57727112241161) (lf 111060070252556) (lf 57727112241161) (lf 57727112241161)) (lf 185823505580115) (lf 2105597) (lf 9150341752166807830558)) (node (node (lf 134702322573477) (lf 135247849947158) (lf 134702322573477) (lf 134702322573477)) (lf 121510733373595) (lf 3227975) (lf 7822320306140008218676))) (node (node (node (lf 43433863553039) (lf 1098956382188716040) (lf 43433863553039) (lf 43433863553039)) (node (lf 12684992669) (lf 7453376416366379712562) (lf 12684992669) (lf 12684992669)) (lf 1908841) (lf 6641539518842936737816)) (node (node (lf 10537361549) (lf 1126027458379579400) (lf 10537361549) (lf 10537361549)) (lf 127557846040777) (lf 9372063017957968232630) (lf 7896107267041817853976)) (node (node (lf 1417261) (lf 7453223274187839537166) (lf 1417261) (lf 1417261)) (lf 14832804051) (lf 3227927) (lf 7379481348182792060968)) (node (node (lf 135802102669491) (lf 9224173762259030786074) (lf 135802102669491) (lf 135802102669491)) (lf 1810525) (lf 3342675) (lf 8043681238323460374586))) (node (node (node (lf 927837191354310790) (lf 747687700647411720) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12819226783) (lf 909835981346619460) (lf 12819226783) (lf 12819226783)) (lf 8255266891) (lf 6715371531134182948888)) (node (node (lf 999903581619609742) (lf 693631312992616460) (lf 999903581619609742) (lf 999903581619609742)) (lf 114912724082829) (lf 68727731871803) (lf 9371909843336049639448)) (node (node (lf 12819226767) (lf 111060204470286) (lf 12819226767) (lf 12819226767)) (lf 135804116164807) (lf 3490077) (lf 9150404808059149271080)) (node (node (lf 8120639529) (lf 9076545771971115532324) (lf 8120639529) (lf 8120639529)) (lf 14832803997) (lf 3178857) (lf 738678858970333196))) (node (node (node (lf 116560313417880) (lf 91266713174024) (lf 116560313417880) (lf 116560313417880)) (node (lf 9445588753034933305504) (lf 884804) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 16846315731) (lf 6641611576436974796824)) (node (node (lf 1324087980348211239) (lf 97865930522636) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 936862535504150670) (lf 9445872513900345000124) (lf 7896026204447548293148)) (node (node (lf 168229171789875) (lf 127550328700950) (lf 168229171789875) (lf 168229171789875)) (lf 16711885013) (lf 3277107) (lf 7896161319033439420456)) (node (node (lf 12685107379) (lf 111061680865316) (lf 12685107379) (lf 12685107379)) (lf 17114587343) (lf 3219847) (lf 1157562554194542628)))) (node (node (node (node (lf 2751602697) (lf 1098955282677071880) (lf 2751602697) (lf 2751602697)) (node (lf 4094074909) (lf 115459861659686) (lf 4094074909) (lf 4094074909)) (lf 1990851) (lf 878294296917508126)) (node (node (lf 120407194837147) (lf 108858899480584) (lf 120407194837147) (lf 120407194837147)) (node (lf 8486466154191170060422) (lf 115462277578826) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 9150688575524852891828) (lf 7822239225953552613400)) (node (node (lf 128104447402149) (lf 9224317869750525509644) (lf 128104447402149) (lf 128104447402149)) (lf 981902380739748034) (lf 3252619) (lf 7379535385880762466334)) (node (node (lf 12685058213) (lf 1108019656671526934) (lf 12685058213) (lf 12685058213)) (lf 122610245001371) (lf 3162443) (lf 7822320307239519846454))) (node (node (node (lf 1216014783430770703) (lf 91262015422472) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 4228341815) (lf 7748542335944778924082) (lf 4228341815) (lf 4228341815)) (lf 136904835915945) (lf 7526983234382605828120)) (node (node (lf 14832345229) (lf 1126034055449444360) (lf 14832345229) (lf 14832345229)) (lf 1486246157188956235) (lf 2039929) (lf 9298059816646293913624)) (node (node (lf 11879686285) (lf 801718803561332750) (lf 11879686285) (lf 11879686285)) (lf 1761367) (lf 3408153) (lf 7379508369780556333096)) (node (node (lf 855785096552530086) (lf 7453376403172240179226) (lf 855785096552530086) (lf 855785096552530086)) (lf 6241820749) (lf 3318163) (lf 9150548940839411433544))) (node (node (node (lf 44531361898505) (lf 909817289648668680) (lf 44531361898505) (lf 44531361898505)) (node (lf 499769) (lf 1098987168514752580) (lf 499769) (lf 499769)) (lf 13429788191944845393964) (lf 7600815246673852039192)) (node (node (lf 1319071) (lf 738667309266403340) (lf 1319071) (lf 1319071)) (lf 990906280989769868) (lf 140204578660539) (lf 7379409283991684235292)) (node (node (lf 3288719377) (lf 137448483930126) (lf 3288719377) (lf 3288719377)) (lf 1108007568621101254) (lf 3309863) (lf 7822257249148155150376)) (node (node (lf 12416639129) (lf 945846087204765732) (lf 12416639129) (lf 12416639129)) (lf 1826911) (lf 3375473) (lf 1107974028415385612))) (node (node (node (lf 1252030385236410391) (lf 1125991174495322120) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 5167980613) (lf 16375513156) (lf 5167980613) (lf 5167980613)) (lf 2007157) (lf 7527055291976643887128)) (node (node (lf 161631833538599) (lf 76973062258700) (lf 161631833538599) (lf 161631833538599)) (lf 7583965201) (lf 115457138711704186634616894) (lf 9371846795140289593372)) (node (node (lf 133053122248883) (lf 135247849619478) (lf 133053122248883) (lf 133053122248883)) (lf 16711884953) (lf 3424565) (lf 7379535393577343860780)) (node (node (lf 12819325107) (lf 137449960325156) (lf 12819325107) (lf 12819325107)) (lf 106390194915959185433296928) (lf 3342715) (lf 2105412))))) (node (node (node (node (node (lf 106505) (lf 76967290437640) (lf 106505) (lf 106505)) (node (lf 12550824091) (lf 945847186716393510) (lf 12550824091) (lf 12550824091)) (lf 1810649) (lf 3359103)) (node (node (lf 10330573028833030774792) (lf 97863783038984) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 47834058006599) (lf 111063962566726) (lf 47834058006599) (lf 47834058006599)) (lf 1675405039931916340) (lf 9150368770466037219352)) (node (node (lf 127004935774343) (lf 7453376395475658784780) (lf 127004935774343) (lf 127004935774343)) (lf 14027432137) (lf 1153061708849987774) (lf 6862945487022662680606)) (node (node (lf 64324987412517) (lf 1107996566926999574) (lf 64324987412517) (lf 64324987412517)) (lf 67626072694811) (lf 3440961) (lf 7527172397661583638574))) (node (node (node (lf 94568470151309) (lf 747675606019325960) (lf 94568470151309) (lf 94568470151309)) (node (lf 12685107381) (lf 137450094542886) (lf 12685107381) (lf 12685107381)) (lf 16577798375) (lf 6198808653873847435288)) (node (node (lf 981886983952629915) (lf 1044946171204288520) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 57729259986953) (lf 137452510462026) (lf 57729259986953) (lf 57729259986953)) (lf 69827109511223) (lf 9371765728147973521432)) (node (node (lf 1044936280432255142) (lf 137448349712396) (lf 1044936280432255142) (lf 1044936280432255142)) (lf 48933972369477) (lf 3482023) (lf 8043681222930297585694)) (node (node (lf 34638307680279) (lf 7305658335394219212826) (lf 34638307680279) (lf 34638307680279)) (lf 138003407790235) (lf 3457357) (lf 7896125297933001785398))) (node (node (node (lf 113810124955783) (lf 127550328324104) (lf 113810124955783) (lf 113810124955783)) (node (lf 12819325111) (lf 9224281861844227407922) (lf 12819325111) (lf 12819325111)) (lf 136904835670185) (lf 8855148807692109463576)) (node (node (lf 52228882915351) (lf 801717702841516044) (lf 52228882915351) (lf 52228882915351)) (lf 119860593516738) (lf 136905775456473) (lf 8043708241229526974488)) (node (node (lf 846773498580074636) (lf 1044913185855406094) (lf 846773498580074636) (lf 846773498580074636)) (lf 65426781003799) (lf 3277083) (lf 9150395800859894513704)) (node (node (lf 1515577) (lf 10335649818) (lf 1515577) (lf 1515577)) (lf 8389369885) (lf 3514795) (lf 91270269943816))) (node (node (node (lf 936845490254913678) (lf 1107975676205760520) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 1564849) (lf 1107996566926999620) (lf 1564849) (lf 1564849)) (lf 16577896691) (lf 9150341748868272947224)) (node (node (lf 99517413531813) (lf 7305658327697637818380) (lf 99517413531813) (lf 99517413531813)) (lf 43435743043599) (lf 1144052310303523002) (lf 7379454319987958022172)) (node (node (lf 11879686313) (lf 891803990382395414) (lf 11879686313) (lf 11879686313)) (lf 8120901717) (lf 3375405) (lf 7822320299542938452008)) (node (node (lf 16711622825) (lf 1125990074983940132) (lf 16711622825) (lf 16711622825)) (lf 14967070935) (lf 3252619) (lf 90168611078180)))) (node (node (node (node (lf 565261) (lf 801717702841434120) (lf 565261) (lf 565261)) (node (lf 9224227824150620029082) (lf 1125991174495567910) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 9445732885817342951584) (lf 878294296514854936)) (node (node (lf 32437673631771) (lf 1125997771565187080) (lf 32437673631771) (lf 32437673631771)) (node (lf 179226167328839) (lf 127556637229126) (lf 179226167328839) (lf 179226167328839)) (lf 139104933028053) (lf 7379508360984463310872)) (node (node (lf 1035927981128999046) (lf 9076689873965052117004) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 1728595) (lf 1056889) (lf 7822176178857304195102)) (node (node (lf 12416622771) (lf 1108013059601661974) (lf 12416622771) (lf 12416622771)) (lf 138003542139091) (lf 3293509) (lf 8043681231726390607918))) (node (node (node (lf 1171471) (lf 909805195020582920) (lf 1171471) (lf 1171471)) (node (lf 12685058221) (lf 11945934898) (lf 12685058221) (lf 12685058221)) (lf 16577781927) (lf 6198817661073102192664)) (node (node (lf 10478020867438799962124) (lf 14093533192) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 127557309112518) (lf 16778215532) (lf 127557309112518) (lf 127557309112518)) (lf 1684415537855774774) (lf 7527172385566955733016)) (node (node (lf 1425580) (lf 1107963581577740302) (lf 1425580) (lf 1425580)) (lf 12544308438262509879364) (lf 3293455) (lf 7600833269868454576168)) (node (node (lf 65425170161687) (lf 7305712378589747757082) (lf 65425170161687) (lf 65425170161687)) (lf 9224371956933029609626) (lf 3227987) (lf 8043744286519220420662))) (node (node (node (lf 927828394321764486) (lf 135247849242632) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12819292335) (lf 135251876560946) (lf 12819292335) (lf 12819292335)) (lf 9150666052578913616040) (lf 6346436649659320827928)) (node (node (lf 855771900802187406) (lf 76973061881868) (lf 855771900802187406) (lf 855771900802187406)) (lf 59928551710733) (lf 2056315) (lf 7896161310237346398232)) (node (node (lf 11879702671) (lf 891790798793261070) (lf 11879702671) (lf 11879702671)) (lf 135804250415315) (lf 3391773) (lf 7822239234749645635624)) (node (node (lf 3825639465) (lf 7453232293481722200100) (lf 3825639465) (lf 3825639465)) (lf 14832853149) (lf 3260771) (lf 2105352))) (node (node (node (lf 14295670941) (lf 891803990382395400) (lf 14295670941) (lf 14295670941)) (node (lf 1548465) (lf 1099005860212703300) (lf 1548465) (lf 1548465)) (lf 16846348531) (lf 7379472332187444281368)) (node (node (lf 125356406538405) (lf 801717704049704972) (lf 125356406538405) (lf 125356406538405)) (lf 113813078204559) (lf 114852675792889672658288700) (lf 9297915703657241051164)) (node (node (lf 32439284441139) (lf 909824986230177814) (lf 32439284441139) (lf 32439284441139)) (lf 16711885015) (lf 3506477) (lf 9298059825442386935848)) (node (node (lf 34638576115739) (lf 108862657576996) (lf 34638576115739) (lf 34638576115739)) (lf 14967038159) (lf 3449251) (lf 11007172644)))) (node (node (node (node (lf 13356032135) (lf 945832893064773640) (lf 13356032135) (lf 13356032135)) (node (lf 4094124061) (lf 9002902911963730853926) (lf 4094124061) (lf 4094124061)) (lf 1876163) (lf 900827138058944536)) (node (node (lf 1270064574955225115) (lf 135247849619464) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 118211393151111) (lf 135253218738246) (lf 118211393151111) (lf 118211393151111)) (lf 9298276040563618513108) (lf 7379517368183718068248)) (node (node (lf 89464347826477860678565896) (lf 9076707888363561631756) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 185823505596499) (lf 2105593) (lf 7379472335485979164702)) (node (node (lf 16443154611) (lf 137447141638166) (lf 16443154611) (lf 16443154611)) (lf 122610245066955) (lf 3260743) (lf 7896107282434980642868))) (node (node (node (lf 43433863667727) (lf 1107963581577674760) (lf 43433863667727) (lf 43433863667727)) (node (lf 16980091053) (lf 108863597101106) (lf 16980091053) (lf 16980091053)) (lf 66527500509225) (lf 6715326495137909162008)) (node (node (lf 12684861595) (lf 884744) (lf 12684861595) (lf 12684861595)) (lf 1663051) (lf 9150697582724241866934) (lf 8043681219631762702360)) (node (node (lf 11068316686594672459788) (lf 90169483231246) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 16443416787) (lf 3277079) (lf 7600842277067709333544)) (node (node (lf 135802102669479) (lf 891797393312874522) (lf 135802102669479) (lf 135802102669479)) (lf 6241869909) (lf 3391829) (lf 9150485882748046737466))) (node (node (node (lf 1187857) (lf 801730896981164040) (lf 1187857) (lf 1187857)) (node (lf 17114325167) (lf 945864778902454340) (lf 17114325167) (lf 17114325167)) (lf 68727060930605) (lf 6862945483724127797272)) (node (node (lf 270367) (lf 7305604284502109274124) (lf 270367) (lf 270367)) (lf 121509793849485) (lf 69827243499579) (lf 9298140881439586730008)) (node (node (lf 105015105872015) (lf 9530343438) (lf 105015105872015) (lf 105015105872015)) (lf 999917878962176198) (lf 3211559) (lf 9371765736944066543656)) (node (node (lf 8120639513) (lf 801730898189238308) (lf 8120639513) (lf 8120639513)) (lf 16980353229) (lf 3342697) (lf 1157515273583230988))) (node (node (node (lf 14228553880) (lf 11140382728) (lf 14228553880) (lf 14228553880)) (node (lf 1630403) (lf 134148204101700) (lf 1630403) (lf 1630403)) (lf 16846315699) (lf 6715398552731947221016)) (node (node (lf 1324087980348211239) (lf 9002812825677532119052) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 999913480378728590) (lf 1153060609606779068) (lf 7379535384781250838556)) (node (node (lf 168229171806259) (lf 7248314390) (lf 168229171806259) (lf 168229171806259)) (lf 14564368537) (lf 3309875) (lf 8043744278822639026216)) (node (node (lf 103916399648923) (lf 115459727441956) (lf 103916399648923) (lf 103916399648923)) (lf 14966972575) (lf 3244411) (lf 1107976778603741222)))) (node (node (node (node (lf 4899086345) (lf 1107962482066030600) (lf 4899086345) (lf 4899086345)) (node (lf 8389107765) (lf 9224416963235979001894) (lf 8389107765) (lf 8389107765)) (lf 133056343867586) (lf 900827138461597726)) (node (node (lf 120409073885339) (lf 13288128520) (lf 120409073885339) (lf 120409073885339)) (node (lf 8486466157489704943750) (lf 127556905664586) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 9298262528114529304756) (lf 7896026202248525037592)) (node (node (lf 128105521160359) (lf 1044912086612508684) (lf 128105521160359) (lf 128105521160359)) (lf 1089988771796639938) (lf 3285391) (lf 7527172388865490616350)) (node (node (lf 16443154597) (lf 1126035154961088534) (lf 16443154597) (lf 16443154597)) (lf 138003676356763) (lf 3195211) (lf 7896107283534492270646))) (node (node (node (lf 87420906365063) (lf 97859890495496) (lf 87420906365063) (lf 87420906365063)) (node (lf 8523341883) (lf 8560199075189475590194) (lf 8523341883) (lf 8523341883)) (lf 128108608430249) (lf 7600770210677578252312)) (node (node (lf 8117414157133615939724) (lf 1126035154961088520) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1486246157188972619) (lf 66528440393833) (lf 9371846792941266337816)) (node (node (lf 12684992677) (lf 97866064740366) (lf 12684992677) (lf 12684992677)) (lf 48934106587159) (lf 3424537) (lf 7600869298665473605672)) (node (node (lf 1107989974287311026) (lf 7748524308352129875994) (lf 1107989974287311026) (lf 1107989974287311026)) (lf 8389369941) (lf 3375457) (lf 9372062992111659581512))) (node (node (node (lf 82209907429036952849055752) (lf 1044925280483049480) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1056829) (lf 1126008766681628740) (lf 1056829) (lf 1056829)) (lf 13577380161131920359472) (lf 7822176175558769311768)) (node (node (lf 1319069) (lf 7453223273088327909388) (lf 1319069) (lf 1319069)) (lf 120960038027404) (lf 1144052860663513306) (lf 6346436651858344083484)) (node (node (lf 11879702701) (lf 10334978070) (lf 11879702701) (lf 11879702701)) (lf 1108007568553951430) (lf 3326247) (lf 7896044225443127574568)) (node (node (lf 16711622839) (lf 90167201792036) (lf 16711622839) (lf 16711622839)) (lf 6376087639) (lf 3457393) (lf 1157560353560641548))) (node (node (node (lf 1252047977422454807) (lf 97861098684424) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 5704851525) (lf 16509747268) (lf 5704851525) (lf 5704851525)) (lf 68727597867093) (lf 7600842268271616311320)) (node (node (lf 100617059377319) (lf 9395798028) (lf 100617059377319) (lf 100617059377319)) (lf 14027448525) (lf 14093889002893577273406) (lf 6346436652957855711262)) (node (node (lf 133053390684339) (lf 13288128534) (lf 133053390684339) (lf 133053390684339)) (lf 1794139) (lf 3359035) (lf 7822320301741961707564)) (node (node (lf 105015911276699) (lf 9224480012531250675748) (lf 105015911276699) (lf 105015911276699)) (lf 1827037) (lf 3375485) (lf 1098987171535028294))))) (node (node (node (node (node (lf 303113) (lf 693631310173929480) (lf 303113) (lf 303113)) (node (lf 16845856947) (lf 91266713419814) (lf 16845856947) (lf 16845856947)) (lf 1810641) (lf 3383707)) (node (node (lf 14564139161) (lf 11945787400) (lf 14564139161) (lf 14564139161)) (node (lf 1468220762757857351) (lf 9224281872839343685702) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 1675407238955171892) (lf 9297942723055982067736)) (node (node (lf 100617059360903) (lf 7748524300655548481548) (lf 100617059360903) (lf 100617059360903)) (lf 14027432081) (lf 2105473) (lf 7379454321087469649950)) (node (node (lf 11363464596172608782372) (lf 14093533206) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 67626072629275) (lf 3473729) (lf 7600959373956556062766))) (node (node (node (lf 112160656195725) (lf 801718802353078280) (lf 112160656195725) (lf 112160656195725)) (node (lf 12685107373) (lf 891810587452407858) (lf 12685107373) (lf 12685107373)) (lf 15638257863) (lf 6420169582758764707864)) (node (node (lf 119859250954395) (lf 13556596744) (lf 119859250954395) (lf 119859250954395)) (node (lf 128107132035271) (lf 14093746258) (lf 128107132035271) (lf 128107132035271)) (lf 66528440148023) (lf 7379535382582227583000)) (node (node (lf 1044936280432255140) (lf 9224479999337111142412) (lf 1044936280432255140) (lf 1044936280432255140)) (lf 51132995625029) (lf 3514795) (lf 9150485867354883948574)) (node (node (lf 30239992635415) (lf 8560036932408750424090) (lf 30239992635415) (lf 30239992635415)) (lf 9224371956933029675210) (lf 3490125) (lf 9298077847537477845046))) (node (node (node (lf 113811198697607) (lf 7247937544) (lf 113811198697607) (lf 113811198697607)) (node (lf 12819325103) (lf 9224317890641246437426) (lf 12819325103) (lf 12819325103)) (lf 9150666052579048063176) (lf 9150296712871999160344)) (node (node (lf 34636696838159) (lf 76970377527308) (lf 34636696838159) (lf 34636696838159)) (lf 1679437) (lf 136905775325369) (lf 9150512885654113337368)) (node (node (lf 1433647) (lf 78072573886478) (lf 1433647) (lf 1433647)) (lf 65427317907479) (lf 3293467) (lf 9371756729744811786280)) (node (node (lf 3825655861) (lf 135250265948186) (lf 3825655861) (lf 3825655861)) (lf 14832853205) (lf 3162467) (lf 108862456250376))) (node (node (node (lf 936845490254913676) (lf 1125990074983677960) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 1564833) (lf 14093533252) (lf 1564833) (lf 1564833)) (lf 16846332147) (lf 9297915701458217795608)) (node (node (lf 125906229502117) (lf 7748380185467472363532) (lf 125906229502117) (lf 125906229502117)) (lf 114912858300615) (lf 2072701) (lf 7600815248872875294748)) (node (node (lf 11879686289) (lf 1044926379994693654) (lf 11879686289) (lf 11879686289)) (lf 8120901657) (lf 3391789) (lf 7896107275837910876200)) (node (node (lf 16711622809) (lf 7453376408669798318116) (lf 16711622809) (lf 16711622809)) (lf 14967070927) (lf 3277175) (lf 141298250580004)))) (node (node (node (node (lf 565285) (lf 76970377445384) (lf 565285) (lf 565285)) (node (lf 1548349) (lf 7748524314949199642662) (lf 1548349) (lf 1548349)) (lf 2900074) (lf 878297595049787416)) (node (node (lf 50031738724379) (lf 111055641018376) (lf 50031738724379) (lf 50031738724379)) (node (lf 118211393167559) (lf 9003056051943247773766) (lf 118211393167559) (lf 118211393167559)) (lf 139104933028021) (lf 7600869289869380583448)) (node (node (lf 1035927981531652230) (lf 9224263826554996965388) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 50033618231379) (lf 1056881) (lf 7895963155152276619294)) (node (node (lf 12685058227) (lf 1126027458379579414) (lf 12685058227) (lf 12685058227)) (lf 121510733439131) (lf 3162439) (lf 9150485876150976970798))) (node (node (node (lf 25840603766799) (lf 1044913185854963720) (lf 25840603766799) (lf 25840603766799)) (node (lf 12685058205) (lf 1107983372787417138) (lf 12685058205) (lf 12685058205)) (lf 15503777959) (lf 6346391613663047041048)) (node (node (lf 10478164982626875817996) (lf 127550597431304) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 127557845983430) (lf 1126035154961088620) (lf 127557845983430) (lf 127557845983430)) (lf 9372063017957968363734) (lf 7600959361861928157208)) (node (node (lf 1523884) (lf 7305604285601620901902) (lf 1523884) (lf 1523884)) (lf 12544308438262711230532) (lf 3440913) (lf 6641611585233067819048)) (node (node (lf 65424633159703) (lf 7748434236359582302234) (lf 65424633159703) (lf 65424633159703)) (lf 9224362949183415074970) (lf 3277139) (lf 7822320309438543102010))) (node (node (node (lf 927837190414786694) (lf 747682203089190920) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12819292319) (lf 137450899849266) (lf 12819292319) (lf 12819292319)) (lf 8255283307) (lf 6420223625954293252120)) (node (node (lf 999887088878043278) (lf 1107962482066112524) (lf 999887088878043278) (lf 999887088878043278)) (lf 100344237589254090412032012) (lf 69827377979483) (lf 8043744270026546003992)) (node (node (lf 12819226791) (lf 108861181181966) (lf 12819226791) (lf 12819226791)) (lf 135804250415303) (lf 3440925) (lf 7896026211044618059816)) (node (node (lf 3825639449) (lf 8560036937906308562980) (lf 3825639449) (lf 3825639449)) (lf 14832804045) (lf 3309923) (lf 134151224066056))) (node (node (node (lf 12080873624) (lf 945847186716147720) (lf 12080873624) (lf 12080873624)) (node (lf 1515697) (lf 1108013059601662020) (lf 1515697) (lf 1515697)) (lf 16577880275) (lf 7600833261072361553944)) (node (node (lf 125356406571173) (lf 7305712370893166362636) (lf 125356406571173) (lf 125356406571173)) (lf 122609439694991) (lf 114852675792886373586534460) (lf 7379472334386467536924)) (node (node (lf 1378133375436881971) (lf 1098976173398310934) (lf 1378133375436881971) (lf 1378133375436881971)) (lf 14564384921) (lf 3457327) (lf 7822347321140702724136)) (node (node (lf 67623924949019) (lf 9002902910864219226148) (lf 67623924949019) (lf 67623924949019)) (lf 17114587351) (lf 3506553) (lf 1125990077601628196)))) (node (node (node (node (lf 108862792384647) (lf 1044912086343319560) (lf 108862792384647) (lf 108862792384647)) (node (lf 8389107771) (lf 111061815083046) (lf 8389107771) (lf 8389107771)) (lf 1990887) (lf 927848735823216664)) (node (node (lf 1270064576834289691) (lf 137447141310472) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 8486466157489772093634) (lf 137452242026566) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 9298276040563618513076) (lf 7527091320773662916632)) (node (node (lf 97318121824421) (lf 9224281840953506480140) (lf 97318121824421) (lf 97318121824421)) (lf 120410953392339) (lf 2105585) (lf 7379481342685233922078)) (node (node (lf 12416622757) (lf 16509747222) (lf 12416622757) (lf 12416622757)) (lf 122610245066907) (lf 3293511) (lf 8043681235024925491252))) (node (node (node (lf 1215997190170869775) (lf 1125977980355592200) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 16980091037) (lf 9002902918560800620594) (lf 16980091037) (lf 16980091037)) (lf 1621361844068098120) (lf 6862900447727854010392)) (node (node (lf 14832345243) (lf 137447141638152) (lf 14832345243) (lf 14832345243)) (lf 58829174317131) (lf 9372063017957162926262) (lf 8855337958876459368472)) (node (node (lf 90673421238059478307602444) (lf 747675608032788494) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 16443449557) (lf 3293463) (lf 7895990182247599030312)) (node (node (lf 105015642841255) (lf 10335322138) (lf 105015642841255) (lf 105015642841255)) (lf 6241869901) (lf 3424597) (lf 9298059835337991585850))) (node (node (node (lf 9346855575561) (lf 90164517175304) (lf 9346855575561) (lf 9346855575561)) (node (lf 17114325151) (lf 108858899480644) (lf 17114325151) (lf 17114325151)) (lf 62129722466349) (lf 7379454317788934766616)) (node (node (lf 270361) (lf 6125057699778824273932) (lf 270361) (lf 270361)) (lf 120960239378634) (lf 13946306041455445753914) (lf 9372062965723380514840)) (node (node (lf 855780697969049742) (lf 134149948997646) (lf 855780697969049742) (lf 855780697969049742)) (lf 1108007568621101266) (lf 3227943) (lf 7379535391378320605224)) (node (node (lf 12416639157) (lf 97867541135396) (lf 12416639157) (lf 12416639157)) (lf 14832738461) (lf 3178861) (lf 88520081833996))) (node (node (node (lf 14228553884) (lf 1098969576328445960) (lf 14228553884) (lf 14228553884)) (node (lf 1663171) (lf 135247849947204) (lf 1663171) (lf 1663171)) (lf 16309182643) (lf 6862972505321892069400)) (node (node (lf 161631296618535) (lf 909804095509397516) (lf 161631296618535) (lf 161631296618535)) (lf 999913480378695822) (lf 1153060609204125884) (lf 7896107269240841109532)) (node (node (lf 102816619602099) (lf 557078) (lf 102816619602099) (lf 102816619602099)) (lf 16711885001) (lf 3326259) (lf 9150548923247225389096)) (node (node (lf 12685107355) (lf 11006738468) (lf 12685107355) (lf 12685107355)) (lf 17114587295) (lf 3277179) (lf 1125991177113255974)))) (node (node (node (node (lf 1946296333) (lf 1125976880843948040) (lf 1946296333) (lf 1946296333)) (node (lf 4094009373) (lf 1098969576329019430) (lf 4094009373) (lf 4094009373)) (lf 16443580645) (lf 900827139535339566)) (node (node (lf 120409073901723) (lf 1098987168514752520) (lf 120409073901723) (lf 120409073901723)) (node (lf 48933166964805) (lf 13556875338) (lf 48933166964805) (lf 48933166964805)) (lf 9298276040562678857908) (lf 8043600154838469885976)) (node (node (lf 128104984289445) (lf 9396125708) (lf 128104984289445) (lf 128104984289445)) (lf 1089990970819895490) (lf 3350935) (lf 7600959365160463040542)) (node (node (lf 9002857885867424759972) (lf 738675005847797786) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 138003407855819) (lf 3244363) (lf 8043681236124437119030))) (node (node (node (lf 96216999387271) (lf 4563582984) (lf 96216999387271) (lf 96216999387271)) (node (lf 4228309039) (lf 111062620389426) (lf 4228309039) (lf 4228309039)) (lf 128108474212521) (lf 7822131139562495524888)) (node (node (lf 1302559) (lf 639588117464072204) (lf 1302559) (lf 1302559)) (lf 120410416455883) (lf 113643749955258445950943320) (lf 7600977376260437671960)) (node (node (lf 11611185293) (lf 9002812826777043746830) (lf 11611185293) (lf 11611185293)) (lf 52232641470487) (lf 3490073) (lf 7822230227550390878248)) (node (node (lf 1107986675685277862) (lf 108861986488346) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 6241820701) (lf 3408225) (lf 88520081375240))) (node (node (node (lf 97316511015053) (lf 90167201529864) (lf 97316511015053) (lf 97316511015053)) (node (lf 96718788214909369626001440) (lf 1044946171204288580) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 140753663295664) (lf 7895963151853741735960)) (node (node (lf 1319065) (lf 9076536751577721241612) (lf 1319065) (lf 1319065)) (lf 120960239378572) (lf 1144052860663513274) (lf 6420223628153316507676)) (node (node (lf 11879702697) (lf 11006148630) (lf 11879702697) (lf 11879702697)) (lf 1777753) (lf 3408169) (lf 8043618178033072422952)) (node (node (lf 12416622761) (lf 11006410788) (lf 12416622761) (lf 12416622761)) (lf 8523604059) (lf 3482023) (lf 1125988426924900364))) (node (node (node (lf 1252047979033067543) (lf 891810587452260360) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 5704884293) (lf 16778215492) (lf 5704884293) (lf 5704884293)) (lf 68727597867061) (lf 7822203197156533583896)) (node (node (lf 96218610196615) (lf 1098955282677530636) (lf 96218610196615) (lf 96218610196615)) (lf 14027448521) (lf 14093889002893308837950) (lf 6420223629252828135454)) (node (node (lf 133053390700723) (lf 1126008766681628694) (lf 133053390700723) (lf 133053390700723)) (lf 52232909905947) (lf 3350935) (lf 7896107278036934131756)) (node (node (lf 138001528610995) (lf 801731997700866086) (lf 138001528610995) (lf 138001528610995)) (lf 1827033) (lf 3416479) (lf 1107996569813041226))))))
set_option maxRecDepth 524288 in
private def p17696 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7840f181db160e1c1438188d701d2236a46bcb1111c2235c103812911b204240d5842d11bd2c46076841111c604a40844b05829e04c2184c6450612118e22184628787001c002800901b2016c02c801b003200740798141011e0f0c13480c10fe618b431c80ab00de01c446d83710c160674471811b0996191c47f82af056623e400a842f080e0bfc25e8339053a0d4c48041ff815601ba0dbc1ff036e11d40bf47f381561f7c1af837506f20dec1b780770e0e1c8c3908727077e14345828715043e1fca582c26504c203940a243c381820f0a46ec5510a4a15ac09a43c5843e04d42b585250aa202c41e286490a26236c3eb88dd11c51f5622284ca878702ac581862d0faa18bc10f8639015601c41b881350ad614942a880b1078618ec18288db0566046c47147d580de1f4e0b2822d01ca1f543e98272960702ac3ef8b0306be0dd41bc837b06de1c5439187210e4e087c1df850d0fe702c42a6854f0a42148c2df85b7067a0caa30ec21b1609186e122813087ab10fc20e419581be1f7c20582728283065405580c10116007400c801b00b201540168009000a001c01280270282098c57e83d516151776236841c87ab03640f18b070e0a186c383812900060de418286ff00661c2c133c291055505060558055004a04fc0a0813b004e022c06c802d011e1fcc11c826704d21874305862d0c72000c0918127087e111408181050c8e18d40e585dd07aa192230ec0ab004a04fc09d87df16220dd41bc80770c3a1c1c58780030246049c20f810508391fce05587f30246049c2148b030c1618e4001843f088a040c07f86470c6a16740e5823f0bba192428983d587aa23cc27a8aff88ce1072047c08b005a036c066808b15e2023c57f4b1181561f7c1ff837506f2033c03b8707004a0394587846713c92c3e0728b0d845a067a585c62d1613077c0374b07842a07140f081e303b61c043818b0582da08ec1fc81869607037c3ef840b06ea0de403b8707160308b40b2827295ff099c01680cf04a60ffc1f583f50fbe1a0c01986c495fb036c0664af184ce00b4067824904a60ffc1fa87df139b1aa40198676922f1c140f186368aa7154c12f85270b1123ce1ea84f68edb199c044876c8fe71fcc06682730c5a102c3ef47f381b6037c31647ef802a000a3f5c197023203b23f4c06f122e01da2cec717011218c20cac0f30156030400c8055004a009c09d8141027e0024003819508ea27920cac2c70012001c3f781a100f614c428c859d0fd61fa40ca82bb08a227da0cac37d13ca081c271817d0a260f540ca84f68fd709dc00189e51396041c57c47e9939a1fac3f488f28fdf05fc0bd81fb040e1fbc3f98af095eb10bc0874af1831a09ca561c19102f9245e1ba87de91e706c40db827291bb045c139408981be0de404447df81be02223edc419085a10ac2fcc017000514d62cf85ac867f025c26c85470b7617e2079c0f3067e006c00c80c115e20014479451d9232164a079c007000a02ac00d8019018214d419f87df11ba03c401680090fb603cc019851d122e000c00b8923000a002448b81470032001c215841d026204b40f480970a821464298807b034205ec07388da8a3b114c15e851d0b3a07a428c817f0a62068403d40f3800e0014055853501e61f6e20984710fb6237c0c8807700de03b41ba892783c6022248bc27711ed03ce07981a102fe07a456145dd844617723efc33f018202ac00d80190a6a00140038af5124e23843ef8471122d2bd600d80190a6a001c57a4917832205ec03b806f03660dd404448dd867e006c00c80c10a6a0df446e838501e200b400289168aaf155c48cc5e50a55245e4918afd123123761be833f018200b446e8383000a006c00c853501e2001c48b8af5840e2be44fe8147034203ca48bc92715fa246a46ec005124a23740a38af891bb030446e801b15e9237600c801b000a001c170803301e6068457d891711ba11d457f4afb84ee0b1219fc05515f50cf619f833d07f52bfe0c8817a95fb09e42378003002e0d4c1904afb815600240038025027e277a29ac1af0a692be6103813095ef10ac14e4af5807614ac28d855701ed0a5e13a829689ff14241f184fe95872b0c04b4af38a1213fa2eec50b078a097c05885830bfe15322c3c50f08ba097c2ee85df0b0d2bc60d385348a3b025c2a2851d0b420af229ac07b0a6a14742ac80f895df17942fa4ac395861502576c13f004927f60bc817f08e211d40c889fc8baf17c42eb4aeb833a03ba574c55501ed17262e4840e87f315e42bd85210a46160c2a7825f07f202c2079c0f300f62b9e2ac85978bb214d22aec5bb0b2d147e28f855c95ab2b5407d4ae5862a16462c885f30b55167e2f2859e95c704fc0774ae182e62b6c18945b18b7616c22e6c5cd081d2b7e20783130b9b17342d7c5d90b5d155620785550be6172256ec31502ea2b6e2d885bb0ae92b662f9857095af06a4564c40f159205d256ac5550a3215c40ba416f834e05ba569cab30ae105be0b785710a32155407c4ad1835205d2567c5cd081d2b36564840e959711445624ab5956a167a564c5cd0ae717642b94abf957e0af2563c2c905752b1655f82ba958714642aa80f69583004c0014abf956e167a55ecab90b392aee2e48ab98be6164255bc51b0b97172c2074ab58bca172a559c5f30aa9) (ReplayFast.packedGroup 6 0x98406e83d7000618b4132832d0c5e01b431f82690c7200b412e8213044218dc0498649048a092c12385410c6a192c2ce8519006614c431e807d09de0cec25483e1020a10f421fc3e70c860ed42e1443d860a10341bb84b711e606744f1432d818218e430580e50246049c21e843f0006005407f89d90b3a00cc31e82ff05560dac3208343069210744ed846f13c50b3e06e83d7004602f2133c007000a002406c805b00b2006c00c801d0116030404783f9019a18e41e086330ada1674019863d05fe09a413282610c46037431682670c5e086423186450aca2bc405e83d307ae18fc2b4863a84cf0f0413080c10032001c002800901b2016c02c801b003a022c04783f9019a188c06e82670c7e162405e83b3079a0f5c1ec86430c761924470850b0906149c26984ed0c02180c29185250b6e16941968383059d16260608019019a001c002800901b2016c02c801b003a022c04783f904ce18fc31c83c10ada1674019863d05fe09a431180dd0176008c31d83bb11c2149c0f485890c96096428481a100f614c428c8541012a0f7c2e1864106d60fb420645c386c20c3c1fd832b0b6b16fc2ff85b48b130bfc134823904a20fcc31a840d047e0ddc28686468a4f08e431b8093048a092c2a086350c9614640e385090a62097c03e858906c20f8429385c307f515b6123856d0c6d23861dd83c10472033400380050012036402d80590036006400e808b0182023c1fc825d042218dc04982450496150431a864b0a3214c403e836107c212a42d3c3fb0b7a14a43028af284cf0f0413480c10032001c002800901b2016c02c801b003a022c04783f9019a188c06e86390c5a182c01683d306e2000c13381e90ada1674019863d05fe13bc206810307e609622b6c239049a095431a864b08ab142411f4267800e001400480d900b6016400d8019003a022c060808f07f2033431c8371078218dc123859d006618f417f82668783030400c8007000a002406c805b00b2006c00e808b011e0fe40668623078218b4036863f08b218bc09b84548ad30eec22b856c89df0a4400b44558032006c3168623045e0374139815f000e002422c812c826f144c28a85170c92191c32283bd044211f41b28455065e04dc2db85ed0ad11166117816501ca1f8a1e0c0c10032001c002800901b2016c02c801b003a022c04783f9019a18cc31c862d0c4613bc1078233046e02e43178649078218ec182845911b60acc21f80ee88b30d7c1b5837706e21904323863f03a212041de81fe87830f0422c856d826e0b442b685c50b4d13be06c8059003203040478007000a002402d801b003a022c1fc80cd0c66238431180dd0c7218b4139816502d2057c31786450b3a086428780330c7a159457880bd07660f4c1eb83d90c7e18ec324848308b204dc277856b0bbe180a578c0dd01762bc22b2c50f0432001400383db07ce0fcc1f686430c9619041218b0b00f614c428c85410126135409a84fd15ea1592585c1c709522c1e12f8af31607160457ac6070c092bc617f840d13c30dc403a48e1800e141c28885130a2a192c3248647043a11fc0e881890af214842c1825f047a0904049807b0a8223662f9853091af141c28885130a2a192c324864704861fce10e81d10e5311fc1a340cd800e001400480d900b6016400d8019003a022c060808f07f200b406d80cd019e0924127825304ae2bc411c83ff08020fd431586db0a1208fc31387e70e52193c019865a8fcf19e401986ae8e53099438a8123024e10f446b810e8e3b129425486d08e2b0394095423f8422071c0b6825f047e061a382c5ff0af11b6e34480330d9518ae33a80330d31189e33980330d1d187631380330c550fe601680df0fbe0d7c1ff840508160dd41bc837b06de033c38387230e421c9c36d850d00d21c6424081d1028207fc1dd83bd0e3a1ca411b8273017a08e4011871504320d1e0c4825f047f15e42ff858283ff143419785b50a4216fc2f583fb068e13020a0c1650e2a08640c4857b0a4615a409a408f8182022c00c801b00b203640168005000e0504266808f038a098c1358afd03fe18b40ef81d90c6618d410d861d122e08340b581870af60fe4291823f0ad218c409a84bf825218ba0ffc26b04c607140f081e303b62c1c38287030e02083410d816b030e15ec1fc8523047e15a437f813501e704a437e408f828203cc060801d0032006c02c805b01b201540048005000e023c25f862d0fce07fa1e2c377099107fe31c8009000a001c1e288db03fe02ac0c8807106e223b447181ef023618dc1578245048e005457a43c58012001400381ff078a063c112819b0c6e07bc46c43c58fa60f122f2c0970b5a150e2f28542878b0f1431747e78032023c060801d000e0014004805501b2016c00d8141097e18e431687e704ca1fcc091860b015601c41b8802700060c1446bc01505551f9e00c808f003618b405580550012001c03787f301561f9c11680248fcf02ac3f1816500491f8e3f387e304e51fce0558aec897f133405587df06be1014205837506f20dec1b78b0300ee1c1c39187210e4e098413287f3077e14341e181270866235c23d832f0b6a14842df85eb07f60d1c25f48d789e6278423e872887870394012414181e6030404580190036016406c802d0012001400381410786098c57e80ab1616)) (q (ReplayFast.packedGroup 6 0xc1498354880702cc480432d888a1f5409284c909221224216810f09720004149831f06a907c609a825704a6093c12482690472033406d808f003a006400d805901b2001419686570c4a19a432a86530c9e142410a8033015a196c2a5854d07ea0bfc29485210afa160c12f81cb034619940f8837709aa134420686610796199a196c13504ae093c124826904c208e406680db011e007400c805901b200b4002832d08c6100c1fa8443019d100e12b8253049e092413482650472100a231c6290d7a1a9c34a8509042a02b42a5854d0a5214842be858304be072c0d186b903e2133426a84d10d6a1aec24783cb09e5110e221837100e1110e17f840d014e0f1c038440381b218ac3f386db139a18742848215015a1534290858304be072c1e08445024e0ddc0ce87d487831b1c019868486130c2435e429184ea0a440014135819a036c00e80190036016402d80d9005a00240038afd01a60ffc200840307d60fc41fa83f70782026409a84430cd2198432f8509044601b432e4443845e09cc580815f025510fe2598417096d09760bf89fd08d611d426a84d109e61b5209ac0d9026a183432886690cb619540018509006608ec3278653020e06ec0e0847102f904d609a85090692097435e413581b210fc3f3813504cf110c133443f81b2097421f815f0c4e273411d862b088606f40dd842d020612bc20d8002888705f420d84710006040c0e0443f816a09ca12ec4450faa0ac4264846504ea10ac25c825d002a05f40dd43c1805a036c06983f707e20fac20183fd07b6033404780190036016c06c8009000a0cb41e086250cd2198432f85090772088c057865d0a96153429485210b7216fc1fd833d06c60e2433284cd09aa133c24886550cce089427943c1800e001402c8019011e033419683c1005a2bf406d80d307d6029a21ec4450faa0ac4264848907c310ac25c43c1805a036c06983f508060364112827302ca057c30e83c107bb087c46e80ac878319ac019866e8693142428686d6865b0334037432b891a13ca184c5090269099e07e81ba84bb11141588af7099104d634a868d04761a9a066c0db017e023c00e801b00b2016c06c802d0012001400380cd038a098c135827103c2078c0ed81e715fa034c1ed83fd07d60fc41fa83f704ba04d404c806b04ce0c2411d87510e9e088c3a643098eba1d7c111875a84cf1d0c39f82230e8104d600d825d026a029a12ec5090a1a1de209ac1e9011e006400d805900b603640028007026a097413380ad0dd21b8437186eb06c6041423f847b0dda082c2794267800e15342a785210a46160c2bd825f04ce061c0d2807b02ea2b6429842678e8e090439c425d84ba1b8410c81290db9097610d87430e8a1d041dc836304b302bc1fd854d0bfe16fa09ac0d9026a096410d80ad0a9a153c29085230b0615ec12f8187034a1d54121873084b31b9c01986de826b1cbc019873c819b036c3ef835f07fe1014205837506f20dec1b780cf01a608e4124824f04a6095c09a809b00d2096412d80cd0a1214343de40cd84ba0ed40668795047e1e7212ec797047e1e7a12dc7b90f261e6c286823e84b31ed428687af0f621ecc111c3b5019904d611c81350eae1dac3a486e5042a14340e581b78aa602b209ac07704ca08e40db86f10df61bdc37c86f5094e14240e5822301ca1bbc109825f026a160c2ff85668447048c0938429096e278a0dbc265047206dc056854d0a9e154429085230a4a160c2df85b70ad6088c0728259077e0cac09a877f0f02143419e4259826a1df2111c123024e10a408784b7002a27644f187e50692097c3dd81cb0f3906de132826104b60854111821f0f5e1ec43da87b70ef60efc0ff80e508f6048c0cf81b709e506b61d983cd07a6190c31f80cd87ba170a047c0d900b6016400d80190182023c066802d0116098c57e81ad0c5a0794323800703be18cc0ec86350a1a08ec04985410a3214c403e83630c4609c413581c504b2041423d848108fe18fc32483d309ed08ee11d823e84b3036402d80590036006400e80c1011e0334016808b04c62bf40d6862d03ca191c0ef86330c72188c13581c500120864108862f122e024c16785410c761464298807d06c6047431f8481077607fa08ec60b005a0dc400181290c6200cc31e82ff052213bc08e82b0835b09ac0e2808b0012001c0f081e303b6079c36c87030e021c4c035870d09020d94082821904221bf404982cf0a821c2428c83bb0a6207fc03e41058a1a06242bc85210b0617ac12f81ad0981033613383c104d2099413080c10032001c002800901b2016c02c801b003a022c04783f9019a188c06e86390c5a01b431f832d0c5e041431d825d0442096432483d9017909762b4830884b301540828007000a002400c801d01b2016c02c801b0116030404783f9019a18b41e0826504ce0cb401441058182006400380050012036402d805900360074045808f07f20334311862d0782099c036863f0c72182c01683050006041412e863d052213bc08180ff07c207a412c83f305ed0f8600486370126092c2a0864b0a321424298807d07c210fc18282f684bb099411c863901b200cc2ce824d01fe18d409284330886111432286470396161a082c007000a002406c805b00b2006c00c801d0116030404783f9019a182c31182670782) (ReplayFast.packedGroup 6 0x364003850d03a208ec0678637007608a429582730a36144c299864900fa087423f83630209087e0af80fd02ad033e0e8850d01ba08ec31b822904e61444289864b0c920904252821d019e13fa093c0dd0a2a11143ea8273024e108c11980ee819b036412b80cd0b3906de27d84ed0c0a181c2fe40cd93c203320d6c2cf0c75033606e863311ae0334323850d05fe085432081b7043e06b4206421f83a214341ed83e707e6190c32584a30486087c11f8637026b084426a8134847f0374114824504e5087e12181d10a1a0594317821b84322c1a10ac2ff051e0aaa0dbc63301ba235c06686470a1a074417f864106c606dc31f848103fe088c1d982d10c8506de32386350c82129c17f80dd07a610341f98195887e050620189b8819b0bfc1bb80b7888a0aca056c0d90fbe0224034806b06be0ffc202840906f60dbc056802f018e02dc0af8195036e03340a081c703a21e820dbc24d04cd05060668141036e14343dd80790f4106561148247032906de11f825b04221e84240834682831e6403c87b0819b1e4403c8794816f036405b87890f16187c3c1878f0902074428681ff04460eec3c68785057e033405982da819b03341d440ad8fbe0dbc1bd806b00d2022405587230e420fe438c8727090202d40e8850d0282088c0ca87250472027438d8211068d026e04c808f003a006400d805901b2001404d81c5015a06dc32b87070dca07840f380c70e760c243b541b7838a077c0f181e50d1a18e4314832b0d7102b604d81c50132023c00c801b00b20364002800705e202b43168625005e031c018864f0cb6061c0db8215043e1954094864c830f0bfc138826f0a1a143c33286630247110423040ad838a03641bc81e103b6079c05680c70062048c0c341a5884203b20c3c73d0ee20c2437340ad8db21c04389870304361434056854d0a9e148429185830af6097c0d281868657031c184c21b0a1a06da180c033006218c2178c09b03c62c2212cc371060a267c09082b281370264047801d0032006c02d80d9000a026c17886570e0e1b943ef80c906be0dd41bd87650ed60efc286825885e3026c04c801900360224316803105e2196a17ac24704e50bc6044830882df04a4012412385fe0bc204dc099011e007400c805901b201540028007013605bc0918639005e031c33c862900de0bd4180826104d20954123824d08c50c061ee87d30cd90bd6012812901410b461f3840c8247026c0b780990246006400e80710142091c17a825784ae07c2091c12302de026c04c801d00320154004800705a20cac18080a0867b0f94206430182be0014004822506010cae12b81f106130bd403843018fae1f6413942f585fe0dc4178c29105550b46012816501ca08b43f1425d857e0bd212bc0330062167211ec30505220f9c15f82f084270954123824d061107c631e802f0cf905be091808f0012001400388d300aa0f0c4cf4123813601ba065c0790d3102be31a802f0ce9026e04c808f003a01540168009000a001c3ef83ff08120dd41bc837b06de02bc04d8265019601dc0b780a3014207f412281f10006048c21f88ed120206ac3d0879d09461e8a091c025004e039415f8123002a0bc20b7c0b7048e0282066c31b063a11cc1d640cb933e0154066409b8fbe0dd420580df0132023c00d80550012001404d80771602009406580a103d205ba0f8c27504ee0bc20b7c009000a001c46d81810012001408b819111da05bc47140cb8fbe0dd403b80cb0329026e3ef83750816037c02a809a815f0154057824b0142267c066c7e90786234a057c7df08160ffc05780a30142136c28140cb844a028205bc0b7006600c438b40b78e3e00bc3c340af8fbe0dd420580df013701dc580802511a50266047801d0032006c02c805b01b200b40048005000e036c066809b038a098c57e80d307b60fac1f883f507ee02bc04c80b70cd2198432f86550a1208f426a80cb03ba075c33286510946084409ac4fb019f2c0c12f40cb8cd2142432f82230cba194c11d806d0ca102de137826301b200b40ef81d903ca0c241a480b7019e032c00140cf88020ffc13a82aa819703fc0ab40b781b2189c315823b139902be01680db04c6034c1fb83f107d60ff41ed827104d6036458486250cd2198432f85090772088c057865d0a96153429485210b7216fc1fd833d06c60e2433284cd099e0cac333409b819a007400c801b005a04d4129809b0cae193c019865b07ea0cb204dc1f1026a095c127824904d209941308239019a036c00e801900b2016c06c802d0012001400380cb07ea033c04d832d0d7a1a9c34a83090d6a142426a83df016e0b44206835f06021ae425281cb04ba13ec30285290b0217a412f84c1042611ec587866c86030dcc1b686b104461aca168c3df0a120c0417e86b70d5a0edc27e86050a52168c2ed82d108ba115c219866d07830394093432d85fe0a4417b40cb826a095c129824f049209a4066808f003a006402c80d90012001c31587e70db62734284823b0c4e0cb41ff840107e2032c21e871d087e26e2196c019019a04d4129800701b2016412489cd049e18ac12b86db0a1208ec313801d0fce09940f8826901b600b40048005019e026c196836b06ee1c7421f80b30e2a237a196c6db0c5600b419683c1088612942014443887e1f6c258841b08de))) (q (q (ReplayFast.packedGroup 6 0x1204082821902521caa05bc1e703b6078c0f08271038a0de403580b705fe049c06582150e821ddc3b987750a1a0d9424083b50329032e03c87510e721d343a983b506ca12040ff40b7838a1dc439e874b0ede14341b28481047604143ac821902521cb2056c1e703b6078c0f081c50e021c0c389850d047601ac48b870d06ca1204082821901e500ce0198707005e1cca019c03301b20de403580ad005e1cc403c82150e6d02b617f81270e261c3438882150a1a088c3874033806600bc018873480671bfc019870a80d3026c04c808f003a006400d805900b603640168009000a001c05680690c5a195c01780c7019200c4327865b016e032c28385130a2a1db4332806d038e1972065c60d019601b4066836b020f197c03c86530006041c27740b78ca202dc28385130a2a1db43f98664816f194432b82ff019602dc32e80cd06be10141b583770cbe199411181d1090219840ff83bb04861962066c65d05fe049c10a86610446197a05bc65706e202da065c50d0cca0bfc287866302c6048a05bc65705fe03741e9840d07da197c03c8653049a02dc139815d01d2267c05988da816f08cc07480b5133d01a606c802d0fbe0224034806b06be0ffc204837b06de1c1c39d87650ed61d9c01884810a1a0744111876303fe1da41dd825d0ec102b604d80dd0132007400c801b00b2016c06c802d0012001400380ad016e185431c802f018e032401886790d5e057c065822f019a09cc1268695026f01e43598003052a040e07f8016819b141c28985150d761ae403681c70d61032e0af80dd0d1a084c06582730a0e144c28a86bb0fe61ae2065c229046604ba05bc007000a002402d80590036006400e8099013602b406e808f019a08bc05b80cb08160dac1bb810302be09cc12a824d087e04dc34e86d30e3a050209bc255049a10fc03c86a50d42128c0a04103805e00b412b860f0d0201e408180ae819700c406480c701b200b409b80cb0a0e144c28a806d0396099c36386c90d82071e1b281c68397087c28a8511087e072c34e86d30e3a0caa0e5c5150a2201e435286a109460c244dc41018d3601e436640cb82be08bc06e827304aa091c12681010692032c13386cb0d521a6436384a500da1b041b2821b0d8a0f341f2840d060a087435f40cb845e03740af827304aa091c12681010692032c17f812700da06dc34e86d10da61aac36686cf06ca1c7410d41b780f21a6c111869e820311143ea84910202132423d848f04ce128436486cb0d521b0428581b6826f032401780d9005a095c067868100da19fc1b081370a0e144c28a86870d0a071e23e83bd032b0fec2da832e826f0bfc09386830446142c28686870d0a123c3ea40b7845e037406c802d026e057c10f8635016e102c1b5837704e619043238255094e065205bc21f0c6a072c31e82670c8202dc32384a7041e071c32041cb843e18d40af82170a0e144428985150a2e192c32486470c8a0f8c12081cb094a2bcc30285290b02176c12f845d044210cc1e0862e842f087c31a815f045e0374139823904aa091c325863707c609a410b8647094a01b431f836504b6086c32183cd0679086e28483b509aa0fec10d84fa842f142422287d50922132423d848f0c7e128432481b7842e13441de81b684d308bc06e815f04e60954325821f0c6a190425481010329096e1f18509060a18ec10ec3bb0b4d086e57a85bc8203057c22287d5091213240928101097104de06c802d04ae04dc1ff832c826f0bfc06786410436191c286806d0c7e088c321812704d204dc22c862e82070a440018103002d086e17f85150faa1244093848f0c7e190c324850b0445083e288843f0655071e323850d05fe049c321822300da18fa093c0dd05a1033600380050012016c02c801b0032007404c809b015a023c06c802d019a031c06480310436049c1af840b06d60ddc1b882b10196087c0af80dd043a1a7436886cd038e1434240823b020a1aac10782f4843b01e4350869b0a1a0744240822303fe1a7c1dd823d0d2d032e361821f0195049e0af82db024e0bfc12d8267043e0872133c3ed051e099c13c8354843b037410e869d0da2143411d86ab0452091c1398511087e1b4c252832a843b01e4350821d05e21444352843f09460cae3f0830981661f72178c0dd04e6095412386a50d26128c09a869f05a30f34168421d83a21434107823704be1a8c2c1847f0a4215e40c4412782be037410f8699038e0bc409386c70a1a08ec354822904e6144c10e86c885e3095412386cb08aa1aa216dc6110d1e099c158c69100f21a2c10fc24d043d099e17f83ed051e0d541ad82b108de10941ea425b85fe057c28a84450faa049c10a84c90562119412a824d07c1086e01780d904ae19cc17f821b06be10141b5837706e21a04342867f0a1a0744240822303fe1a0c1dd867b04870afc16b421b85fe00bc06480c701b200b405b86850a1a0744067868100f202bc121821b0a261a1c10ec21d0e51086e06e821b0819090e1e683d30d06088c33f421b83a214341f383f30d061a2425181350cee08fc0b2821b0cd504d60e8850d0269033e17f83ed051e0bda05bc2ff016d033600380050012016c02c801b0032007404c809b015a023c06c802d0c6603340a3815f0ada087c31a80cf0c8e0ddc09340cf8136037404c801900b2) (ReplayFast.packedGroup 6 0x12a61bd8222894f0e7c11c44a5825a091c09744a387920f3c11e44a18056009c0b380648177101405d8333091701dc03881e10fbd08b6245822c8207122c081423f891608fa206c48b081909ce2458272893f0b8412f449984ee2b02249c1e90261124613b8002891f0444076448d841604ba245c7fb00121f32018c2c900620a02244c5b10625120e1c1831288ff2b3c2b9817088fb051c0964463816601da230c345024d117e1d0823888bb0b7c05980a288b30cd412d428786760a1a22bc015048511560d582f4889b0654567444b8a3e17521eac11107a9110e195828c86930d2457d4441818200ea21ec55d05110afe15f83a6845f02f41178074886b0f1c1d6440f88ea2b0a205c37106d20a5a201c4bb0955074e0e9817087f706a407c43f986760c8c12d43f787460eda1f1c1a101f50f860d5817487bf09e4001426983ca09a2116c22d02ba09ca0e1c4e509be0f2c0e143dd835205c21edc2d7004d0f560c080ec878b06a407c8111076603b2085c42902150d961a2836487870d04145410b8236042a1e0c19302f50efe00488528457139426e822b0465070e1188232837f070c13181be877b044c07c43bb866608f21dcc4e30466098411043b788e608ea02fc05f00490ed6172855d05190c6e00a831a876706040b843a98a6a0c4a1c4c00711210de6233841f08390d960d7808086c706bc07d4361832a0b121afc08f05150d6e164806886930df418a4347801e001c435433d895610d407c42f185e20a3a197c2e505722af4146432d85160cae2c88310837b07640de41998332046404d4321860e019218fc37b00e90c760cd80ee863709d40014319830203a2184c24f01a50c06151828a85f308d411942f58b9202bc25542f3816600aa178c5b106210b6e29a82ba85a30e0c18a42cf85ca0a32162c4ad062a13e41be84e4818f143406342c38a1213f2042c0d701090b062bf8576856315fc2a442af8afe14e2156c5bb0a8d0a762dd85368537177c2b742998bb21512149c5f10bc10a462f885d2851f173c20742718b820fea134c5150789099e28988f280cf0384033406381c2018a032c0e100c902f606e80bc84bf09dc16040d381b6034a068c0db01a1097628b845e84b709e418e425984f20c6a12bc2790631090e13a829a848309d414c423d84f20c7a11dc279064108e613b82c28467144c27b42238a2a132a110c5110a09087e2888502843b144c27a421b84660b3a10cc25f0b0a17b42b042178166029a10ac2f908020bca109c2c9159508460a38130841f06840ba405382a200440294209840a04c20ffc1510022043a0f8c27708390756105813083a72ae42b841d180da029a0e5c5bb0a59071e25e84aa838b0e8416241b7827e0b7a0d6c28d095616540cac5d90bcd061e2ec85f682c708140bf41418832000a09bcab70be904d60a38ad4824f173418a41238aaa03e208ec5d1081d041e2458493083904161568409055d040e18283c9081904060a8813081e7074c08a40d988ca107c212841c819f119420e40cd827e03aa02ec0d700b9032e2f6853c819304fc096405581ae0152063c1d5098202142f780b78b8a14fa058c01100050176042805d016102be2f985e2815b07bc564409b884603b204cc1510215023e55d840e80d7108c5754069881e2ad415c405d8a9a17fc29d405b889a10442254059893e104c24c405580ba14bc291853d010900ce2dd858c8063103c2c585f10b8d00be23a820902fd00760d38ad4803709d414e4019803a006400d805900b603640168009000a001c0478099013601a40e28271006601543168657005e00c4327865b030e01ac32e80cd06be0dac1bb865f0cca01e411186530cc2075c328848103fe0eec11e865880d70bfc306827101ba0f4c1b8840d07da041a02ac03301b2015401681d900d602bc06380c9006202b430a8695026e1aba056c1e503b2077c0e280ad016e032c06781010d3a1a4436883650902041410c8671042204a435540cf86d6099a065c1e503b2077c0e2868f0d321b1c360850d06ca120411d81050d520864094866e816f0cec03c81010d321a2c3508365090207fc17f850d07660eec0db82430d2d02b60f281d903be09c406e83d306e2032c05b82ff04ce103430c869d0d221b441f9850d087e1b4c11d84a5015a1aaa05bc6170d8602dc00140cb86e20f4c0f281d903be09c406e833b00f21a64309868b0d420bfc093840d0d3e0fcc21f86a5094604d434980ad815a02cc46f82910006046400b40af83ca07640ef81c501b218e431986350c8e143411d8917015e18fc1b28481020a086425f40af83ca191c305802d015e0d8c0018641016f0a4c08140af87a6079432381d90c6a077c319827104d6071406c8055015a047431782190416041423d847f09e61922056c3d304d6037405e8259025200a2035c1d9006600b418080af03e201ac01780790cf2033c340406b80660c040f881d9015e07940ef827104d6071406c86390c66191c286823b122e01ac31f83650902041410c862f015a0dac320822303fe190c1dd809d035902b617f8215024e1904111864280d70c040f882ff03b202bc0f2827101ba0f4c1b8840d042a0fcc320864b087e12a40a0403384e2071406c81e103c6076c0f38033015a032401880b70e761d243b5850d04761d5c035876506ca)) (q (ReplayFast.packedGroup 6 0x5263ff861c818b1fd428888e881870d141b28363035e0d7425680c30182031407c82c302b2182414d81488c4b16ac2d98ab3058203e41ea83dc8c470034491461f8f8a1444405461d8a22245224ec3450b7e0f8222dc46504d3130c24d4133827e01aa02cc19d00d603b4099845b09ce127402c8465088a09a230dc44f1549186626184ae8c2f0b2415d4615898603bc309c49b043b087424b433b867601fa29dc273096e0804095410b8216046c076853b01d5123e24780f884a312d42578251003515562aa86128443092c11040dd8a2204fc06e4613834e11fc1ea80f884af169412b44038806126a306c60d084610845474611827e04d429b40ab8156024a2f9c5f302e90e661d28238864307a429b42d386420e641c882d28c1f0e0c10945e5827e14dc0d38135825a07a409a432195f60c8411c436b81820bb62f28312809b0bb4026836a848324d43f682408c1b27a420f89ee8a8f2a3420f8a9289e712d4128c25109e509062a382ed04810b6e22882da8c170e0c2288ac685b70b2416d460783ba088a302caa1083e2a72301c14701911806101813085a30d0c16845ff810202440ba42f186520bc22fec2a10b9d0b6e1c182db09070ca424145658a3e1592068c3f501a117ee19485408b23173c2c8854086570d0c194832b0b9d099e2118413074a12341058239027a099a09bc38503de113c09b85c08bef25dc2f4c5e9034e15862ad85750ac117d656981708be7025c15685748be3049407445878b0e04722f7c3a515f5127e163849f051102b622780ac8a3b1744060851c8bdb113c53f43198582044418c81728bd70e6417b45e9868615742d883490ba100d62e88081006a03ea2d1c0810b2e23642ca85ab0b45147628e80388bcf06d408741c980fa02040e480848bc716642d985a28bc30d0c57285ce89df1304208815103fe026427781008bbf002443045db93ee113c4fd45d9858217ea2eac2a30511174e103812e84cf099c27145d186860a322e7c3430515173609d812e8b8f0f9c21a44fb816601c2169c2d3081a0b9c12f432185d60b4a015c025064200aa070c1e109f5037606e80e10049171620382f68b870c1c16b45c189d213622dfcadb062116f6126822c8aff0b5c25042d385a615fa1a5c41308220d2a22ac4bd08a90d2e1a5854904b50fb657d84cd07d9034e12980d28b77058403245b984aa087a27cc4f909610aee1c182ba86df104c20884b509620dbc1f783548b6f16dc4a945318a6212d22dbc45112a916d61a082f08b4f0ce41ba806e8b4b0f1c1e782388b470a341a4c2e10691129e103856c876f0e7c25383b715f516761e3840c8b1b236403f458b840a05f22c4c38108a62b7a2c3c51f1592124e24980fa81b7036c0974585825e160e252820c8b0307bc1c28adc8aff0b542064185830a15f60f7838515c115ee3ef808906de0a5a1adc45106b5128e21184a2818f035c063435780ce0d5a264c14b0991026600880988af311dc11d431787ca0c5a265c421099515de23b8ac281bf037c4934503885e140a22bc42f08ad12a60f384a88adf11dc0bf456d88ee05f22b5c37d067608ea10ec23507a208722b4c275085e10721d8c26504de06ea1d7c3b107fa0eba2b3c42d08390fce27184e108da0fca276c46f06a608ea0a2c15d028907d60fa817c86bf035c06a834300f90bfe150835e82cf0f3405e406782ce019a121c24305fe006a266c23905fa2bea0bcc205032205e40be8413041204bc076815d049a04f426641c584ee071225bc153029a09ca251c24501de13b404d43b785fa11cc2518473076e12dc11e451984c2080c29085188acb0b042b0c0fb02ea124e0a3849281b707a40b9404d81c2036c00982ed0099154e0d380fa8aa3130c24b454f834e113c564454d83b6043218ec13d06390d761c283148463106c20a8495093608c40ef827286b30d741ff835881fb07640af80fd0249152e1c283128a930dc41b482428a8f0bb412f4545885a17722a0c343062114fe1f382f68a7b02cc050453b821a09340eb822c8a731fac2964537827e04ba29ac7eb04e514ce49e8a3f05ca28d2298c251043d14be0cb80e88a5704e4295452d825e04c409e8139029e09ca295c13d0852046c21081290212091407681d704e5141621085048a2304fc28845298842149e21285dc8a4b148410f40cf8846033a288c12d025e1294288452387fa0b7a290c255049604c228dc24d0c35146627084e508ce08ca1b5c25f04832bec120801b07ca0daa289c4a502ad144609f80cd0a161444077450d825e04b407580ef0a1a08942894511844a144228bc20b014d1456097812d0a27091c288c15f04e5143607781df01d5142e09f80cd03be03ba283c19704e5141608d80ea8a07005400d44ff827a04ba16ec13d02590b6616e840705b113f625884b906da088a1f9c3f3044113ee1b787de89ef0e7c1db44f58262089c09644f387e6087a1b5c36b020513be096824509db076426744d189a204c21f8c3f101a5136e1fa80d289ab0fac06944d38492034a268c12d099f05941138272899b076413944cb823610a422444c9827204b2260c0e101b6054402544bf88ee096a25bc36907db0fb420644b384920fac04f80d0857b114c1c382bc86af019c0b0812c862f0da418b83568897044c21c844b01f10dee1bd836f087d) (ReplayFast.packedGroup 6 0x3042d1405b8012003c006807b0002016c02ec05d0842046c06680eb0f7e14ac29c405d90b60b442d6859f0c16217a02dc001068601ec006800f05da09dc00480d900f20ca42fd85ab0b5a16a42d988d90a860a4c16080b701820dac040807d0346016c236852910be02340b98487090a07a40f584e709d60d9c02e84e306fa025202dc7d1103e016c43340b78f82200c02d882281570044277408d80fa020c046407b886600040428009001e003403d408d830205b4055806e810b00240078343034e18cc2ad857501f603e40ba817102b207ac0e681150ac6157c05b8705031217ec19585ab053e021203dc8530842187a000c07b06360002026c42102150006004800f001a01ec02688a1011a0d140d585811146107c2148aff0002060a046c345035610cc04680c1010223642d5831106521834247408d913e0ca424e81e9020220aa03dc04d00f600340078009011a109c13a8009001e003420f8aff018a0d140d5858110ce18c4007800d0012107c13a842715fe0d140d5858110ce030c0f48537103d0316432819d041d023620f808d068a06ac2c08a131146030c0f4813108ce06ac1a2814706c627b41b0855881870f842b8857511b22acc05785b101850236486813313e101ee02680f5011a00340078009065210cc0dd80c5068a06ac24e831103da07ac2d585b311b22acc05782c100fe01ec0b881cf030203cc4e8842101de04fc40540f3895a12ac1b180f90a12056410c80f2818b21942108149090616cc160820f030205c40d380c4841f1084077813f103906ee213801301220d140d5849d062207a42d5813111b22acc0a3808101820d8c412409190ca06ec40e408d81ea0ca40b5804d037e003c006830d06b2022c10783450356127418887ab03d216ac46c8081012202343d686f3078e0ce41b8879d025e09ec10d87a4841f27c448681bb8842037207ac00f001a002403cc86310361f3c02dc4210a2101660d38878809b016c026807901ea107c00780090376130c20f889b0592114430b83a90b36216419185d700b2132a0ddc2750a8903d603c805b00120c6c07a41838f8e042c42c40f59136025e16d889e80f3013402d800900f2025c20f820e812f025c0d3886c812f107c236889b0592114430b83a90b420c8c2b983b304d101e6026805b00f20024007820f0842025c16d885e812f10844314079801e016c04b8079142a0b6c50840978866108430682db13d501e60d38009001e016c44f82db090616ac2d98ab3058205c40ba818103d204c40a380f5022203b44f5404d837609d43f7805b001e00240c1804d083e01e412e809710f5097603c8465083e0e0c189832304d206744334097834e16ac2d988d915660b0403d817502e207b40f5818101f2073404b4079883e0e0c03c418380b6003c16d84830b5616cc46c8ab305820614510825d034e01ec0ba817103da07ac0c08183012d097621089f8812f002421980f901f604440ac80ed022a1fc410c404d801222ec1c181ef08a6013413f82bb0b420a642b985af012e18b40ba404d88a601341d485810592069c50f42418fbe101405e41bb80b6002445181858706114c314407988a60614191841f03de125202dc07900b606ec007820f084227ca107c2750a4d035604c815101aa13420ddc079150a016e120820f04ee1fbc236842502d6016c0078421001a002440487c305a5016e204834f0552131425a83b10a3606ec12e81d900b509061078421001e27b2107c2770a4d0616261846503de0e14212854b0afa16b42d9818115de0b042a8817509ce068427c84d680f3090403c84210866083c302818513e5083e20f8415084a10cc10787ef0c5e0ca42a3420f83de109426c83291446153c554407980f2083a120c0091171083e400800d001e249428889fa80f310942ec8079150a09d410783290ace2a82107c1ef0a960dac2d9820f12a501e62df8079002a07bc212854b06d616cc16081750342043408d81f100260904232818512ad16fe212862f065216fa317c1ef0a960dac2d9894f041f0b0410745d98bb2002445345d983de0e1421284d9065216fc0f8801308ca255c51180c1034e17ca2dfc4250c5e2a4a26cc1ef0a9616cc1608175034e284c1b5801312710dae0f7838506d512562328269092a060427381730bb21362176c277016101e613b8329084a07c423287ef0012227a026c38503de152c2d982c102ea01e41764013802601322a8c4650aa116361e181a90b7d0f1628f83c488930d04224432d86520cb22b2c341035215942f14085810a16322dfc5650b3109f61a181ab04fa18cc2f085cf0aea16541f0859701220202247c9ef0ffa1444485444988920c442d585b315660b041ee818102da123a224c3410b7e2b4206bc369096903560dc8155021d01ee06a80d700f505a6224816904b918c63fb86308c6715742d885cf04fa1502318c51111d5031606289d28c5f11940f8410b8852042a24ac465098612522e0c44f0b8118b603c835c8acf11942b3462b88e210940f8462995be09fc5624625870a2a1a09ac135025d124e2498ad086c318941b04535863a14d2312c1a70c49189e06080968c3b2a7c2298aac87530e0c1d482ba84a310ac128418586520612304c32915bd13ce16588cc86cb2664229898285870fbc10f420f841e07fa14dc4f3095d)))) (q (q (q (ReplayFast.packedGroup 6 0x129a0dac1b9036a073a070c0e104b5095e215846f06a613dc14d823d0716095a11ec2eb05ce07441b9823c847711bc11d437f854a10f4147436d816600921aac2790416075400180a90086094c1f842bf87fe101415f42c3880210241aa4177833a01ac04681770935006e209801a849712d4258824b05850dae208841709350d3e1a7845686cf0fd402480d286c3010412f428d87a60ce20e9c3290b1106b61a081ad051a110c24081d2847f03540c8817d02f61fa4264823e8193003c06485de86bf12a41b7434d8552094c050434b8012003440c40c98012003440c80c9027e13240a7815104ba00ac20a80b90006073c07f852e865f0a841e141b1859a0cba06ac1b101a9075e23a81d6867b0f9c17e81d0843304e429081ce82bf057c1378265043107fe12280ef01da07640ff40d786e6035a103c4250c31075e103817f82fa075c0bf423d88de08f412d838b069a0742126c3f50389075e0eb824d02610c9e22983871589059618e80ed01de05940e743258fd60a4e18e8292816b02d43f4431f859213ca188c0a309a6029a181c0b3042e017426980a2831706a40c5414b825e04b410081f702950bee1d285168137104c1d0809b0475052e0a581ce85c70e3c1dd401b803608ea117c22f00e1038607080708137104c1d0809b04790106059804085b70e7c11e40fd8af2026c07e402f88ea00bc0a0858a85a710241b6845705ed05b613c85a700ed02de05b816c844f089c168c203039d0aee234845880430c1c01042b9938e25740d789a88553089412381ce853f0e04562420f8272083c07442998bde0e9410583f2852713240e7820104590a4604783c285130024006880880b306ac02c428782c6162c1028209031a0936097824d03d509f6217850304860f9c0e8427381f62b9c040427184b6171c11d426984d6077c08741bb85420a0205bc1bb016d026e0dd809a828306ec0a0410d8376043212ec1bb0a6901360dd804c849f06ec29d423183760eda0bcc1bb02f108b60dd852c843706ec25b421983761342107c1bb0a2907fe0dd84ce83db06ec28641eb837608b2081c1bb020507460dd840c839f06ec139401b8376104400d83e70486096c1a5859c839b0b9415c41c9811e17420e3c3530a0506f623684b483771f2c00487f88367081c2b741a388a218720cfc2e1050d064e0f485c0831712f42254189889a071a0c1c2e5051105de0f2817182ca04920b6c46b0781035608c818b01aa03b208dc11b034905760ae89bb0c4a2a0a0aec15d15160e1c4de415d87060e044e040378aae00da0adc3d90465056610f84ae82ab080409840b788d6064c05b414982ee074407e414183ae174c2de8af8815f02bc5598ab9068206a419e83c2822b06cc0c6817a821f01bc03a83d3017904361e383e90819019e103840e80430084033410b83f62c1207ec4770479026e2d2809a81eb04b4074817b084203f2068c0d1075d03ce0db825e81a30eac1e4825e809f0284127817e8097012c068804e81b311dc0bd40d5882605ea065c1f309fd031e1ec80bc818b081405340c387ae02f205bc4a302f9010601383030082128204dc36907d9026618f849a812b0f1c19a83aa8077057401d4091801a002403d81a7026a04fc40c408d833a026a042c4cd00fb0f5c16f405584ee177201dc0a904a6055a00ec1e1033d000600e834300fa021402a8001054217f42c8832b0bc2163c2c98595064e0c9413e837f07060a4448c85970ae600342ff80090342068c01d808d002220b2046c32300061064086810f0222045c41687c9115210e40aa84bb04610006042807d000200240068091102d016e00880030832016a042c07d003a0d0c04282a10bfa164419585e10b1e164c2ca8327064a09f41bf8383052224642cb8573001a17fc0d081a3012a003c004803b126600440a081fe80fb00741a18055011a0a842fe8591065617842ca832504fa0df42cb8573001a17fc00481a305da02dc04c403b86be0d0c060803b00fa072417180c7019610dc2878270816f17f42ca85970b2624642c7829105422bec170803b100604cc4194099803a015404682a106561644192827d0bc20df42fe800d0686003c00485950b2e15cc2ff81a305da17f42ca85970b2624642c7829105422bec170803b1045023602a82ed00120034042801d0686000440b882f0a6e030409981e9116202342fd40858002003c004885c80ab00741a18095010a0a842fe85e1065616542cb8573001a17fc0d38009013100ee1a180c10a3a00ec03e815b018e015417d84368133187c2118876811b16ac2d685b311b2150c1608081011a05ca042c001003a021404bc00910e1025600e8343012a0a842fe85e10b2a165c2b9800f001217fc0d38852812b00740008085001e273a02ec2751581007602e82750fde0072048c009115e229416d813311610076004800d00f6206409f8537025a07a40a3801d10e901ee004800f10c1017602e8009001a01ec4848899113604cc04b405b83fe0264080805b048a06f203dc05d001e279c30789ea80bb0024007800d00ba09dc00182ed10b220443e3813f094a04b40a580ff005603a405c850680f3069c09a405d90da21642f2881080b710b400881510982179c06a4001800201ec006800f0012017402d8009001e003403d800105da0d0c04880b70356) (ReplayFast.packedGroup 6 0x10ac17e446b85f2001446943d583520efe09183d508fd0e1e0b0886b000a238a1a3c347001e002442a4347877e2752182c347070d01c618280710636124c2358497093611d4190894a893724ec004882688eb125c004883708ea20d224bc3f3117e00144144493904a002449b430580e20bee18282fb10450c160038009126101c60388305107a00244b5430580e210cc249849705ce0c14190449780e209d43f78968892701c4243c3f5118e001441f407180e2121c44680091461121e243845300e212540d78493110e00240898a28892b28bc004888a892710cc21080dd00e2123e238848d80120034406448780e209d43f7848590d200244ff447190fa0014476407180e210cc238847d090a22f424188b6890b00245408a7909071144190447d88fa225c006881e88fb0014004890288eb114c190c32115ad11c6038845307a10be6428800d100d0aee15d8895001a207215dc0050012240214ac321159101c60388275050e1fbc50642878012032443d4161801211d2038c43300e2058444a80c910f1058613a80090fde282a038c1ab06a20584143807108220372143c475063621aa038c07108e221aa038c2b5019206fc42780bb00e20a5415d82f910ee21cc17e828688eb0034064880a82c3001400488fd02c20c6c4d1416187be02cc00a813f02c22bb2238c01507bd0a56038829488670e24214c5df0712277a1dfc00710f90e1e1df89ca86a303040f783870be50c5e09f81a902690c0e0ef81c0852b0bf41794287859213a43d3417181da05c407741df88660a520e0c42908ee06442bb817b048a070413581df079603a40c88287027e043a0d2c19703490a561a984ed08560fc41cb811480e30d441ef830301660a5418b807088d7114c4ad43b988a2114c557430588a2114c4ca42fd87720b5c18282fd052d116653b818914e9045625f8477022a0aec19882230a6208da1f7c46508b10996131826484d3078c134426f87fe09ba107c26d041d0a2614483ee822b11c408a445b948211945214459884218520bbc42302ed0e3e0d580ac84b307441c7825907a60c42226c4010afd103e16989dc824f0d0409343f788a22a421d1c341068625ea1cec20b03aa085c29e839d01a500ee10581d50076123214fc29f07ed0de6228899085f7003c41442d588a222d2157c0f10bf10a6628f82c1074508ce2288aa6828b18040e740a58466137a014c1610051012609d81ce801708c4005402384ee0de4115400b871227d40058145073217bc1d282990416075424680490046029214cc0f107320b541d2820b03aa14642e6815684ab0e6417d80230919051620789b703ae26c4048895c80170514005840f134100d61a181a70bc61584157851f0aba00d20d6c1a90359002e0a2840f0016234c2268091118505161d2820b03aa12340a2829904aa1382226c1d711a1103e1c489df081e00041c4895e80ab10ac02a440f8712075c4eb4389801e0e220b0c16102590f460d3858684570b6c27b8473073e13b41a8822b07a2138c20784dc8897023c2ea44478ad62afa1dac3b5051d110e1f4823687e30d4c23784ed04e2096c1f884348227044c0914439887226da21ec5c9156611f41b14439801e268221bc1a902450c06147855d06820c02196c341065910ce2108429832203640ff856c83fb11bc0fe43818352069c4c2423b87020e1c4d740fb835217d407d4237895e181c25c410d885611bc257810d0475031e11b80c6883f09b40ab42ef85d20bba1f8c40107e10ee61e483b882ff11dc0bf429b860e16ea11ec42b08de08f414d43b9879e0962085c10b039d0886271822109b908ae11582210771106616f825e86f3109c1bc438d88e60e341dd440f86a608820fec42d09da0d4c0fe825a881b0e4c57d43f9911a113c44243f5801a002440243e192c620fc089897280e301dc1f0807087e70034004880287e30ffc1f282b3052d0a2e1ca828a87df0fbc005800510ad0fbe46d8007101d0fb6434883b10de000442743e183c215ea08bc1170232073a1ecc46709e2125a167c341059d0f5e22889128553068c30d861c83d705340a981eb055204ba0fec01503f90d7603a806f0a920a32196c2a306590b1e1a0828f0b620d720fac18f03e90a061d280a880370d4c00d419f858e0c8c12f819f04b508d62ae8033093e0a02018c4510061051611a814483bf07640ef80d8804304b401080508797104c0ed81e102f501060208002878304c457d81e906fa189a1d9c1a90ac10bbe17781d0874706a4249403985c200e21c1c1e30a990dde1bb8a47070e28ea1bbc383070a29120adc23702b50dc6228897486ab0d140d5808084e70304139434d93be108c53d433d88a229ca169c451023904060d383b280a72bec02984b3020105a60b4844681c3038403b428b87160742086c371021907f61e3854903f906ee15081bb07f20a2a132c265069908ce1e5823281330cdc04c429f87460d52137c37705a5086609e8218841f09bc107427d88a60a7a0fec01504f9013e0fe804e857f0afc19e420788ca081a16dc47305b50a26007828883470ad40d143b7883e116a19ec3c906790976264825c876706ac505416182c2144a1d7c33900ed0ea64b781a913350dce0d78a5084430fbc11042e7909a00244bd41b988560d4c14b41b3872e07420a0c1b30282)) (q (ReplayFast.packedGroup 6 0x7c4272814708760dac1be80f70646156c2d8831314aa00344834195835610dc54a411f8242108406e803500d604e4113819d011a044404d8467023e06c40e6411f88ce10840dc81a907f615640ca811f0376048a0dcc1b9040f084457441cd94fa0fec2ac8195023e299a01ac42101ba00d452c815b801a242201cc00d121900d60908421063a09440e7815b028a037401c8035036306c42b281c38012003440a41b18122265a01ac0350aca299a01ac94b14d200d44bd40398242108418e816b04a2073c0ad814501ba03c410a8359037e00e40b181a907aa16dc0dd834108921ea4194822a82c706e42e585550b3e261418f81cd125900e60d1816312f600e44a5890114ee29a41a181b082c706a40d183be82b7080c23685290a0213940e184df02b6058a08fc1a908920d0419184028137023408f819d0242108421283b709860cdc1ec81cf0a02081c161809a84b323bc002887e84af00a445080051219051618e812104a2086c0a240eb832e03aa0afc8ab000a2452075c25701d6057c09242578272086411381c2830723044a6892f03062542117c26b045e02f40f0807684a304e408f80ea83d712440788016835f07ac09641a58702116c0d7896c832725fc2aa8a3883070b34193417f826204e410081ce8047008c23541218242069207ec0fd02fe0df40c9416987fa1132047c08f030502be0d480af065e15c42d5859502d22b420c5c2a503150936060833e848f100416f4243801e296211fca9708a62a1211ec473046505a60ca81e902d100de01b8a3e84670b9422383b483fb07f448f41f783ee22d2115c2e51541088e45982a314e1007627d801d08c50386234833501c10886051824d062107f6227892483ef113c45c41df8596295a0e3c3cf067102161d28399010a029a0e2c2a1131d07065158009110906ee1198a9a83732a8c2288aaa83570fdc54241a3867a29820d0c2d5114d05b61a085b508fe120417a416986820b120b1c077078e05b20abc40d0831052615082a31149050623b820502c6162c0a4853d072e0c2209ac03f06d904561d081c508be133417b83fd049a1172086c23915f6133429182f6820f0984136815709e9040e1f385c5075504061748356819b07bc31340bb802e1242056c633051d026e155816881270db401e853c8117088c27e83ff0b7101f600585da80f70a3c2d8834306920722019c28f0aba00cc0dd406583ee04aa02cc075051a01ba01cc55512e100de2288a4880530b041e2402380120be2007c05d001d007e004887480370b2c193400f803e00a400780230035007e18d801b038210ca00dc00f006e007c00d893d00362564495802912b606ac05689548037006c00fc00f006e00a418d801f136227144d489c90572113c2c3401f801e10cc1d0845f0136071426680dd05d601f4188401b801e00dc21980290116006c026813f003e00e41fa848d0c4600341c7891e8073007c0148a4f133200e4558404d825a04bc123841f0b0500e60148433035600e4308847c807300a4143401f803600a4007843314fe28244bb8a2d14fa06bc1d98611018207bc56a81cb055a23f40a380930782007c01c40298462003a00dc00f003600a40648a7f12ee29f4539838f145900a62378353085610cc00a804d038e115c128824304de0aca007c00f130600a402c80f108660c0c032406d801200344094029828200a4032c065001e28fc036805880e30f5c488406d8866003c004800d0bca204a032c00f14c10166007831b142d008e215835309da0194011842706a613b425f838b047a06e4205805880cb0e5408a4059854e0a2a01bc42b06a611bc276825704b60e5412f82970816040a014c00f1305006e1cf847304ea10bc00a8569003613dc16d8221020e08aa013c3830fbd003e0078433056a009c0ef8477047e0702013c433001e00660c884a6801f009c00784ed06fa0064002800911f9009e15a800f03fa0bf4219813f0051006644882131169003e13a800f0032126c01387ef0925009e24b80271296120c4a34027801217944104019801e09d4013805900ca25ac24a89ab01821fbc43e801908e21214301803706c5019602c800f04ea01943f7806d08a225d450381010c2101b6036896906420b9a036c1010529019602c88fd000a224202cc00f0012032402c883d090a12540328451110901960068009101a04fc21e4059819200241a5806508a221cc09f884700b204d2032c34b00ca179418b82e680cb0324004887912d206ac14a4027853e009a020c8ff08aa23e2007c275068e003c3f78304801f003c1c489e30532103a007c00f00120324429886505320b4c42f4027856a01c4215846f06a60104032849704b602ec01384ed07e209c41d684210372100408684450199019602082b500e210ac237835304b607f4276833304b20fc41388435084206e420083e9021a12e422283b101da019403683db00e20d4c237842b09da096c15a8259086a0fa425c81a10346121c23e807b08e20d44235425980e207f4013848708fa0e1c229807b07a211c203dc1fd070e121c1e8848c80830bec03d8259068e0a24038842b08de0d4c15a80bb09da009c21c83ad07d212e40d0804084b32794003889680830d444bb402788de0d4c12d833109da0ad413a80b3072e096417e8041004e0c2c0dc42fd86a6) (ReplayFast.packedGroup 6 0x2a600c82a90159023e00b8ae3008e006423c80a9024203c421881f1011d02a600b8019019e02b200bc31d008e06040cb801701ba041c54a814701f6015200bc047003203c406e80170922023e154848f07aa058a045c19b01ce161203cc0f70912156a02ccafb047213340db83fd05ed011e00c80f1011601e404780bf0842011c02c815301d6053406f821a80b3108416e812d026204fc106824506be043a023c08b01e2006404780bf082a000c2108413082201e405a8263023e011c02180590a7a02a405083cd024a087c1d3815708120b0c11b412587fe0f94221411f8116023c0788019017e02d421080790262016613184130822047c0ee81db00ea01641ff836902b1047e209841106be092c2638058816b02d408940bf80f22b8c07680ef063a02fc08782690436086409881ff06f61f7a05fc31d01da02fc089408f8116065c0cd821b011e039c096408f832e022c0cd821b030203c400c8079023e023c06e806c81830724225883c811f00b409880dd03d203042e4828f023a2ae42d882c102e6023c01d83290326152c4d6411f832e066c089c21b020f05fc09640f9843609440aa81ce8117022c20a82ae81d709ac1068537021e12a40ed836e81bf04f42f840d781ae0162045c0190116033e0f582a8818f052415084530445030600681fc811700640458ae3018207ac03640c181e20064045807901da02b405fc26303ca078c0ec807500b20ffc1b4821f087d02b6076811102ca0804103408b803206740cb81eb015a1044209842101ce0aa42e48ab3025a04bc0a383e3011502b60f58019055202b2057c339017a122a036c06d08fa061401140ad83d603740ad804187e60104036408b8116092a04dc84b0602266a04cc55d0b62150404c83c3133901e60ce808d00d6108c23283ef00f102660e2897e811f25bc444893f093228dc15185ce810309b4135819b028617c203cc17102ee079410e4071800a224a014c2410fd100660148231003100de00688c080630ea40d38372803300a400c8029001e00c401b8a27001221fa01bc0290062003c01b83f70052003c12183d10012210201bc0290062003c5298009113100c60188421005211cc038808100f200dc04782c90381023e0048033110501e60148473013204fc29b812d00f207a40a38379011d026604c8451013502660398009006610841e88844810301c4040800911010206040813f00f2260a047c11d06322ba2040c06d00e328b40d1806787a225da018c02900ce00c406e800f02b5019e014800f14b200c60188081145a00c601480f100ce01c401880dd028a02bc1f9407180ce00a407880310052037413c8529011e06a40068071077d023e006891480cf00a4078806700630e3414f80dd063a02f423980e103da03ac09c803101d9019e0a28949034600a411e8a608053019c0148a2d010b0024443408391e223d4150832b1189020606e848c80ff010402ac00d11dd0106172806904f6023a01dc07b001220f2014c029008200ec01481c28077299c014c0290076015402e834b027e0e7403c8009108e183c41c407385920b2c48f405580e6037409f842100a901ce03982bb0352224400288fb08a2044c47c8421077d01ce13a852900e604fc02ac12d028e015403c837080e7224400288fb11f2114408981a7118d015608e851f01e201fc574403b805201740ba8977034e1844014807312ee03c40d38561053a01e40838055034e15842d8829d01e20aec24b834506aa0c54060837d0076008a02ac13904ea10ac02a80cf0102099c07381cf021e079c04181db067606f203fc55307c101ce014807300fe0174042839d138600040048842810b01cc036807f92e2297c44781a7077a2acc0d185c880e7108406e84270242108401a801300aa0c7412881cf040604c40a382530502125c24382bb0046069c1a28272806b01b447b8005111d00a60148a59012225f2014c029006a010609f8079130d00d601481c314ce00a601a802908ce108c099808d033a0c74088807f008202640398983001a232c07c88cc80e7037c087820b010901062338133033a0234088807f02da25d421184510aaa25da018c269024900a601a816b01e201cc1ac81bf008202b415a8029034e0d0c30882d900621e94150827f0b2100a6018802901f2264a056c091015a00a44cb40ad931a15944c0404182d603c40df83a3015a0ad405f81a70c220b6406387a5008229dc22c8a75056e06b2020c451059a010448040bf92f625cc4bc81a906e20622056c11f015a17a405f40ad92f615944b84073806a062c03980310542003407c8195132100c601881a7015a18440068451123900c64c4898b08a20ca41788031050a0d6a0cac1a706561844490407388da25dc0d38611067a2b3c23f85970ae616bc0c08072831705b40bac091001221220b6c5f712e2068c1e8411f92e617a452f40f98542114408f82fe818f29bc5368a6b035211440b640bf94ca298c0c5888e815f0b941ad809b801a247a040c46d0406140404d407f834e03e42ad8559053a16c42b980738686020403f8541062a05d405f808306460df40f4807309c602a40634029865e02bc2cc84130051047e018830f04250296006890481370294272403588420374090803508ce01ac046819d013604e4113811102ca047c0ca85210262))) (q (q (ReplayFast.packedGroup 6 0x10e00b8386808304fc01d804c807f005c0eb8231007e00241f6403f802e282201eca05007301ec4b1402f808204fc01d8584800b22540028900804b01c447f402180060034472401d80de05ca001c433000602cc09f82f3003a0b5c20283cf0915000e05980030042085c0518afb0492136a010c0030736008404f80d30261008601080390259008629e800302520db414d82f280070954248800301660d8401282bf005e14f4010803f02dd00be02184b30261000e05983df00060e8403380258146011457d400381660f7c0018333066200bc01e8025007304fc219402f8866000c1988333016605a40e8813f003b0db418382f28007000c017801d00c2014a017c0b3027e2bb401c82f305c6170a001c00301660814062802f0a7a0fac09884910086034a017c0b3005e0814062853d07d60e9c1e383c909f6118c17981e1031e04ec0e782650411000e23b80b3009e09e400180490281007623184fb03c209e40018061003a2c34112809280a70074059846304c20894029404983ea162c102818d0092024a003c007049902660038232812b001c0934033800e00ca048c007058d023e003837e811b001c3044089800e2afa034c00700d1020e0038ace8103001c2e5403b832200ea03dc00700f501be0038acc80db001c08e4053814e1354050402780da00540298433084610441ae80150706009c044834e80db10cc210806d000e0a3c2ae80c9128225144148929054a173a029c06d063610cc06489411296014c414406d8192250a029c0070842014c148405f800e0a3a029c2a3054a2512028c05f1291002e06e8432800f020c028806f000e002a008c2df00d9001e003843301020142005c007086601440418079023209ac118800b080e102405e8197011a0eba005c0510106002c12f8afb07220b7a005c08304ee000c003800b00a2020c00a801080971fac03c40118bd60432005c00708660144041807904c602ac0a8801101ba075402981010095001e00580071411002e004800a810b03fc074407d8992032c06a810a800f002c003801700fa020e0058009034501fe487800f1235002e0fb843300fe002c040c079023204fc297407f8342002c03f806f00f206640088015046209ac0868391045e065c19c8375021d01fe24881a080f3132403c400b834221d400b800a80f308b40fc82d080ef005c214406f8bde082c0ea8367050101b611c853f04bd007e00f8a0880d72694000896480cf02cc1d0822080c302cc070403d807a01840d980a280bf0024418404181ba108404040398826037200cc2cd03bd005e00b80190aee064406c8179007600e200cc019145a021400cc01900820146028800903ed0106078801704f2006402f842100820f44243405f81ba15542434055801e045200bc037002d010609f8537000602040968583026a010200bc01700aa28b202ec18101ce036a02ac0170032019c028c5ed14e5011e1728a58802f00dc00b813f008e0064078805101ba005a023c017027e04cc02080b305e6017c023807700de0dd40e3404781ce065c0d740178386005c01bc191007605e401b841302fa05ec01cc1f3021e076c0144037832200ec01b4017802e017400c80f1007204fc020804700a31084052404781ba00e61fa8091091d005e00b8191007200ee571813f082603d201cc017032205e401c841302fa07ec0f9810f0796083c0e74039802e064401bc17900630c7402a8028802f011c00c80f1006e005c21080a901e200c200bc0dd006e015418e8047003200ec014819d002e08fc0ae808f08c200e2014c029021d005e18e80370032005c02a821b02620834124803b008e01ac1ab805105c20aa403c80c080d7101c20480ae80ab065c13480ec807700dc02380190b0a01ac01d805480d70234134819d00fe1fa40618238807701b401d83f914960cb45264037802e00dc09f836d00be1054096803f0005017e09f80b300be0c74285824e806f011c00c80f1006e00c62118421020a0d640df808300d60254063836506560d0c018879c812b123c03cc11d07a20a6404d898503a6267201bc03702b501ae11f808f07a2096201bc019002e01e401b804701e2025423d806b011a0674088817103ca078c30980750646027414781230b6202640d28541063e09f204ac019002e01e401b831d008e044c0cb80ed0222078c03a8323012a0276063859106c9025614781230b620264018854103a60e044b64079863a048407c4037863a005c023801901e209dc0898197024203b4218811103c6107403a806f08f20c8c19b83d305de2bec1be809d0262051c03c4017803203c400b8421012a00dc054c13f014b02042c2408380aa01b40068082812b00dc020c13f06da0bcc14d812c806f011c00c8037008208fc004809510fd010601b8017008e108400c848f012a031c2c68040812b047414c82ba806f00dc02ac08f01220152047c00d119100de023803680db02442b2800d119d00de24785650575005e00c80f1002e00dc57180bb00d901fe0b380770b4a025420083e701e500de00b8047003206040ce81eb006e08fc0ae811d0c120b0454c83dd146d00de00c80dd006d01061dc815e806f0aa40204017811e005c5718047003207ac11f80a5023a095c03f8036811f005c04781eb01da03bc00c80f101520794309841b0bf1) (ReplayFast.packedGroup 5 0x3e219801f032e060401b81e900390036299808904760ddc4d940098866007c004825d04f202c40078413001a032452c4009803e10cc1308263029e002400b8028801310cc00f8263029e005c00f814f025a10cc0728433003e098c0a7807904f202c409882450212105c004800d81320142004c00f0012060c0238909137e006c54b400b85b2242444e801900ae1882004c0810b3e003c18680690032235415e807e800f01b416081730a6628cc440808f1479000600080071412002c0008007001a0024405400b801608c40008007005e0c12005c0011436001e005800705da0142003c433005a0154003400b915a00245334001804210cc03e80c9001601b41608001092204fc01f805d1459000618684330192002c210831b0066104400080ab0846104c086837d07360e4c292801108120b0c11b8a59012a29f2005c433064a09dc058830d08660004005831b0096004a010c305004a00e40128a130042075c512803d084218ac0048879012205e4427403d807a01ec4b3403d80420a8402f8235065202dc51140218042009401e8a00804b038c0124021808610cc071802500820084035404380f625a2020c43301c6009401cc039140500f603d8960805f000c0174017802e041a01bc22d086500ce1338000804b28240b08429001e00dc004800307d9005e09e8064800f001c000801700020374016831b0025005e06e800f005a04341be807d00da0ac4011848f08fa03342434013821a040c12f80d10792091a003c04b0003000400382310636005a003c02500260004055803d000e25040078026800f000403e8013004a00cc01e84230156010400789b5000e289a020c00100260094020831b13690106000807d0026009401980410636289a020c42306362a2452e813714b500ce18d8a56804b004c5398033046200f400080ab00260144211807d145a0a0c4db8007892200fc09f805908fa0094243837d09d207bc003403f810a04b201ec00100fa022a019c013000201f40718033145a29cc533834d136e04dc53f40338506005e0008079023209ac0558423032e03a409f8059021e0e440438339045d004e0648001802e004c01e8033007e26945078017001a239401d89690002280201fc041006600f400b842314460a8402f8235065200fc017800d11cd0106019803d002e108c51184211432269c020803f143901061c2808c806700f400b8421012e004c01e80171426104c150805f006615740cf8234807b005c50389a30846288c2098083030e00f41188a0d01fa27fc0f785c106fa00bc11c84cd07760b7a01ec013002e00f4501401380861044009803f0081)) (q (ReplayFast.packedGroup 3 0x12004c433003e03540bc8029001e07cc0be4005803e10cc0088005084606641494005803e10cc0088325001200340088013003e0c6c0138433003e13240318001042a017c2ae801500d2002c0398a67059e001200ac0c9008d004e009801f064a10ca009c01f085a10cc18d811b0992104c009813d036a0d7c06b8074802710cc00f80e90232052a008c01f08660034004801104d604643f5810f0822009c1c181db002a04240a3805f090e032401181cb008e1102008c01f001a1fa40148229006d003e219841300610036219801f0322016c21981910012065c00f80790992066c0e7814f0636000400780170019) (ReplayFast.packedGroup 2 0x38900ee00140018001006900160018433003e1324000813f00760c6c282805b005602e40048181032e073c0a7812b03d2001a001c433003e1324002813f000600ec02d802b017200240cb80790b090026219813f003e03a42528116800b007c006800900b6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17696 : (runProg 6 (evenMask 217) (s17696,get4 s17696 0) p17696).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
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
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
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
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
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
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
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
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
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
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h50 h51 h55 h57 h68 h69 h73 h74 h75 h85 h98 h117 h118 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s17696 := ⟨⟨⟨⟨⟨⟨(R u65 Z27 65),(R (R Z6698 u55 55) u119 119),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 Z1506 85),Z7579,(R u85 Z1506 85),(R u85 Z1506 85)⟩,(R u112 Z2474 112),Z3876⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z6831 u68 68),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z7768 u98 98),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,Z2962,Z4973⟩,⟨⟨Z969,(R Z6999 u98 98),Z969,Z969⟩,(R u112 Z2064 112),Z3250,Z5195⟩,⟨⟨Z1307,(R Z7371 u75 75),Z1307,Z1307⟩,Z2312,Z3614,Z5470⟩⟩,⟨⟨⟨Z289,(R (R Z6732 u68 68) u75 75),Z289,Z289⟩,⟨(R u32 Z1534 32),(R Z7626 u118 118),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u113 Z2552 113),Z4868⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R Z6854 u68 68),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1821,(R (R Z7812 u55 55) u119 119),Z1821,Z1821⟩,Z2999,Z4999⟩,⟨⟨Z1030,(R Z7028 u118 118),Z1030,Z1030⟩,(R Z2135 u73 73),Z3331,Z5270⟩,⟨⟨Z1360,(R (R Z7407 u55 55) u119 119),Z1360,Z1360⟩,Z2339,Z3666,Z5669⟩⟩,⟨⟨⟨Z333,(R (R Z6770 u68 68) u75 75),Z333,Z333⟩,⟨(R u32 Z1579 32),Z7709,(R u32 Z1579 32),(R u32 Z1579 32)⟩,Z2671,Z4931⟩,⟨⟨Z735,Z6892,Z735,Z735⟩,(R (R Z1920 u69 69) u117 117),Z3075,Z5029⟩,⟨⟨(R u85 Z1129 85),(R Z7128 u98 98),(R u85 Z1129 85),(R u85 Z1129 85)⟩,Z2203,Z3443,Z5346⟩,⟨⟨(R Z1411 u75 75),Z7460,(R Z1411 u75 75),(R Z1411 u75 75)⟩,(R u48 Z2362 48),Z3760,(R Z5958 u68 68)⟩⟩,⟨⟨⟨Z383,(R (R (R Z6802 u55 55) u68 68) u119 119),Z383,Z383⟩,⟨(R u96 Z1643 96),(R (R (R Z7744 u55 55) u98 98) u119 119),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R Z2891 u119 119),Z4947⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6958,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z1977,(R Z3155 u117 117),Z5075⟩,⟨⟨(R u96 Z1235 96),(R Z7321 u75 75),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u48 Z2243 48),Z3510,Z5373⟩,⟨⟨(R u96 Z1451 96),(R Z7528 u98 98),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2407 48),Z3842,Z6344⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),(R Z6717 u68 68),(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨Z1511,(R (R (R Z7593 u55 55) u98 98) u119 119),Z1511,Z1511⟩,(R u112 Z2481 112),Z3884⟩,⟨⟨(R (R Z616 u68 68) u75 75),(R Z6836 u68 68),(R (R Z616 u68 68) u75 75),(R (R Z616 u68 68) u75 75)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z7778 u55 55) u119 119),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z2976,Z4978⟩,⟨⟨(R Z984 u81 81),(R (R Z7005 u55 55) u119 119),(R Z984 u81 81),(R Z984 u81 81)⟩,(R u112 Z2073 112),(R u48 (R u32 Z3274 32) 48),Z5199⟩,⟨⟨(R Z1333 u10 10),(R (R Z7383 u75 75) u118 118),(R Z1333 u10 10),(R Z1333 u10 10)⟩,Z2318,Z3618,Z5544⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z6738 u68 68) u98 98),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1548 96),(R Z7691 u98 98),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u113 Z2605 113),Z4911⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R Z6860 u68 68),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1852,(R (R (R Z7843 u55 55) u118 118) u119 119),Z1852,Z1852⟩,Z3018,Z5004⟩,⟨⟨(R u85 Z1070 85),(R (R Z7058 u75 75) u98 98),(R u85 Z1070 85),(R u85 Z1070 85)⟩,Z2144,Z3341,Z5275⟩,⟨⟨Z1375,(R (R Z7419 u55 55) u119 119),Z1375,Z1375⟩,Z2343,Z3697,Z5681⟩⟩,⟨⟨⟨Z346,(R (R (R (R Z6775 u55 55) u68 68) u75 75) u119 119),Z346,Z346⟩,⟨(R u96 Z1601 96),(R (R (R Z7723 u55 55) u118 118) u119 119),(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2678,Z4935⟩,⟨⟨Z742,(R Z6923 u75 75),Z742,Z742⟩,Z1930,Z3103,Z5034⟩,⟨⟨(R (R Z1172 u21 21) u55 55),(R (R (R Z7133 u55 55) u98 98) u119 119),(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,Z2209,Z3449,Z5353⟩,⟨⟨(R u32 Z1419 32),(R (R Z7485 u55 55) u119 119),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2376 112),Z3767,(R Z5998 u68 68)⟩⟩,⟨⟨⟨(R u74 Z497 74),(R Z6807 u68 68),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1647 96),(R Z7752 u98 98),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u113 Z2927 113),Z4951⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z6969,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,Z2007,Z3163,Z5082⟩,⟨⟨(R u96 Z1245 96),(R (R (R Z7328 u55 55) u75 75) u119 119),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u112 Z2269 112),Z3530,Z5377⟩,⟨⟨Z1466,Z7533,Z1466,Z1466⟩,(R u112 Z2430 112),Z3858,Z6370⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),(R Z6722 u68 68),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u32 Z1520 32),(R Z7600 u118 118),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u113 Z2506 113),Z4072⟩,⟨⟨Z634,(R (R (R (R Z6844 u55 55) u68 68) u98 98) u119 119),Z634,Z634⟩,⟨Z1798,(R (R (R Z7787 u55 55) u118 118) u119 119),Z1798,Z1798⟩,Z2988,Z4985⟩,⟨⟨Z989,(R Z7011 u118 118),Z989,Z989⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),(R u112 (R u96 Z3300 96) 112),Z5203⟩,⟨⟨(R u74 Z1341 74),(R (R (R (R Z7388 u55 55) u75 75) u118 118) u119 119),(R u74 Z1341 74),(R u74 Z1341 74)⟩,Z2329,Z3644,Z5588⟩⟩,⟨⟨⟨Z309,(R (R (R Z6744 u55 55) u68 68) u119 119),Z309,Z309⟩,⟨(R u96 Z1558 96),(R Z7696 u98 98),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R Z2626 u119 119),Z4923⟩,⟨⟨(R Z697 u10 10),(R Z6871 u68 68),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R Z1869 u68 68),(R (R Z7851 u55 55) u119 119),(R Z1869 u68 68),(R Z1869 u68 68)⟩,Z3047,Z5014⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R Z7085 u98 98),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,(R u74 Z2166 74),Z3424,Z5328⟩,⟨⟨Z1388,(R (R Z7440 u55 55) u119 119),Z1388,Z1388⟩,Z2347,Z3704,Z5711⟩⟩,⟨⟨⟨(R Z350 u69 69),(R (R Z6783 u68 68) u98 98),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1605 96),Z7730,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u49 Z2687 49),Z4939⟩,⟨⟨(R Z773 u75 75),Z6935,(R Z773 u75 75),(R Z773 u75 75)⟩,Z1950,Z3109,Z5044⟩,⟨⟨(R u85 Z1186 85),Z7144,(R u85 Z1186 85),(R u85 Z1186 85)⟩,Z2226,Z3455,Z5358⟩,⟨⟨(R u32 Z1426 32),(R (R Z7497 u55 55) u119 119),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2386 112),Z3774,(R Z6026 u68 68)⟩⟩,⟨⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R Z6812 u68 68),(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1654 96),(R Z7758 u98 98),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u113 Z2934 113),Z4960⟩,⟨⟨Z936,Z6986,Z936,Z936⟩,Z2025,Z3191,Z5128⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z7354 u75 75) u98 98),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R u112 Z2279 112),Z3555,Z5394⟩,⟨⟨Z1489,Z7537,Z1489,Z1489⟩,(R u112 Z2434 112),Z3866,Z6399⟩⟩⟩,⟨⟨⟨⟨(R u2 Z152 2),(R (R (R Z6727 u55 55) u68 68) u119 119),(R u2 Z152 2),(R u2 Z152 2)⟩,⟨(R u32 Z1530 32),Z7612,(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u113 Z2513 113),Z4100⟩,⟨⟨Z647,(R Z6848 u68 68),Z647,Z647⟩,⟨Z1814,Z7794,Z1814,Z1814⟩,Z2995,Z4994⟩,⟨⟨Z1017,(R (R Z7018 u55 55) u119 119),Z1017,Z1017⟩,Z2130,Z3320,Z5237⟩,⟨⟨Z1348,(R (R (R Z7394 u55 55) u75 75) u119 119),Z1348,Z1348⟩,Z2335,Z3651,Z5653⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),(R (R Z6764 u68 68) u75 75),(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1572,Z7704,Z1572,Z1572⟩,(R (R Z2652 u50 50) u51 51),Z4927⟩,⟨⟨(R u74 Z714 74),(R (R (R Z6880 u55 55) u68 68) u119 119),(R u74 Z714 74),(R u74 Z714 74)⟩,(R (R Z1894 u5 5) u33 33),Z3051,Z5018⟩,⟨⟨(R u85 Z1122 85),(R (R Z7103 u55 55) u119 119),(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R Z2183 u98 98),Z3430,Z5340⟩,⟨⟨Z1404,(R Z7451 u98 98),Z1404,Z1404⟩,(R u48 Z2352 48),Z3733,Z5771⟩⟩,⟨⟨⟨Z359,(R Z6797 u68 68),Z359,Z359⟩,⟨Z1624,(R (R (R Z7737 u55 55) u98 98) u119 119),Z1624,Z1624⟩,Z2754,Z4943⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6948,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R (R Z1973 u98 98) u118 118),(R Z3130 u57 57),Z5057⟩,⟨⟨(R u32 Z1206 32),(R (R Z7168 u55 55) u119 119),(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R Z2239 u75 75),Z3503,Z5365⟩,⟨⟨(R u96 Z1444 96),(R Z7522 u98 98),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2390 112),Z3823,(R Z6064 u98 98)⟩⟩,⟨⟨⟨Z531,(R Z6816 u68 68),Z531,Z531⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7762 u98 98) u118 118),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2942,Z4969⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z6995 u98 98),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,(R Z2029 u119 119),Z3211,Z5154⟩,⟨⟨(R (R Z1301 u73 73) u81 81),(R (R Z7359 u75 75) u98 98),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,(R u112 Z2286 112),Z3564,Z5416⟩,⟨⟨(R u85 Z1501 85),(R Z7560 u118 118),(R u85 Z1501 85),(R u85 Z1501 85)⟩,(R u48 Z2463 48),Z3871,(R (R (R Z6554 u55 55) u98 98) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R Z6713 u68 68),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81)⟩,⟨(R u85 Z1507 85),(R Z7588 u98 98),(R u85 Z1507 85),(R u85 Z1507 85)⟩,(R u112 Z2475 112),Z3877⟩,⟨⟨Z565,(R Z6833 u68 68),Z565,Z565⟩,⟨Z1765,Z7769,Z1765,Z1765⟩,Z2965,Z4974⟩,⟨⟨Z970,(R Z7000 u98 98),Z970,Z970⟩,(R u112 Z2065 112),(R Z3261 u119 119),Z5196⟩,⟨⟨Z1311,(R (R (R Z7373 u55 55) u75 75) u119 119),Z1311,Z1311⟩,Z2313,Z3615,Z5511⟩⟩,⟨⟨⟨Z293,(R Z6734 u68 68),Z293,Z293⟩,⟨(R u32 Z1535 32),(R (R Z7627 u55 55) u119 119),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u113 Z2557 113),Z4904⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R Z6855 u68 68),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1822,(R (R Z7813 u55 55) u119 119),Z1822,Z1822⟩,Z3005,Z5000⟩,⟨⟨(R Z1036 u68 68),(R (R Z7032 u55 55) u119 119),(R Z1036 u68 68),(R Z1036 u68 68)⟩,Z2136,Z3333,Z5271⟩,⟨⟨Z1363,(R Z7413 u98 98),Z1363,Z1363⟩,Z2340,Z3671,Z5671⟩⟩,⟨⟨⟨Z343,(R (R Z6771 u68 68) u75 75),Z343,Z343⟩,⟨(R u32 Z1581 32),Z7710,(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z2673,Z4932⟩,⟨⟨Z736,(R Z6917 u75 75),Z736,Z736⟩,(R (R Z1922 u69 69) u117 117),Z3080,Z5030⟩,⟨⟨Z1138,(R Z7130 u98 98),Z1138,Z1138⟩,Z2204,Z3445,Z5347⟩,⟨⟨(R Z1412 u75 75),(R (R Z7464 u55 55) u119 119),(R Z1412 u75 75),(R Z1412 u75 75)⟩,(R u48 Z2363 48),Z3762,(R Z5974 u68 68)⟩⟩,⟨⟨⟨(R Z400 u68 68),(R Z6803 u68 68),(R Z400 u68 68),(R Z400 u68 68)⟩,⟨(R u96 Z1644 96),(R Z7745 u98 98),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R Z2892 u118 118),Z4948⟩,⟨⟨Z883,(R Z6961 u98 98),Z883,Z883⟩,Z1984,(R Z3156 u117 117),Z5076⟩,⟨⟨(R u96 Z1236 96),(R (R Z7322 u75 75) u98 98),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u48 Z2248 48),Z3514,Z5374⟩,⟨⟨(R u96 Z1456 96),(R Z7529 u98 98),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u48 Z2409 48),Z3852,(R Z6362 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),(R Z6718 u68 68),(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨(R u85 Z1512 85),(R Z7595 u98 98),(R u85 Z1512 85),(R u85 Z1512 85)⟩,(R u112 Z2482 112),Z4056⟩,⟨⟨Z618,(R Z6837 u68 68),Z618,Z618⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z7781,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z2978,Z4979⟩,⟨⟨(R Z985 u81 81),Z7006,(R Z985 u81 81),(R Z985 u81 81)⟩,(R u112 Z2074 112),(R u48 (R u32 Z3280 32) 48),Z5200⟩,⟨⟨Z1335,(R Z7385 u75 75),Z1335,Z1335⟩,Z2326,Z3632,Z5545⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z6739 u68 68),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1549 96),(R (R Z7692 u98 98) u118 118),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u113 Z2615 113),Z4913⟩,⟨⟨Z671,(R Z6861 u68 68),Z671,Z671⟩,⟨(R (R Z1866 u68 68) u98 98),(R (R (R Z7844 u55 55) u118 118) u119 119),(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,(R (R Z3023 u51 51) u57 57),Z5006⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R (R (R Z7064 u55 55) u75 75) u119 119),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,(R Z2158 u10 10),Z3385,Z5317⟩,⟨⟨Z1376,(R Z7434 u98 98),Z1376,Z1376⟩,Z2344,Z3699,Z5687⟩⟩,⟨⟨⟨(R Z347 u69 69),(R (R Z6776 u68 68) u75 75),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u96 Z1602 96),(R (R Z7727 u55 55) u119 119),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2679,Z4936⟩,⟨⟨Z766,(R Z6926 u75 75),Z766,Z766⟩,Z1931,Z3104,Z5035⟩,⟨⟨(R u85 Z1175 85),(R Z7135 u98 98),(R u85 Z1175 85),(R u85 Z1175 85)⟩,Z2217,Z3451,Z5355⟩,⟨⟨(R u32 Z1420 32),(R Z7491 u98 98),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2377 112),Z3769,(R (R (R Z6014 u55 55) u68 68) u119 119)⟩⟩,⟨⟨⟨(R u74 Z498 74),(R (R Z6808 u68 68) u98 98),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1648 96),(R (R Z7754 u98 98) u118 118),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u113 Z2928 113),Z4952⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z6970,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,Z2014,Z3175,Z5085⟩,⟨⟨Z1254,(R (R Z7343 u75 75) u98 98),Z1254,Z1254⟩,(R u112 Z2273 112),Z3531,Z5379⟩,⟨⟨Z1472,(R Z7534 u118 118),Z1472,Z1472⟩,(R u112 Z2431 112),Z3859,Z6372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),(R Z6723 u68 68),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u32 Z1521 32),(R (R Z7601 u55 55) u119 119),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u113 Z2508 113),Z4076⟩,⟨⟨(R (R Z639 u5 5) u9 9),(R (R Z6845 u68 68) u98 98),(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1800,(R (R Z7791 u55 55) u119 119),Z1800,Z1800⟩,Z2989,Z4991⟩,⟨⟨Z999,(R (R Z7012 u55 55) u119 119),Z999,Z999⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),(R u112 (R u96 Z3306 96) 112),Z5205⟩,⟨⟨Z1342,(R (R Z7390 u75 75) u118 118),Z1342,Z1342⟩,Z2330,Z3645,Z5610⟩⟩,⟨⟨⟨Z310,(R Z6745 u68 68),Z310,Z310⟩,⟨(R u96 Z1559 96),Z7697,(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2628,Z4924⟩,⟨⟨(R u74 Z702 74),(R Z6873 u68 68),(R u74 Z702 74),(R u74 Z702 74)⟩,(R (R Z1870 u68 68) u98 98),Z3048,Z5015⟩,⟨⟨Z1095,Z7087,Z1095,Z1095⟩,(R u74 Z2169 74),Z3425,Z5330⟩,⟨⟨Z1390,Z7443,Z1390,Z1390⟩,Z2348,Z3706,Z5712⟩⟩,⟨⟨⟨(R Z352 u69 69),(R Z6793 u68 68),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u96 Z1606 96),(R Z7733 u98 98),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u49 Z2698 49),Z4940⟩,⟨⟨(R Z775 u75 75),(R Z6936 u98 98),(R Z775 u75 75),(R Z775 u75 75)⟩,Z1954,Z3115,Z5046⟩,⟨⟨(R u85 Z1188 85),(R (R Z7148 u55 55) u119 119),(R u85 Z1188 85),(R u85 Z1188 85)⟩,Z2229,Z3456,Z5360⟩,⟨⟨(R u32 Z1431 32),Z7499,(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2387 112),Z3793,Z6046⟩⟩,⟨⟨⟨(R u74 (R Z508 u73 73) 74),(R (R Z6813 u68 68) u118 118),(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1658 96),(R (R (R (R Z7759 u55 55) u98 98) u118 118) u119 119),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u113 Z2936 113),Z4966⟩,⟨⟨(R (R Z957 u3 3) u17 17),(R (R Z6988 u55 55) u119 119),(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,(R Z2026 u119 119),Z3207,Z5132⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z7356 u75 75) u98 98),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R u112 Z2280 112),Z3559,Z5397⟩,⟨⟨(R u85 Z1497 85),(R (R Z7542 u55 55) u119 119),(R u85 Z1497 85),(R u85 Z1497 85)⟩,(R u112 Z2435 112),Z3868,Z6400⟩⟩⟩,⟨⟨⟨⟨(R u2 Z153 2),(R Z6728 u68 68),(R u2 Z153 2),(R u2 Z153 2)⟩,⟨(R u32 Z1531 32),(R (R Z7614 u55 55) u119 119),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u113 Z2518 113),Z4192⟩,⟨⟨Z648,(R (R Z6851 u68 68) u118 118),Z648,Z648⟩,⟨Z1815,(R (R Z7799 u55 55) u119 119),Z1815,Z1815⟩,Z2996,Z4995⟩,⟨⟨Z1019,Z7021,Z1019,Z1019⟩,(R Z2131 u73 73),Z3322,Z5258⟩,⟨⟨(R u74 Z1350 74),(R Z7395 u75 75),(R u74 Z1350 74),(R u74 Z1350 74)⟩,Z2336,Z3661,Z5665⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R (R Z6766 u68 68) u75 75),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1573 32),Z7705,(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2663,Z4928⟩,⟨⟨(R u74 Z715 74),(R Z6882 u68 68),(R u74 Z715 74),(R u74 Z715 74)⟩,(R (R Z1896 u5 5) u33 33),Z3052,Z5019⟩,⟨⟨(R u85 Z1124 85),(R Z7118 u98 98),(R u85 Z1124 85),(R u85 Z1124 85)⟩,Z2189,Z3433,Z5342⟩,⟨⟨(R Z1407 u75 75),Z7453,(R Z1407 u75 75),(R Z1407 u75 75)⟩,(R u48 Z2359 48),Z3756,Z5776⟩⟩,⟨⟨⟨Z360,(R Z6798 u68 68),Z360,Z360⟩,⟨(R u32 Z1632 32),(R Z7738 u98 98),(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R Z2759 u50 50),Z4944⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6949 u98 98),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R Z1974 u118 118),Z3147,Z5063⟩,⟨⟨(R u32 Z1209 32),(R (R Z7169 u55 55) u119 119),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R Z2240 u75 75),Z3505,Z5366⟩,⟨⟨(R u96 Z1445 96),(R Z7524 u98 98),(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2401,Z3826,Z6094⟩⟩,⟨⟨⟨(R (R Z533 u3 3) u9 9),(R Z6817 u68 68),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u2 Z1725 2),(R (R (R Z7763 u55 55) u98 98) u119 119),(R u2 Z1725 2),(R u2 Z1725 2)⟩,Z2946,Z4970⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z6996 u98 98) u118 118),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,(R u48 Z2050 48),Z3234,Z5156⟩,⟨⟨(R (R Z1304 u73 73) u81 81),(R (R Z7360 u75 75) u98 98),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,(R u112 Z2287 112),Z3566,Z5454⟩,⟨⟨(R u85 Z1503 85),(R (R Z7563 u55 55) u119 119),(R u85 Z1503 85),(R u85 Z1503 85)⟩,(R u48 Z2471 48),Z3872,(R (R (R Z6556 u55 55) u98 98) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),(R (R Z6715 u68 68) u75 75),(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨(R u85 Z1509 85),(R Z7590 u98 98),(R u85 Z1509 85),(R u85 Z1509 85)⟩,(R u112 Z2477 112),Z3880⟩,⟨⟨(R Z591 u10 10),(R (R Z6834 u68 68) u118 118),(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1770,(R (R Z7772 u55 55) u119 119),Z1770,Z1770⟩,(R (R Z2970 u50 50) u57 57),Z4976⟩,⟨⟨Z972,Z7001,Z972,Z972⟩,(R u112 Z2067 112),(R Z3262 u119 119),Z5197⟩,⟨⟨Z1316,(R Z7375 u75 75),Z1316,Z1316⟩,Z2314,Z3616,Z5542⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z6735 u68 68),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1546 96),(R (R Z7629 u55 55) u119 119),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u113 Z2603 113),Z4905⟩,⟨⟨(R Z668 u69 69),(R Z6857 u68 68),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1828,(R (R Z7814 u55 55) u119 119),Z1828,Z1828⟩,Z3006,Z5001⟩,⟨⟨(R Z1040 u68 68),(R (R Z7033 u55 55) u119 119),(R Z1040 u68 68),(R Z1040 u68 68)⟩,Z2138,Z3335,Z5272⟩,⟨⟨Z1372,Z7414,Z1372,Z1372⟩,Z2341,Z3675,Z5674⟩⟩,⟨⟨⟨Z344,(R (R Z6773 u68 68) u75 75),Z344,Z344⟩,⟨(R u96 Z1599 96),Z7711,(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2674,Z4933⟩,⟨⟨Z737,(R Z6921 u75 75),Z737,Z737⟩,(R (R Z1923 u69 69) u117 117),Z3086,Z5031⟩,⟨⟨(R Z1147 u118 118),(R Z7131 u98 98),(R Z1147 u118 118),(R Z1147 u118 118)⟩,Z2205,Z3446,Z5349⟩,⟨⟨Z1413,(R (R (R Z7479 u55 55) u118 118) u119 119),Z1413,Z1413⟩,(R u48 Z2364 48),Z3763,(R Z5978 u68 68)⟩⟩,⟨⟨⟨(R Z404 u68 68),(R Z6804 u68 68),(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u96 Z1645 96),(R Z7746 u98 98),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u113 Z2921 113),Z4949⟩,⟨⟨Z920,Z6962,Z920,Z920⟩,Z1990,(R Z3157 u117 117),Z5078⟩,⟨⟨(R u96 Z1238 96),(R Z7323 u75 75),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u48 Z2254 48),Z3527,Z5375⟩,⟨⟨(R u96 Z1457 96),(R Z7530 u98 98),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2428 112),Z3854,(R Z6363 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),(R Z6720 u68 68),(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨Z1515,(R Z7596 u98 98),Z1515,Z1515⟩,(R u112 Z2487 112),Z4060⟩,⟨⟨Z621,(R Z6838 u68 68),Z621,Z621⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z7783 u55 55) u119 119),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,Z2984,Z4981⟩,⟨⟨(R Z986 u81 81),Z7007,(R Z986 u81 81),(R Z986 u81 81)⟩,Z2083,(R u48 (R u32 Z3283 32) 48),Z5201⟩,⟨⟨(R u74 Z1336 74),(R Z7386 u75 75),(R u74 Z1336 74),(R u74 Z1336 74)⟩,Z2327,Z3639,Z5546⟩⟩,⟨⟨⟨Z300,(R Z6740 u68 68),Z300,Z300⟩,⟨(R u96 Z1556 96),(R (R (R Z7693 u55 55) u98 98) u119 119),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u113 Z2616 113),Z4921⟩,⟨⟨(R Z692 u10 10),(R (R (R Z6865 u55 55) u68 68) u119 119),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R (R Z1867 u68 68) u98 98),(R (R (R Z7845 u55 55) u118 118) u119 119),(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,(R (R Z3025 u51 51) u57 57),Z5012⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R Z7066 u75 75),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,(R Z2161 u10 10),Z3388,Z5319⟩,⟨⟨Z1379,Z7435,Z1379,Z1379⟩,Z2345,Z3701,Z5693⟩⟩,⟨⟨⟨(R Z348 u69 69),(R (R Z6777 u68 68) u75 75),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u96 Z1603 96),(R (R Z7728 u55 55) u119 119),(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2680,Z4937⟩,⟨⟨(R Z771 u75 75),(R (R Z6927 u75 75) u118 118),(R Z771 u75 75),(R Z771 u75 75)⟩,Z1934,Z3105,Z5036⟩,⟨⟨(R u85 Z1177 85),(R Z7140 u118 118),(R u85 Z1177 85),(R u85 Z1177 85)⟩,Z2218,Z3452,Z5356⟩,⟨⟨(R u32 Z1424 32),Z7493,(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u112 Z2378 112),Z3771,(R (R (R Z6016 u55 55) u68 68) u119 119)⟩⟩,⟨⟨⟨(R u74 Z504 74),(R Z6809 u68 68),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1649 96),(R Z7756 u98 98),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u113 Z2930 113),Z4956⟩,⟨⟨(R (R Z933 u66 66) u81 81),(R Z6982 u98 98),(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,Z2016,Z3181,Z5086⟩,⟨⟨Z1255,(R Z7345 u75 75),Z1255,Z1255⟩,(R u112 Z2274 112),Z3533,Z5380⟩,⟨⟨Z1478,(R (R Z7535 u55 55) u119 119),Z1478,Z1478⟩,(R u112 Z2432 112),Z3861,(R (R Z6386 u55 55) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),(R Z6724 u68 68),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u32 Z1522 32),Z7602,(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u113 Z2509 113),Z4084⟩,⟨⟨(R (R Z640 u5 5) u9 9),(R (R Z6846 u68 68) u98 98),(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1809,(R (R Z7792 u55 55) u119 119),Z1809,Z1809⟩,Z2993,Z4992⟩,⟨⟨Z1015,Z7014,Z1015,Z1015⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),(R u112 (R u96 Z3309 96) 112),Z5212⟩,⟨⟨(R u74 Z1343 74),(R (R Z7391 u75 75) u118 118),(R u74 Z1343 74),(R u74 Z1343 74)⟩,Z2332,Z3647,Z5611⟩⟩,⟨⟨⟨Z320,(R Z6746 u68 68),Z320,Z320⟩,⟨(R u96 Z1560 96),(R (R Z7701 u55 55) u119 119),(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2648,Z4925⟩,⟨⟨(R u74 Z703 74),(R (R (R (R Z6874 u55 55) u68 68) u118 118) u119 119),(R u74 Z703 74),(R u74 Z703 74)⟩,Z1871,Z3049,Z5016⟩,⟨⟨(R Z1116 u21 21),(R (R Z7091 u55 55) u119 119),(R Z1116 u21 21),(R Z1116 u21 21)⟩,(R u74 Z2172 74),Z3427,Z5332⟩,⟨⟨Z1395,(R Z7444 u98 98),Z1395,Z1395⟩,(R u48 Z2349 48),Z3708,Z5714⟩⟩,⟨⟨⟨Z353,(R Z6795 u68 68),Z353,Z353⟩,⟨(R u96 Z1607 96),(R Z7734 u98 98),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2749,Z4941⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6937,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z1959,Z3121,Z5049⟩,⟨⟨Z1191,(R (R (R Z7163 u55 55) u118 118) u119 119),Z1191,Z1191⟩,(R Z2237 u75 75),Z3500,Z5362⟩,⟨⟨(R u32 Z1432 32),(R Z7512 u98 98),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2388 112),Z3800,Z6048⟩⟩,⟨⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),(R (R (R Z6814 u55 55) u68 68) u119 119),(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7760 u98 98) u118 118),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2937 113),Z4967⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z6989,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,(R Z2027 u119 119),(R Z3208 u118 118),Z5138⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z7357 u75 75) u98 98) u118 118),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R u112 Z2281 112),Z3560,Z5403⟩,⟨⟨Z1498,(R (R Z7548 u55 55) u119 119),Z1498,Z1498⟩,(R u112 Z2436 112),Z3869,Z6442⟩⟩⟩,⟨⟨⟨⟨(R u2 Z154 2),(R Z6729 u68 68),(R u2 Z154 2),(R u2 Z154 2)⟩,⟨(R u32 Z1532 32),Z7622,(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R (R u113 (R Z2521 u81 81) 113) u117 117),Z4216⟩,⟨⟨Z654,(R (R (R Z6852 u55 55) u68 68) u119 119),Z654,Z654⟩,⟨Z1817,(R (R Z7804 u55 55) u119 119),Z1817,Z1817⟩,Z2997,Z4996⟩,⟨⟨Z1024,(R Z7022 u118 118),Z1024,Z1024⟩,(R Z2133 u73 73),Z3324,Z5268⟩,⟨⟨(R u74 Z1353 74),(R Z7397 u75 75),(R u74 Z1353 74),(R u74 Z1353 74)⟩,Z2337,Z3663,Z5666⟩⟩,⟨⟨⟨Z331,(R (R Z6768 u68 68) u75 75),Z331,Z331⟩,⟨(R u32 Z1576 32),Z7706,(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2664,Z4929⟩,⟨⟨Z721,(R Z6883 u68 68),Z721,Z721⟩,(R (R Z1897 u5 5) u33 33),Z3054,Z5020⟩,⟨⟨(R u85 Z1126 85),(R (R Z7124 u55 55) u119 119),(R u85 Z1126 85),(R u85 Z1126 85)⟩,Z2193,Z3434,Z5344⟩,⟨⟨(R Z1409 u75 75),Z7454,(R Z1409 u75 75),(R Z1409 u75 75)⟩,(R u48 Z2360 48),Z3758,Z5787⟩⟩,⟨⟨⟨Z379,(R Z6800 u68 68),Z379,Z379⟩,⟨(R u32 Z1635 32),(R Z7740 u98 98),(R u32 Z1635 32),(R u32 Z1635 32)⟩,(R Z2865 u55 55),Z4945⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6951,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R (R Z1975 u98 98) u118 118),(R Z3152 u117 117),Z5073⟩,⟨⟨(R u96 Z1229 96),(R (R (R Z7303 u55 55) u75 75) u119 119),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R Z2241 u75 75),Z3506,Z5367⟩,⟨⟨(R u96 Z1446 96),(R (R Z7526 u98 98) u118 118),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2402 48),Z3829,Z6096⟩⟩,⟨⟨⟨(R (R Z534 u3 3) u9 9),(R (R Z6829 u68 68) u98 98),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u2 Z1727 2),(R (R (R Z7764 u55 55) u98 98) u119 119),(R u2 Z1727 2),(R u2 Z1727 2)⟩,Z2958,Z4971⟩,⟨⟨Z967,(R (R (R Z6997 u55 55) u98 98) u119 119),Z967,Z967⟩,(R u112 Z2058 112),(R Z3235 u55 55),Z5193⟩,⟨⟨(R (R Z1305 u73 73) u81 81),(R (R (R Z7366 u55 55) u75 75) u119 119),(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,Z2295,Z3589,Z5466⟩,⟨⟨Z1504,Z7566,Z1504,Z1504⟩,(R u112 Z2472 112),Z3873,Z6590⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),(R Z6716 u68 68),(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨(R u85 Z1510 85),(R (R Z7592 u98 98) u118 118),(R u85 Z1510 85),(R u85 Z1510 85)⟩,(R u112 Z2478 112),Z3881⟩,⟨⟨(R u74 Z607 74),(R (R (R Z6835 u55 55) u68 68) u119 119),(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R (R Z1787 u3 3) u33 33),Z7775,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,(R (R Z2971 u50 50) u57 57),Z4977⟩,⟨⟨Z979,Z7002,Z979,Z979⟩,(R u112 Z2071 112),Z3264,Z5198⟩,⟨⟨(R Z1328 u10 10),(R (R (R Z7379 u55 55) u75 75) u119 119),(R Z1328 u10 10),(R Z1328 u10 10)⟩,Z2315,Z3617,Z5543⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z6737 u68 68),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1547 96),(R Z7688 u98 98),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u113 Z2604 113),Z4907⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R (R (R Z6859 u55 55) u68 68) u119 119),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1850,(R (R (R Z7823 u55 55) u118 118) u119 119),Z1850,Z1850⟩,Z3009,Z5002⟩,⟨⟨(R Z1041 u68 68),Z7036,(R Z1041 u68 68),(R Z1041 u68 68)⟩,Z2141,Z3337,Z5274⟩,⟨⟨Z1374,Z7417,Z1374,Z1374⟩,Z2342,Z3677,Z5678⟩⟩,⟨⟨⟨Z345,(R (R (R Z6774 u68 68) u75 75) u118 118),Z345,Z345⟩,⟨(R u96 Z1600 96),Z7717,(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2675,Z4934⟩,⟨⟨Z741,(R (R Z6922 u75 75) u98 98),Z741,Z741⟩,Z1924,Z3088,Z5033⟩,⟨⟨Z1148,(R (R Z7132 u98 98) u118 118),Z1148,Z1148⟩,Z2208,Z3447,Z5351⟩,⟨⟨(R u32 Z1414 32),(R (R Z7484 u55 55) u119 119),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u112 Z2375 112),Z3765,(R Z5994 u68 68)⟩⟩,⟨⟨⟨(R Z405 u68 68),(R Z6805 u68 68),(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u96 Z1646 96),(R (R (R Z7750 u55 55) u98 98) u119 119),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u113 Z2924 113),Z4950⟩,⟨⟨Z927,Z6964,Z927,Z927⟩,Z2004,Z3158,Z5080⟩,⟨⟨(R u96 Z1241 96),(R Z7326 u75 75),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u48 Z2261 48),Z3528,Z5376⟩,⟨⟨(R u96 Z1458 96),Z7531,(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2429 112),Z3855,(R Z6364 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),(R (R Z6721 u68 68) u98 98),(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨Z1519,Z7598,Z1519,Z1519⟩,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z4068⟩,⟨⟨Z628,(R (R Z6840 u68 68) u98 98),Z628,Z628⟩,⟨Z1796,Z7784,Z1796,Z1796⟩,Z2985,Z4983⟩,⟨⟨(R Z988 u81 81),Z7008,(R Z988 u81 81),(R Z988 u81 81)⟩,Z2084,(R u48 (R u32 Z3284 32) 48),Z5202⟩,⟨⟨(R u74 Z1339 74),(R Z7387 u75 75),(R u74 Z1339 74),(R u74 Z1339 74)⟩,Z2328,Z3642,Z5548⟩⟩,⟨⟨⟨Z308,(R Z6742 u68 68),Z308,Z308⟩,⟨(R u96 Z1557 96),(R Z7695 u98 98),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u113 Z2617 113),Z4922⟩,⟨⟨(R Z693 u10 10),(R (R Z6869 u68 68) u118 118),(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R (R Z1868 u68 68) u98 98),(R Z7848 u118 118),(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,Z3046,Z5013⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z7073,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,(R Z2162 u10 10),Z3394,Z5327⟩,⟨⟨Z1380,Z7437,Z1380,Z1380⟩,Z2346,Z3703,Z5710⟩⟩,⟨⟨⟨(R Z349 u69 69),(R Z6780 u68 68),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u96 Z1604 96),(R (R Z7729 u55 55) u119 119),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u49 Z2686 49),Z4938⟩,⟨⟨(R Z772 u75 75),(R Z6930 u75 75),(R Z772 u75 75),(R Z772 u75 75)⟩,Z1946,Z3108,Z5042⟩,⟨⟨(R u85 Z1185 85),(R (R Z7141 u55 55) u119 119),(R u85 Z1185 85),(R u85 Z1185 85)⟩,Z2223,Z3454,Z5357⟩,⟨⟨(R u32 Z1425 32),Z7495,(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u112 Z2385 112),Z3773,(R Z6018 u68 68)⟩⟩,⟨⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),(R Z6811 u68 68),(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1652 96),(R Z7757 u98 98),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u113 Z2933 113),Z4958⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z6983,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,Z2018,Z3184,Z5092⟩,⟨⟨(R (R Z1275 u9 9) u17 17),(R Z7350 u75 75),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,(R u112 Z2275 112),Z3540,Z5390⟩,⟨⟨Z1485,Z7536,Z1485,Z1485⟩,(R u112 Z2433 112),Z3863,Z6398⟩⟩⟩,⟨⟨⟨⟨(R (R Z139 u68 68) u75 75),(R Z6725 u68 68),(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨(R u32 Z1523 32),(R (R Z7608 u55 55) u119 119),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u113 Z2512 113),Z4092⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R (R Z6847 u68 68) u98 98),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1812,(R (R Z7793 u55 55) u119 119),Z1812,Z1812⟩,Z2994,Z4993⟩,⟨⟨Z1016,Z7015,Z1016,Z1016⟩,Z2110,(R u112 (R u96 Z3310 96) 112),Z5225⟩,⟨⟨(R u74 Z1347 74),(R (R (R Z7393 u55 55) u75 75) u119 119),(R u74 Z1347 74),(R u74 Z1347 74)⟩,Z2334,Z3649,Z5612⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),(R Z6747 u68 68),(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1561 96),Z7702,(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R (R Z2649 u50 50) u51 51),Z4926⟩,⟨⟨(R u74 Z704 74),(R (R Z6877 u68 68) u118 118),(R u74 Z704 74),(R u74 Z704 74)⟩,Z1874,Z3050,Z5017⟩,⟨⟨Z1121,(R Z7097 u98 98),Z1121,Z1121⟩,(R u74 Z2178 74),Z3428,Z5334⟩,⟨⟨Z1397,(R (R (R Z7449 u55 55) u98 98) u119 119),Z1397,Z1397⟩,(R u48 Z2350 48),Z3710,Z5715⟩⟩,⟨⟨⟨Z354,(R (R Z6796 u68 68) u98 98),Z354,Z354⟩,⟨(R u96 Z1608 96),(R (R Z7736 u98 98) u118 118),(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2750,Z4942⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6946,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R (R Z1971 u98 98) u118 118),(R Z3128 u57 57),Z5055⟩,⟨⟨(R Z1199 u119 119),(R (R Z7167 u55 55) u119 119),(R Z1199 u119 119),(R Z1199 u119 119)⟩,(R Z2238 u75 75),Z3501,Z5363⟩,⟨⟨(R u96 Z1440 96),(R (R Z7518 u55 55) u119 119),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2389 112),Z3810,(R Z6062 u98 98)⟩⟩,⟨⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),(R Z6815 u68 68),(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7761 u98 98) u118 118),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2939 113),Z4968⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z6993 u98 98),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,(R Z2028 u119 119),(R Z3210 u118 118),Z5151⟩,⟨⟨Z1281,(R (R (R (R Z7358 u55 55) u75 75) u98 98) u119 119),Z1281,Z1281⟩,(R u112 Z2285 112),Z3561,Z5405⟩,⟨⟨(R u85 Z1500 85),(R (R (R Z7557 u55 55) u118 118) u119 119),(R u85 Z1500 85),(R u85 Z1500 85)⟩,(R u112 Z2437 112),Z3870,Z6446⟩⟩⟩,⟨⟨⟨⟨(R u2 Z258 2),(R Z6730 u68 68),(R u2 Z258 2),(R u2 Z258 2)⟩,⟨(R u32 Z1533 32),(R Z7624 u118 118),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u113 Z2550 113),Z4384⟩,⟨⟨Z660,(R Z6853 u68 68),Z660,Z660⟩,⟨Z1820,(R (R (R Z7808 u55 55) u118 118) u119 119),Z1820,Z1820⟩,Z2998,Z4997⟩,⟨⟨Z1028,(R (R (R Z7027 u55 55) u118 118) u119 119),Z1028,Z1028⟩,(R Z2134 u73 73),Z3328,Z5269⟩,⟨⟨Z1355,(R Z7401 u98 98),Z1355,Z1355⟩,Z2338,Z3665,Z5667⟩⟩,⟨⟨⟨Z332,(R (R (R Z6769 u68 68) u75 75) u98 98),Z332,Z332⟩,⟨(R u32 Z1577 32),(R (R Z7708 u55 55) u119 119),(R u32 Z1577 32),(R u32 Z1577 32)⟩,Z2670,Z4930⟩,⟨⟨Z724,(R Z6891 u98 98),Z724,Z724⟩,Z1899,Z3073,Z5021⟩,⟨⟨(R u85 Z1127 85),Z7125,(R u85 Z1127 85),(R u85 Z1127 85)⟩,Z2202,Z3437,Z5345⟩,⟨⟨(R Z1410 u75 75),(R (R Z7457 u55 55) u119 119),(R Z1410 u75 75),(R Z1410 u75 75)⟩,(R u48 Z2361 48),Z3759,(R Z5954 u68 68)⟩⟩,⟨⟨⟨Z382,(R (R Z6801 u68 68) u118 118),Z382,Z382⟩,⟨(R u32 Z1642 32),(R Z7742 u98 98),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R (R Z2890 u118 118) u119 119),Z4946⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6957,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R (R Z1976 u98 98) u118 118),(R Z3153 u117 117),Z5074⟩,⟨⟨(R u96 Z1232 96),(R (R (R Z7316 u55 55) u75 75) u119 119),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2242,Z3509,Z5368⟩,⟨⟨(R u96 Z1450 96),(R (R (R Z7527 u55 55) u98 98) u119 119),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2404 48),Z3830,Z6098⟩⟩,⟨⟨⟨(R (R Z536 u3 3) u9 9),(R Z6830 u68 68),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u2 Z1730 2),(R (R (R Z7765 u55 55) u98 98) u119 119),(R u2 Z1730 2),(R u2 Z1730 2)⟩,Z2959,Z4972⟩,⟨⟨Z968,(R Z6998 u98 98),Z968,Z968⟩,(R u112 Z2061 112),(R Z3236 u55 55),Z5194⟩,⟨⟨(R (R Z1306 u73 73) u81 81),(R Z7369 u75 75),(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,Z2308,Z3613,Z5467⟩,⟨⟨Z1505,(R Z7578 u98 98),Z1505,Z1505⟩,(R u112 Z2473 112),Z3875,Z6622⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17696 ok17696)

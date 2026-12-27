import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s40350 : Store4 := (node (node (node (node (node (node (lf 1335443) (lf 734172510832263184) (lf 1335443) (lf 1335443)) (node (lf 65424633258023) (lf 8043699236229295472668) (lf 65424633258023) (lf 65424633258023)) (node (lf 1744981) (lf 1107966880112623636) (lf 1744981) (lf 1744981)) (node (lf 1684415537855774774) (lf 1098989367538040870) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 14161191059) (lf 878304192522305566) (lf 14161191059) (lf 14161191059)) (node (lf 16980091053) (lf 8043735281518988918842) (lf 16980091053) (lf 16980091053)) (node (lf 14564368585) (lf 84665750994966) (lf 14564368585) (lf 14564368585)) (node (lf 140754468896956) (lf 1098993765584617522) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 103914386137229) (lf 1116991674574110772) (lf 103914386137229) (lf 103914386137229)) (node (lf 47834058006599) (lf 1098986069003108385) (lf 47834058006599) (lf 47834058006599)) (node (lf 9371950412022486253726) (lf 1107996566926999574) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3473695)) (node (node (lf 103365905588364) (lf 1135026963804553306) (lf 103365905588364) (lf 103365905588364)) (node (lf 61028331806795) (lf 693632410490978318) (lf 61028331806795) (lf 61028331806795)) (node (lf 8389238829) (lf 11006263332) (lf 8389238829) (lf 8389238829)) (lf 3391835))) (node (node (node (lf 13423149208) (lf 1134996725959720976) (lf 13423149208) (lf 13423149208)) (node (lf 3825639449) (lf 6715425577628246376478) (lf 3825639449) (lf 3825639449)) (node (lf 134704470319253) (lf 9224110708565712601108) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905775554793) (lf 13153894450) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 954862087250813074) (lf 819747502097350696) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12819325087) (lf 9530515470) (lf 12819325087) (lf 12819325087)) (node (lf 67626072629275) (lf 1098968476816801814) (lf 67626072629275) (lf 67626072629275)) (node (lf 140204310388927) (lf 8560235114981610897478) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 105014032031887) (lf 918836589504331834) (lf 105014032031887) (lf 105014032031887)) (node (lf 119310502125765) (lf 81373255860236) (lf 119310502125765) (lf 119310502125765)) (node (lf 2900074) (lf 90170288537626) (lf 2900074) (lf 2900074)) (lf 3227955)) (node (node (lf 3288719401) (lf 6641539518842936737816) (lf 3288719401) (lf 3288719401)) (node (lf 131406606491851) (lf 945833992576614414) (lf 131406606491851) (lf 131406606491851)) (node (lf 140203907735759) (lf 7748524313849688014884) (lf 140203907735759) (lf 140203907735759)) (lf 3211625))) (node (node (node (lf 112161730035853) (lf 981874339165716504) (lf 112161730035853) (lf 112161730035853)) (node (lf 1531963) (lf 8043681222930297585694) (lf 1531963) (lf 1531963)) (node (lf 103367511432038939215151174) (lf 115458653700116) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69827377979483) (lf 134153707094086) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 12416393365) (lf 900814494413422636) (lf 12416393365) (lf 12416393365)) (node (lf 1564861) (lf 1107966880851607572) (lf 1564861) (lf 1564861)) (node (lf 1126020317460381850) (lf 13556596758) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3318163)) (node (node (lf 1319057) (lf 1080973872671359048) (lf 1319057) (lf 1319057)) (node (lf 50033081294923) (lf 107761535320076) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129453998121) (lf 107762474844186) (lf 62129453998121) (lf 62129453998121)) (lf 3506497)) (node (node (lf 11879653521) (lf 7526983236581629083676) (lf 11879653521) (lf 11879653521)) (node (lf 7583965263) (lf 1044913185855258638) (lf 7583965263) (lf 7583965263)) (node (lf 1153054011731804368) (lf 9224480012531250675748) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3309941))) (node (node (node (lf 10035244966473436872716) (lf 927831143905607708) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 4094124061) (lf 8855401020266358947884) (lf 4094124061) (lf 4094124061)) (node (lf 1108007568553951430) (lf 9002902902068126203924) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1144052860663447738) (lf 135255903092846) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 981886983818403986) (lf 954858789453594670) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1630403) (lf 1107975676205760545) (lf 1630403) (lf 1630403)) (node (lf 6376054863) (lf 909834881834975254) (lf 6376054863) (lf 6376054863)) (lf 3293461)) (node (node (lf 31338833174565) (lf 1117005968225271886) (lf 31338833174565) (lf 31338833174565)) (node (lf 51132458688581) (lf 666610813532012558) (lf 51132458688581) (lf 51132458688581)) (node (lf 909419) (lf 9224254827052323602458) (lf 909419) (lf 909419)) (lf 3342667)) (node (node (lf 93089501971846011145191444) (lf 8043564128240474112028) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14027399313) (lf 8781695092272004923406) (lf 14027399313) (lf 14027399313)) (node (lf 139104664461525) (lf 134148203626534) (lf 139104664461525) (lf 139104664461525)) (lf 3309947)))) (node (node (node (node (lf 319503) (lf 783715955024183312) (lf 319503) (lf 319503)) (node (lf 93696104730989123407855638) (lf 9298113862040845713436) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327135158293) (lf 84672327663636) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204310192311) (lf 1098993765584617510) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 29139004497941) (lf 954852741804097566) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228341815) (lf 9298140900131284402234) (lf 4228341815) (lf 4228341815)) (node (lf 14564270233) (lf 1071941381091704854) (lf 14564270233) (lf 14564270233)) (node (lf 69826975227999) (lf 1108013059601662002) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 846764701413179532) (lf 900819991971561526) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 118211393167559) (lf 1044946175029739594) (lf 118211393167559) (lf 118211393167559)) (node (lf 1056861) (lf 1098993765584617494) (lf 1056861) (lf 1056861)) (lf 3227941)) (node (node (lf 61026049777679) (lf 1144046257687216240) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028197523471) (lf 90169483231246) (lf 61028197523471) (lf 61028197523471)) (node (lf 1639378441197944876) (lf 130852890460196) (lf 1639378441197944876) (lf 1639378441197944876)) (lf 3440993))) (node (node (node (lf 42333143965709) (lf 756694357796782104) (lf 42333143965709) (lf 42333143965709)) (node (lf 8120639513) (lf 6863008537417445982238) (lf 8120639513) (lf 8120639513)) (node (lf 134704470204565) (lf 891794094777745428) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905775456441) (lf 15570108466) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 30238650343447) (lf 927833893154439208) (lf 30238650343447) (lf 30238650343447)) (node (lf 17114325175) (lf 1098956383061966862) (lf 17114325175) (lf 17114325175)) (node (lf 122610245066907) (lf 107756703236118) (lf 122610245066907) (lf 122610245066907)) (node (lf 9445881521099197104318) (lf 9003083073541012045894) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 999887088878043278) (lf 981886984287633466) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 128107668906183) (lf 9076464693983683182604) (lf 128107668906183) (lf 128107668906183)) (node (lf 1925283) (lf 9224110711864247484442) (lf 1925283) (lf 1925283)) (lf 3375413)) (node (node (lf 3288702993) (lf 6715425574329711493144) (lf 3288702993) (lf 3288702993)) (node (lf 122609439662223) (lf 9529868302) (lf 122609439662223) (lf 122609439662223)) (node (lf 140203773485231) (lf 7748542328248197529636) (lf 140203773485231) (lf 140203773485231)) (lf 3309933))) (node (node (node (lf 43433863553039) (lf 1144003925751349272) (lf 43433863553039) (lf 43433863553039)) (node (lf 11585104751533025091634) (lf 8043744273325080887326) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 119311441748167) (lf 137448886583316) (lf 119311441748167) (lf 119311441748167)) (node (lf 69827243499579) (lf 130855440597066) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1269787) (lf 963864889196724268) (lf 1269787) (lf 1269787)) (node (lf 2105535) (lf 270358) (lf 2105535) (lf 2105535)) (node (lf 6241869853) (lf 16375513110) (lf 6241869853) (lf 6241869853)) (lf 3482023)) (node (node (lf 160531650773029) (lf 927853684363739212) (lf 160531650773029) (lf 160531650773029)) (node (lf 1486246156383649867) (lf 137448349712396) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1621357445551554600) (lf 127553684439066) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3227973)) (node (node (lf 168228903354419) (lf 8043492070646436053020) (lf 168228903354419) (lf 168228903354419)) (node (lf 5436448785) (lf 7453367389375915655182) (lf 5436448785) (lf 5436448785)) (node (lf 1153054011328954544) (lf 13556596774) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3277175))) (node (node (node (lf 10035389090458612408332) (lf 981891931620196380) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 8389107765) (lf 9371783754641110941742) (lf 8389107765) (lf 8389107765)) (node (lf 8120901719) (lf 9002956945263654748180) (lf 8120901719) (lf 8120901719)) (node (lf 2072701) (lf 137455463252086) (lf 2072701) (lf 2072701))) (node (node (lf 33537051025429) (lf 1116988376039227438) (lf 33537051025429) (lf 33537051025429)) (node (lf 46734412161093) (lf 2105382) (lf 46734412161093) (lf 46734412161093)) (node (lf 6375989279) (lf 1107993268392067094) (lf 6375989279) (lf 6375989279)) (lf 3424537)) (node (node (lf 10920724719606218145828) (lf 981901277938794580) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 5167996941) (lf 78067875889166) (lf 5167996941) (lf 5167996941)) (node (lf 7449960523) (lf 8781559990880253329434) (lf 7449960523) (lf 7449960523)) (lf 3457359)) (node (node (lf 134702859460757) (lf 8043600157037493141532) (lf 134702859460757) (lf 134702859460757)) (node (lf 50033618231379) (lf 693635708220522516) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135043461982748852) (lf 945863679390810150) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 3441021)))) (node (node (node (node (lf 581671) (lf 900809545336029200) (lf 581671) (lf 581671)) (node (lf 16510288055) (lf 9298140883638609985564) (lf 16510288055) (lf 16510288055)) (node (lf 64327135043605) (lf 738671706104954900) (lf 64327135043605) (lf 64327135043605)) (node (lf 139654554370230) (lf 1099005860212703270) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 1243039680132481045) (lf 981891931754414110) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 4228309039) (lf 88520619204628) (lf 4228309039) (lf 4228309039)) (node (lf 51133398212635) (lf 90162503909398) (lf 51133398212635) (lf 51133398212635)) (node (lf 115457138711701987074490430) (lf 1126035154961088562) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 52228882915351) (lf 954863187500105782) (lf 52228882915351) (lf 52228882915351)) (node (lf 117661570228418) (lf 1126030759531855982) (lf 117661570228418) (lf 117661570228418)) (node (lf 1827033) (lf 1099005860212703254) (lf 1827033) (lf 1827033)) (lf 3424553)) (node (node (lf 131404458745999) (lf 6862891436130552741904) (lf 131404458745999) (lf 131404458745999)) (node (lf 131405666967755) (lf 8560027918612425900046) (lf 131405666967755) (lf 131405666967755)) (node (lf 69826572574767) (lf 891802890870865956) (lf 69826572574767) (lf 69826572574767)) (lf 3539297))) (node (node (node (lf 1207006484530069517) (lf 819744752580083736) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 16711622839) (lf 7600896314765679738910) (lf 16711622839) (lf 16711622839)) (node (lf 1098995421161226388) (lf 1071938082556919828) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905641107641) (lf 16778215474) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 3691241495) (lf 1080956280485314600) (lf 3691241495) (lf 3691241495)) (node (lf 9371806279240076607646) (lf 81372517810196) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 138003407855819) (lf 127550328455190) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056889) (lf 8781695125257353756746) (lf 1056889) (lf 1056889))) (node (node (lf 1318945) (lf 1135009371618508858) (lf 1318945) (lf 1318945)) (node (lf 14027399365) (lf 738667308058443788) (lf 14027399365) (lf 14027399365)) (node (lf 15638241477) (lf 909811792090546202) (lf 15638241477) (lf 15638241477)) (lf 3359035)) (node (node (lf 7583703057) (lf 9372062965723380514840) (lf 7583703057) (lf 7583703057)) (node (lf 8191291231262545068174) (lf 115458251046926) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1080995317913600174) (lf 8781596025174830497828) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 3408241))) (node (node (node (lf 113811198713999) (lf 774708756574732316) (lf 113811198713999) (lf 113811198713999)) (node (lf 138001528610971) (lf 9371927861033094037534) (lf 138001528610971) (lf 138001528610971)) (node (lf 135804653068499) (lf 1044916484390141972) (lf 135804653068499) (lf 135804653068499)) (node (lf 13946306040904549089338) (lf 130855977467986) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 50031738740763) (lf 1135001675037114412) (lf 50031738740763) (lf 50031738740763)) (node (lf 2105533) (lf 127554154201110) (lf 2105533) (lf 2105533)) (node (lf 8389369933) (lf 111055640870934) (lf 8389369933) (lf 8389369933)) (lf 3375377)) (node (node (lf 125905692598437) (lf 1080976071694614604) (lf 125905692598437) (lf 125905692598437)) (node (lf 129206509478091) (lf 9224254819355742208012) (lf 129206509478091) (lf 129206509478091)) (node (lf 136905372803241) (lf 137449289236506) (lf 136905372803241) (lf 136905372803241)) (lf 3293511)) (node (node (lf 31339638579237) (lf 9371657643955939688476) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027448525) (lf 8781541969884674048014) (lf 14027448525) (lf 14027448525)) (node (lf 66528305913909) (lf 16375513126) (lf 66528305913909) (lf 66528305913909)) (lf 3449251))) (node (node (node (lf 11879456911) (lf 1144003926019784732) (lf 11879456911) (lf 11879456911)) (node (lf 12685107381) (lf 8855392017465150701620) (lf 12685107381) (lf 12685107381)) (node (lf 5973385241) (lf 9003083046053221351444) (lf 5973385241) (lf 5973385241)) (node (lf 8389566557) (lf 909835981346619442) (lf 8389566557) (lf 8389566557))) (node (node (lf 85835946946058649289785356) (lf 837768497676632116) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 178126521466949) (lf 14094180434) (lf 178126521466949) (lf 178126521466949)) (node (lf 17114587355) (lf 1071965570347876374) (lf 17114587355) (lf 17114587355)) (lf 3375389)) (node (node (lf 15637815465) (lf 1144030864524427348) (lf 15637815465) (lf 15637815465)) (node (lf 112713566560397) (lf 909805195020648462) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846250187) (lf 882795691481808932) (lf 16846250187) (lf 16846250187)) (lf 3277139)) (node (node (lf 1098979476296204436) (lf 7896044218846057807900) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 185823505596499) (lf 81367216078868) (lf 185823505596499) (lf 185823505596499)) (node (lf 2023543) (lf 945864778902454310) (lf 2023543) (lf 2023543)) (lf 3359103)))) (node (node (node (node (lf 13490266265) (lf 963859940119330832) (lf 13490266265) (lf 13490266265)) (node (lf 3825655849) (lf 6862963501421172195358) (lf 3825655849) (lf 3825655849)) (node (lf 134704738771155) (lf 7748371182666264117268) (lf 134704738771155) (lf 134704738771155)) (node (lf 66528440393785) (lf 1108016358136594470) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 117110136316053) (lf 1144003926154002462) (lf 117110136316053) (lf 117110136316053)) (node (lf 8523341871) (lf 88520215674894) (lf 8523341871) (lf 8523341871)) (node (lf 67626341195803) (lf 909817289648668694) (lf 67626341195803) (lf 67626341195803)) (node (lf 140204578824415) (lf 9224317900536851087428) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 86440483642843358226989070) (lf 1116992774085738550) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 12101460473106039095364) (lf 9076437672385918910476) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1777873) (lf 1126030756914511894) (lf 1777873) (lf 1777873)) (lf 3359023)) (node (node (lf 1071961176731410574) (lf 8043618164838932889616) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 131405666967695) (lf 78068681326606) (lf 131405666967695) (lf 131405666967695)) (node (lf 13503521126143666798638) (lf 1107975676205875236) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3260771))) (node (node (node (lf 112711552966797) (lf 918823944382414872) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416524441) (lf 8855274911780210950174) (lf 12416524441) (lf 12416524441)) (node (lf 47834326425623) (lf 9932521492) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445854497302812229816) (lf 134153572876356) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10330428900450345598996) (lf 783720904101576748) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1056831) (lf 945837291111456788) (lf 1056831) (lf 1056831)) (node (lf 1126021967331868874) (lf 137447141064726) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2105593) (lf 9003083092232709718120) (lf 2105593) (lf 2105593))) (node (node (lf 270353) (lf 927851485340483656) (lf 270353) (lf 270353)) (node (lf 15638077641) (lf 882782497342275596) (lf 15638077641) (lf 15638077641)) (node (lf 15369543845) (lf 1098962979258679322) (lf 15369543845) (lf 15369543845)) (lf 3375425)) (node (node (lf 16174686383) (lf 6641539521041959993372) (lf 16174686383) (lf 16174686383)) (node (lf 8781650092016033906830) (lf 135249460641806) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 111225898279995991730552880) (lf 8781695104366632828964) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3506545))) (node (node (node (lf 113261375783055) (lf 837759151358033948) (lf 113261375783055) (lf 113261375783055)) (node (lf 137451705688218) (lf 8855256905078282829868) (lf 137451705688218) (lf 137451705688218)) (node (lf 999917878962176198) (lf 9002893894868871446548) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 139105067163867) (lf 130857453863016) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 120409073901723) (lf 837765199141748782) (lf 120409073901723) (lf 120409073901723)) (node (lf 1450145) (lf 137449758998550) (lf 1450145) (lf 1450145)) (node (lf 6376087639) (lf 134148203626518) (lf 6376087639) (lf 6376087639)) (lf 3490065)) (node (node (lf 1026919682631049378) (lf 954876381639639118) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1053962173263995074) (lf 666610811652964366) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1117024664621449384) (lf 1107970178647736346) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3162443)) (node (node (lf 29140480991253) (lf 8043555121041219354652) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027432137) (lf 9224281842053018107918) (lf 14027432137) (lf 14027432137)) (node (lf 139104933028069) (lf 108856349179942) (lf 139104933028069) (lf 139104933028069)) (lf 3187075))) (node (node (node (lf 14026940557) (lf 783715955963707422) (lf 14026940557) (lf 14026940557)) (node (lf 12685058221) (lf 9371783759039157452854) (lf 12685058221) (lf 12685058221)) (node (lf 14564384981) (lf 9224470996535902896148) (lf 14564384981) (lf 14564384981)) (node (lf 140754468946164) (lf 1098987168514752562) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 85837127663781805736230924) (lf 954862087988478004) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1026932878649893058) (lf 108856349179937) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 14967038111) (lf 945866977925742614) (lf 14967038111) (lf 14967038111)) (lf 3490077)) (node (node (lf 3020201997) (lf 1135024764781297750) (lf 3020201997) (lf 3020201997)) (node (lf 114362968260748) (lf 1098956382188781582) (lf 114362968260748) (lf 114362968260748)) (node (lf 7181279277) (lf 1071946878649942052) (lf 7181279277) (lf 7181279277)) (lf 3424597)) (node (node (lf 31339772796967) (lf 9297996768450533867548) (lf 31339772796967) (lf 31339772796967)) (node (lf 981902380739748034) (lf 945837291111366676) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 69826975031351) (lf 1126008766681628710) (lf 69826975031351) (lf 69826975031351)) (lf 3473791))))) (node (node (node (node (node (lf 1597587) (lf 734173610343907344) (lf 1597587) (lf 1597587)) (node (lf 65424633258007) (lf 9298077833243826683932) (lf 65424633258007) (lf 65424633258007)) (node (lf 51132995625029) (lf 1125981278890541076) (lf 51132995625029) (lf 51132995625029)) (node (lf 140204444672215) (lf 1126010965704917030) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 14161240211) (lf 900809546275553310) (lf 14161240211) (lf 14161240211)) (node (lf 16980091037) (lf 8043744288718243676218) (lf 16980091037) (lf 16980091037)) (node (lf 16711885013) (lf 909811792090447894) (lf 16711885013) (lf 16711885013)) (node (lf 2089087) (lf 1108000964973576242) (lf 2089087) (lf 2089087))) (node (node (lf 720662262378037388) (lf 1135006073083625524) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5839069255) (lf 1071965570347876385) (lf 5839069255) (lf 5839069255)) (node (lf 778329) (lf 1126010965704917014) (lf 778329) (lf 778329)) (lf 3490079)) (node (node (lf 103365704188044) (lf 1144034163059310682) (lf 103365704188044) (lf 103365704188044)) (node (lf 61028197556295) (lf 84671925010446) (lf 61028197556295) (lf 61028197556295)) (node (lf 1639378441600843852) (lf 108862657576996) (lf 1639378441600843852) (lf 1639378441600843852)) (lf 3318163))) (node (node (node (lf 109962438312080) (lf 1144003925214478352) (lf 109962438312080) (lf 109962438312080)) (node (lf 8120639541) (lf 6862999530218191224862) (lf 8120639541) (lf 8120639541)) (node (lf 134704738771141) (lf 9932423188) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905775554777) (lf 13288128562) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 954862087519248530) (lf 837761900606865448) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 17114325179) (lf 78073983025166) (lf 17114325179) (lf 17114325179)) (node (lf 104576584825608357357895706) (lf 1107975676205760534) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140204310257855) (lf 9224317901636362715206) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 122606218076303) (lf 927843788759089210) (lf 122606218076303) (lf 122606218076303)) (node (lf 13490512069) (lf 666609714020384780) (lf 13490512069) (lf 13490512069)) (node (lf 1925349) (lf 7453223280784909303834) (lf 1925349) (lf 1925349)) (lf 3277107)) (node (node (lf 3288719377) (lf 6862900447727854010392) (lf 3288719377) (lf 3288719377)) (node (lf 122609439694991) (lf 1071934784022036494) (lf 122609439694991) (lf 122609439694991)) (node (lf 140203907735727) (lf 8781541981979301953572) (lf 140203907735727) (lf 140203907735727)) (lf 3178861))) (node (node (node (lf 1171471) (lf 1080953530968047640) (lf 1171471) (lf 1171471)) (node (lf 67624059232283) (lf 8043699237328807100446) (lf 67624059232283) (lf 67624059232283)) (node (lf 103366625961301253300994070) (lf 130851816718356) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 69827377979451) (lf 137452242026566) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 14563877013) (lf 918828892922937388) (lf 14563877013) (lf 14563877013)) (node (lf 1564857) (lf 1125988427461771284) (lf 1564857) (lf 1564857)) (node (lf 6241869909) (lf 14093533206) (lf 6241869909) (lf 6241869909)) (lf 3350935)) (node (node (lf 1351843) (lf 1117002669690388552) (lf 1351843) (lf 1351843)) (node (lf 58829979623499) (lf 108861046964236) (lf 58829979623499) (lf 58829979623499)) (node (lf 66527500509225) (lf 108861986488346) (lf 66527500509225) (lf 66527500509225)) (lf 3522881)) (node (node (lf 16174686377) (lf 7600770212876601507868) (lf 16174686377) (lf 16174686377)) (node (lf 5436465169) (lf 1071934784022134798) (lf 5436465169) (lf 5436465169)) (node (lf 1153054011731804336) (lf 409638) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 3342709))) (node (node (node (lf 10035389081661512728588) (lf 954852741669879836) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 8389107771) (lf 9298140892434703007788) (lf 8389107771) (lf 8389107771)) (node (lf 1777753) (lf 9076689878363098628116) (lf 1777753) (lf 1777753)) (node (lf 1144052860663316666) (lf 137454926381166) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 981886983952621714) (lf 963865988708352046) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1663171) (lf 311329) (lf 1663171) (lf 1663171)) (node (lf 8523604055) (lf 945863679390810134) (lf 8523604055) (lf 8523604055)) (lf 3326229)) (node (node (lf 57727112241189) (lf 1135020366734786638) (lf 57727112241189) (lf 57727112241189)) (node (lf 5167996997) (lf 8781316789903305113614) (lf 5167996997) (lf 5167996997)) (node (lf 1007723) (lf 7453376403172240179226) (lf 1007723) (lf 1007723)) (lf 3359055)) (node (node (lf 93091568025198314593337364) (lf 6862999529118679597084) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16174948497) (lf 9003056021156922195982) (lf 16174948497) (lf 16174948497)) (node (lf 139104664461493) (lf 135247849472038) (lf 139104664461493) (lf 139104664461493)) (lf 3375485)))) (node (node (node (node (lf 581647) (lf 810737552788455440) (lf 581647) (lf 581647)) (node (lf 93696104730989123407757334) (lf 8043744272225569259548) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48933972254741) (lf 8781343814799604269076) (lf 48933972254741) (lf 48933972254741)) (node (lf 139654621749462) (lf 1108000964973576230) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 46731190542357) (lf 954870333990141982) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228341807) (lf 9371927876426256826426) (lf 4228341807) (lf 4228341807)) (node (lf 16711884953) (lf 1098962979258581014) (lf 16711884953) (lf 16711884953)) (node (lf 115457138711704186634747966) (lf 1099009158747635762) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1302559) (lf 918834390481076278) (lf 1302559) (lf 1302559)) (node (lf 963883583378350274) (lf 1098993765584617505) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1056857) (lf 1108000964973576214) (lf 1056857) (lf 1056857)) (lf 3260709)) (node (node (lf 11142328850567662002190) (lf 1135043456478969976) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 100949364644900102929465358) (lf 738668407570071566) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1957999) (lf 134151425392676) (lf 1957999) (lf 1957999)) (lf 3473761))) (node (node (node (lf 42334217707533) (lf 774708756306296856) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416639157) (lf 8043600158137004769310) (lf 12416639157) (lf 12416639157)) (node (lf 1098997070630109380) (lf 909808493555662868) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 136905775325369) (lf 15972810802) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 47830836387863) (lf 954855490918711336) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819226783) (lf 1107974028549603342) (lf 12819226783) (lf 12819226783)) (node (lf 138003676356811) (lf 108856349081622) (lf 138003676356811) (lf 138003676356811)) (node (lf 9445881518900173848766) (lf 9076870049835984470086) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 999903581619609754) (lf 981891933633462330) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 14564270279) (lf 945832893064855564) (lf 14564270279) (lf 14564270279)) (node (lf 1597603) (lf 10335076378) (lf 1597603) (lf 1597603)) (lf 3391797)) (node (node (lf 7583703085) (lf 7896017195049270280216) (lf 7583703085) (lf 7583703085)) (node (lf 131405532684431) (lf 107761669537806) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203773255855) (lf 8781559996377811468324) (lf 140203773255855) (lf 140203773255855)) (lf 3244399))) (node (node (node (lf 43433863667727) (lf 734173611149213724) (lf 43433863667727) (lf 43433863667727)) (node (lf 94905178124558541550665754) (lf 8855419026968287068190) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 135804250415315) (lf 882786895388885012) (lf 135804250415315) (lf 135804250415315)) (node (lf 13946306041455445885018) (lf 134153975529546) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 32437673631771) (lf 981879287706239020) (lf 32437673631771) (lf 32437673631771)) (node (lf 1548473) (lf 1318934) (lf 1548473) (lf 1548473)) (node (lf 6241820749) (lf 16509747222) (lf 6241820749) (lf 6241820749)) (lf 3514795)) (node (node (lf 160532187643941) (lf 954875282128011340) (lf 160532187643941) (lf 160532187643941)) (node (lf 1486246157188956235) (lf 1098955282677383180) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 136905372803301) (lf 130852219371546) (lf 136905372803301) (lf 136905372803301)) (lf 3260741)) (node (node (lf 168229171789875) (lf 8855148809891132719132) (lf 168229171789875) (lf 168229171789875)) (node (lf 7583965257) (lf 8781532962685419290638) (lf 7583965257) (lf 7583965257)) (node (lf 2007157) (lf 14093533222) (lf 2007157) (lf 2007157)) (lf 3375481))) (node (node (node (lf 9731956877) (lf 1080953531236483100) (lf 9731956877) (lf 9731956877)) (node (lf 4094009373) (lf 9372026949020989390894) (lf 4094009373) (lf 4094009373)) (node (lf 5973401625) (lf 9224317874148572020756) (lf 5973401625) (lf 5973401625)) (node (lf 8389615733) (lf 891820483057057842) (lf 8389615733) (lf 8389615733))) (node (node (lf 51129237069845) (lf 1135002774548742190) (lf 51129237069845) (lf 51129237069845)) (node (lf 1459212463857270853) (lf 3355754529) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8523603999) (lf 909835981346619414) (lf 8523603999) (lf 8523603999)) (lf 3473689)) (node (node (lf 10920940896786848227366) (lf 1080980469741125716) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 5167947789) (lf 9529638926) (lf 5167947789) (lf 5167947789)) (node (lf 8255266891) (lf 9002920919765170602010) (lf 8255266891) (lf 8255266891)) (lf 3539279)) (node (node (lf 134702322458773) (lf 7527109337371195686940) (lf 134702322458773) (lf 134702322458773)) (node (lf 1522266157846528083) (lf 738671705165316116) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1135043461982617780) (lf 1098986069003108390) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 3473789)))) (node (node (node (node (lf 11342651537) (lf 918823943845543952) (lf 11342651537) (lf 11342651537)) (node (lf 16510337207) (lf 9371927859933582409756) (lf 16510337207) (lf 16510337207)) (node (lf 102762974726248130400632852) (lf 7231862348601457147924) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2039929) (lf 1108013059601661990) (lf 2039929) (lf 2039929))) (node (node (lf 1243039680132513813) (lf 1080953531370700830) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 4228309023) (lf 137449759055994) (lf 4228309023) (lf 4228309023)) (node (lf 67626206978075) (lf 11006148630) (lf 67626206978075) (lf 67626206978075)) (node (lf 140204578889967) (lf 7748524331441874059332) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 34636696870927) (lf 963870386754863158) (lf 34636696870927) (lf 34636696870927)) (node (lf 1646665) (lf 1126035157578367094) (lf 1646665) (lf 1646665)) (node (lf 1827025) (lf 1108013059601661974) (lf 1827025) (lf 1827025)) (lf 3457321)) (node (node (lf 104465417232526) (lf 8043483056850111528976) (lf 104465417232526) (lf 104465417232526)) (node (lf 114912858300559) (lf 8781388847497343172622) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129856700463) (lf 945846087204618276) (lf 62129856700463) (lf 62129856700463)) (lf 3162467))) (node (node (node (lf 95118293082253) (lf 837759151089598488) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416622761) (lf 7822257243650597011486) (lf 12416622761) (lf 12416622761)) (node (lf 1098997070629994644) (lf 1098959680723795988) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 136904835801273) (lf 111063828348996) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 47832447049751) (lf 1116985077504344104) (lf 47832447049751) (lf 47832447049751)) (node (lf 516157) (lf 88520618557460) (lf 516157) (lf 516157)) (node (lf 120410684874907) (lf 130849265991702) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056881) (lf 9076843030437243453514) (lf 1056881) (lf 1056881))) (node (node (lf 270367) (lf 1144016570873266234) (lf 270367) (lf 270367)) (node (lf 128107668906181) (lf 9002749775282748817420) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241445) (lf 945840589646381082) (lf 15638241445) (lf 15638241445)) (lf 3391803)) (node (node (lf 11879702701) (lf 6198817663272125448220) (lf 11879702701) (lf 11879702701)) (node (lf 8781587041621250719886) (lf 127552879132686) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1144045712696787118) (lf 9002956954059747770404) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3441009))) (node (node (node (lf 113811198828687) (lf 783715955829489692) (lf 113811198828687) (lf 113811198828687)) (node (lf 104466222637210) (lf 8043618178033072422952) (lf 104466222637210) (lf 104466222637210)) (node (lf 135804116164807) (lf 1098959680723894292) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204713140459) (lf 134154512400466) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 102815008792731) (lf 1144008874291871788) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515697) (lf 141302814277654) (lf 1515697) (lf 1515697)) (node (lf 6241755165) (lf 115454224252950) (lf 6241755165) (lf 6241755165)) (lf 3408145)) (node (node (lf 125906229502117) (lf 1117004868713644108) (lf 125906229502117) (lf 125906229502117)) (node (lf 129207314800843) (lf 9076842996352382992396) (lf 129207314800843) (lf 129207314800843)) (node (lf 132506789159081) (lf 891797393312727066) (lf 132506789159081) (lf 132506789159081)) (lf 3424585)) (node (node (lf 33538661834789) (lf 6862945485923151052828) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027448521) (lf 9076689875064563744782) (lf 14027448521) (lf 14027448521)) (node (lf 68727329169461) (lf 16509747238) (lf 68727329169461) (lf 68727329169461)) (lf 3473785))) (node (node (node (lf 14026940559) (lf 756694358199435294) (lf 14026940559) (lf 14026940559)) (node (lf 12685107373) (lf 9298113875234985246772) (lf 12685107373) (lf 12685107373)) (node (lf 8120901705) (lf 9076870022348193775636) (lf 8120901705) (lf 8120901705)) (node (lf 8389566525) (lf 945864778902454322) (lf 8389566525) (lf 8389566525))) (node (node (lf 85837127537679366701088780) (lf 900818892459933748) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 117111747322053) (lf 15570575464) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070879) (lf 1098987168514752534) (lf 14967070879) (lf 14967070879)) (lf 3391773)) (node (node (lf 15637881001) (lf 981902377450422358) (lf 15637881001) (lf 15637881001)) (node (lf 114912724033677) (lf 945833992576483342) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389533803) (lf 909817289648685092) (lf 8389533803) (lf 8389533803)) (lf 3293523)) (node (node (lf 1098981675319459988) (lf 8043618171436002656284) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 120410953392339) (lf 882786895388655636) (lf 120410953392339) (lf 120410953392339)) (node (lf 69827109511255) (lf 1071965570347876390) (lf 69827109511255) (lf 69827109511255)) (lf 3383707)))) (node (node (node (node (lf 11275534480) (lf 981874338628845584) (lf 11275534480) (lf 11275534480)) (node (lf 3825655833) (lf 8043555122140730982430) (lf 3825655833) (lf 3825655833)) (node (lf 119311307530389) (lf 8781388850795878055956) (lf 119311307530389) (lf 119311307530389)) (node (lf 113643749955258445950812216) (lf 1126030756914511910) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 117110136348821) (lf 774711505823563816) (lf 117110136348821) (lf 117110136348821)) (node (lf 8523341855) (lf 738668412871671822) (lf 8523341855) (lf 8523341855)) (node (lf 67626072694859) (lf 945846087204503574) (lf 67626072694859) (lf 67626072694859)) (node (lf 140204578824383) (lf 7748542346939895201862) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 86441664369572614550798358) (lf 1135007172595253302) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12101532535098593321030) (lf 666609712141336588) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1777825) (lf 1108019656671526934) (lf 1777825) (lf 1777825)) (lf 3457327)) (node (node (lf 130854635823246) (lf 5829873772398985314328) (lf 130854635823246) (lf 130854635823246)) (node (lf 122609439695047) (lf 882783596853903374) (lf 122609439695047) (lf 122609439695047)) (node (lf 140203907735787) (lf 1125990074983792676) (lf 140203907735787) (lf 140203907735787)) (lf 3309923))) (node (node (node (lf 94568470151309) (lf 927831143637172248) (lf 94568470151309) (lf 94568470151309)) (node (lf 16711622825) (lf 9150422816960100646942) (lf 16711622825) (lf 16711622825)) (node (lf 65426781003799) (lf 107762072190996) (lf 65426781003799) (lf 65426781003799)) (node (lf 9445854497302006923448) (lf 111063962566726) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 84628054252200188107210772) (lf 810742501865848876) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 499761) (lf 1071945231933227028) (lf 499761) (lf 499761)) (node (lf 999919527894007962) (lf 409622) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2105585) (lf 9076870068527682142312) (lf 2105585) (lf 2105585))) (node (node (lf 1319071) (lf 954873083104755784) (lf 1319071) (lf 1319071)) (node (lf 15638143177) (lf 909804095509151756) (lf 15638143177) (lf 15638143177)) (node (lf 1908841) (lf 1107970178647638042) (lf 1908841) (lf 1908841)) (lf 3408193)) (node (node (lf 11879686313) (lf 6715326497336932417564) (lf 11879686313) (lf 11879686313)) (node (lf 1712209) (lf 137448483930126) (lf 1712209) (lf 1712209)) (node (lf 132507192074449) (lf 9076843009546522525732) (lf 132507192074449) (lf 132507192074449)) (lf 3539313))) (node (node (node (lf 927837191354318991) (lf 878304192388087836) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1548349) (lf 8043618180232095678508) (lf 1548349) (lf 1548349)) (node (lf 1108007568621101266) (lf 9076680871163843870740) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 139105067032763) (lf 135255500439656) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 837756402579759250) (lf 900815593925050414) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 2105521) (lf 10805788698) (lf 2105521) (lf 2105521)) (node (lf 6376087631) (lf 135247849472022) (lf 6376087631) (lf 6376087631)) (lf 3522833)) (node (node (lf 30239724216359) (lf 963883580894396494) (lf 30239724216359) (lf 30239724216359)) (node (lf 1053962173398212802) (lf 6051198666989325418510) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1080992018976014504) (lf 1125984577425653786) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3244363)) (node (node (lf 64324987412517) (lf 9297933718055750565916) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948557) (lf 8781596013080202592270) (lf 16174948557) (lf 16174948557)) (node (lf 139104933028053) (lf 111055640870950) (lf 139104933028053) (lf 139104933028053)) (lf 3219847))) (node (node (node (lf 14027202705) (lf 810737553727979550) (lf 14027202705) (lf 14027202705)) (node (lf 12685058205) (lf 8043681238323460374586) (lf 12685058205) (lf 12685058205)) (node (lf 14564384969) (lf 738675003700232214) (lf 14564384969) (lf 14564384969)) (node (lf 1153060609606975676) (lf 1107994367903711282) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 86322065875085) (lf 963869287243235380) (lf 86322065875085) (lf 86322065875085)) (node (lf 1026937276696404162) (lf 108860308766770) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 17114587343) (lf 1044946171204288534) (lf 17114587343) (lf 17114587343)) (lf 3522845)) (node (node (lf 846773498580074636) (lf 1144031964036055126) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 112713499443340) (lf 1107963581577740302) (lf 112713499443340) (lf 112713499443340)) (node (lf 8389533773) (lf 1098968476816818212) (lf 8389533773) (lf 8389533773)) (lf 3359063)) (node (node (lf 65424767508519) (lf 9371783744745506291740) (lf 65424767508519) (lf 65424767508519)) (node (lf 963886882651390098) (lf 1044916484389912596) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1684415537923154006) (lf 945866977925742630) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 3506559))))) (node (node (node (node (node (lf 13020446866) (lf 756694357259911184) (lf 13020446866) (lf 13020446866)) (node (lf 65425170161703) (lf 8043708243428550230044) (lf 65425170161703) (lf 65425170161703)) (node (lf 64327135158341) (lf 6051225691885624573972) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204444672183) (lf 1044950569250865190) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 115459056894099) (lf 918823944785068062) (lf 115459056894099) (lf 115459056894099)) (node (lf 9298010295745849426076) (lf 8855419042361449857082) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 14564368537) (lf 945840589646282774) (lf 14564368537) (lf 14564368537)) (node (lf 69827243729007) (lf 1071984262045827122) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 846764701413228692) (lf 1144013272338382900) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 5839118407) (lf 1126008769299300422) (lf 5839118407) (lf 5839118407)) (node (lf 778321) (lf 1044950569250865174) (lf 778321) (lf 778321)) (lf 3522847)) (node (node (lf 846773498580074636) (lf 1117024659922944112) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 43435743043599) (lf 8781343811501069385742) (lf 43435743043599) (lf 43435743043599)) (node (lf 1639378441600843820) (lf 111061680865316) (lf 1639378441600843820) (lf 1639378441600843820)) (lf 3375457))) (node (node (node (lf 1155085) (lf 734172511369134104) (lf 1155085) (lf 1155085)) (node (lf 3825541145) (lf 7896017198347805163550) (lf 3825541145) (lf 3825541145)) (node (lf 119311307415701) (lf 81367216209940) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905775554745) (lf 13556596786) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 954862087519273109) (lf 900812295390167080) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12819292335) (lf 1071945231530573838) (lf 12819292335) (lf 12819292335)) (node (lf 122610245066955) (lf 311318) (lf 122610245066955) (lf 122610245066955)) (node (lf 9445881521099734106334) (lf 8781695123058330501190) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 122608365592731) (lf 954865386523361338) (lf 122608365592731) (lf 122608365592731)) (node (lf 128107132035271) (lf 8781316788803793485836) (lf 128107132035271) (lf 128107132035271)) (node (lf 1876163) (lf 7748371185964799000602) (lf 1876163) (lf 1876163)) (lf 3309875)) (node (node (lf 7583703087) (lf 8043492068447412797464) (lf 7583703087) (lf 7583703087)) (node (lf 131405532717199) (lf 1098956382188912654) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507191861423) (lf 9002902910864219226148) (lf 132507191861423) (lf 132507191861423)) (lf 3195245))) (node (node (node (lf 25840603766799) (lf 1116982327987077144) (lf 25840603766799) (lf 25840603766799)) (node (lf 67624193450011) (lf 8043708244528061857822) (lf 67624193450011) (lf 67624193450011)) (node (lf 103367511432038939215151126) (lf 134150351650836) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727732002907) (lf 115462277578826) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 14564139161) (lf 927836092177694764) (lf 14564139161) (lf 14564139161)) (node (lf 1564849) (lf 90170758299670) (lf 1564849) (lf 1564849)) (node (lf 6241869901) (lf 15570108438) (lf 6241869901) (lf 6241869901)) (lf 3416479)) (node (node (lf 1351717) (lf 1135017068199903304) (lf 1351717) (lf 1351717)) (node (lf 12175328519692063703115) (lf 111060070252556) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 1621361844068098120) (lf 111061009776666) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3547567)) (node (node (lf 16174686353) (lf 7822131141761518780444) (lf 16174686353) (lf 16174686353)) (node (lf 5436448841) (lf 1098956382189010958) (lf 5436448841) (lf 5436448841)) (node (lf 1153054011731607728) (lf 13153894438) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 3211639))) (node (node (node (lf 82209907429036952849072140) (lf 963859940924637212) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094074925) (lf 8043618181331607306286) (lf 4094074925) (lf 4094074925)) (node (lf 5973401685) (lf 8781559987581718446100) (lf 5973401685) (lf 5973401685)) (node (lf 1135045110511911098) (lf 135256305746036) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 1286173) (lf 981880387217866798) (lf 1286173) (lf 1286173)) (node (lf 1728707) (lf 1318950) (lf 1728707) (lf 1728707)) (node (lf 6376054815) (lf 1044942872669356054) (lf 6376054815) (lf 6376054815)) (lf 3375385)) (node (node (lf 57727649128485) (lf 1144027565989544014) (lf 57727649128485) (lf 57727649128485)) (node (lf 42336231399437) (lf 9002677718788222386190) (lf 42336231399437) (lf 42336231399437)) (node (lf 876619) (lf 7748524308352129875994) (lf 876619) (lf 876619)) (lf 3408207)) (node (node (lf 93091568025198314593222676) (lf 8043591149838238384156) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8855378520966094717072) (lf 9003083042754686468110) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 139104664330421) (lf 137447141163046) (lf 139104664330421) (lf 139104664330421)) (lf 3391869)))) (node (node (node (node (lf 319511) (lf 819744752043212816) (lf 319511) (lf 319511)) (node (lf 12752191671) (lf 8855419025868775440412) (lf 12752191671) (lf 12752191671)) (node (lf 64327403610133) (lf 738671705299648532) (lf 64327403610133) (lf 64327403610133)) (node (lf 139654621749430) (lf 1126015363751493670) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 46732801155093) (lf 963859941058854942) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228341791) (lf 9298113888429124780108) (lf 4228341791) (lf 4228341791)) (node (lf 9150562459341049888920) (lf 1107970178647539734) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 115457138711704186634616894) (lf 1108016358136594482) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 17044242358287) (lf 927841589735833654) (lf 17044242358287) (lf 17044242358287)) (node (lf 113263121064130) (lf 1108013059601661985) (lf 113263121064130) (lf 113263121064130)) (node (lf 729121) (lf 1126015363751493654) (lf 729121) (lf 729121)) (lf 3309861)) (node (node (lf 91277957943850287122137102) (lf 1144050655733727352) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100949364644900102929432590) (lf 7453223274187839537166) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856929839) (lf 135250937036836) (lf 62129856929839) (lf 62129856929839)) (lf 3490145))) (node (node (node (lf 42334217805837) (lf 783715955561054232) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416639145) (lf 7379535385880762466334) (lf 12416639145) (lf 12416639145)) (node (lf 972894631594852500) (lf 945837291111497748) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 136905641238745) (lf 16375513138) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 3691192343) (lf 963862690173468712) (lf 3691192343) (lf 3691192343)) (node (lf 17114325167) (lf 1125988427059118094) (lf 17114325167) (lf 17114325167)) (node (lf 122610245001371) (lf 111055640772630) (lf 122610245001371) (lf 122610245001371)) (node (lf 1056895) (lf 9076897071433748742214) (lf 1056895) (lf 1056895))) (node (node (lf 8191210140627843104910) (lf 1080966176089964602) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 15638012103) (lf 1107962482066112524) (lf 15638012103) (lf 15638012103)) (node (lf 128658162860194) (lf 84665751093274) (lf 128658162860194) (lf 128658162860194)) (lf 3424565)) (node (node (lf 3288670225) (lf 7896026202248525037592) (lf 3288670225) (lf 3288670225)) (node (lf 131406606491791) (lf 108861181181966) (lf 131406606491791) (lf 131406606491791)) (node (lf 1144046262788374734) (lf 9002920925262728740900) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3285391))) (node (node (node (lf 96217938927759) (lf 878288799225069596) (lf 96217938927759) (lf 96217938927759)) (node (lf 11585104751533025091610) (lf 9150566932148176764958) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 135804250415303) (lf 891794094777843732) (lf 135804250415303) (lf 135804250415303)) (node (lf 13946306041455445884986) (lf 135253487173706) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 50029859676187) (lf 1080958479508570156) (lf 50029859676187) (lf 50029859676187)) (node (lf 1548465) (lf 2105366) (lf 1548465) (lf 1548465)) (node (lf 8389369941) (lf 16778215446) (lf 8389369941) (lf 8389369941)) (lf 3547567)) (node (node (lf 160532187676709) (lf 963882481382768716) (lf 160532187676709) (lf 160532187676709)) (node (lf 1486246157188972619) (lf 1107962482066341900) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 136904835899593) (lf 134150754304026) (lf 136904835899593) (lf 136904835899593)) (lf 3293509)) (node (node (lf 168229171806259) (lf 9150296715071022415900) (lf 168229171806259) (lf 168229171806259)) (node (lf 5436416017) (lf 7748524301755060109326) (lf 5436416017) (lf 5436416017)) (node (lf 68727597867093) (lf 15570108454) (lf 68727597867093) (lf 68727597867093)) (lf 3408249))) (node (node (node (lf 97316511015053) (lf 1116982328255512604) (lf 97316511015053) (lf 97316511015053)) (node (lf 8389107757) (lf 7896026217641687826484) (lf 8389107757) (lf 8389107757)) (node (lf 5973385289) (lf 9003056024455457079316) (lf 5973385289) (lf 5973385289)) (node (lf 68727732084797) (lf 1098986069003108402) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 33537051025421) (lf 1144009973803499566) (lf 33537051025421) (lf 33537051025421)) (node (lf 178125984563269) (lf 108862456250406) (lf 178125984563269) (lf 178125984563269)) (node (lf 14967070935) (lf 945864778902454294) (lf 14967070935) (lf 14967070935)) (lf 3490073)) (node (node (lf 10920940896786848227364) (lf 1117009266760155220) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 114912724082885) (lf 78068681195534) (lf 114912724082885) (lf 114912724082885)) (node (lf 16846282987) (lf 11006165028) (lf 16846282987) (lf 16846282987)) (lf 3162451)) (node (node (lf 846777897163456660) (lf 7600896313666168111132) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 185823237144659) (lf 81366410772500) (lf 185823237144659) (lf 185823237144659)) (node (lf 1117027413064843444) (lf 1107993268392067110) (lf 1117027413064843444) (lf 1117027413064843444)) (lf 3506557)))) (node (node (node (node (lf 13490135185) (lf 927831143100301328) (lf 13490135185) (lf 13490135185)) (node (lf 1515577) (lf 6862945487022662680606) (lf 1515577) (lf 1515577)) (node (lf 102762974726248130400518164) (lf 7305649324896429572116) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 66528440393833) (lf 1126027458379579430) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 99516339658901) (lf 1116982328389730334) (lf 99516339658901) (lf 99516339658901)) (node (lf 8523341879) (lf 76974471168012) (lf 8523341879) (lf 8523341879)) (node (lf 52232909905947) (lf 90163309215766) (lf 52232909905947) (lf 52232909905947)) (node (lf 140204578889951) (lf 7748542345840383574084) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 52228882915343) (lf 981884785264377910) (lf 52228882915343) (lf 52228882915343)) (node (lf 57729259987013) (lf 78074720927756) (lf 57729259987013) (lf 57729259987013)) (node (lf 2105567) (lf 1099009158747635734) (lf 2105567) (lf 2105567)) (lf 3506473)) (node (node (lf 130854635831471) (lf 6862900443329807499280) (lf 130854635831471) (lf 130854635831471)) (node (lf 131405666967751) (lf 9002749776382260445198) (lf 131405666967751) (lf 131405666967751)) (node (lf 69826438094895) (lf 1044925280483164196) (lf 69826438094895) (lf 69826438094895)) (lf 3195235))) (node (node (node (lf 112710479126669) (lf 878304192119652376) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416622745) (lf 7896044219945569435678) (lf 12416622745) (lf 12416622745)) (node (lf 1761367) (lf 1107966880112754708) (lf 1761367) (lf 1761367)) (node (lf 9445854497302812360920) (lf 115461874925636) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 5838921751) (lf 1134999476013858856) (lf 5838921751) (lf 5838921751)) (node (lf 516153) (lf 882786895388745748) (lf 516153) (lf 516153)) (node (lf 138003407855771) (lf 134148203528214) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105599) (lf 9076870056433054236754) (lf 2105599) (lf 2105599))) (node (node (lf 270365) (lf 918844286085726280) (lf 270365) (lf 270365)) (node (lf 14564270277) (lf 9076536751577721241612) (lf 14564270277) (lf 14564270277)) (node (lf 16443547845) (lf 1044919782924927002) (lf 16443547845) (lf 16443547845)) (lf 3506491)) (node (node (lf 11879702697) (lf 6346391615862070296604) (lf 11879702697) (lf 11879702697)) (node (lf 8781650092566125297806) (lf 130851414065166) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1974385) (lf 9076743930354720194596) (lf 1974385) (lf 1974385)) (lf 3457393))) (node (node (node (lf 95668115996815) (lf 810737553593761820) (lf 95668115996815) (lf 95668115996815)) (node (lf 137451705696443) (lf 6862999537914772619308) (lf 137451705696443) (lf 137451705696443)) (node (lf 135804653068487) (lf 1107966880112853012) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204713140443) (lf 135254024044626) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 120407194837147) (lf 810743601377476654) (lf 120407194837147) (lf 120407194837147)) (node (lf 1515681) (lf 130852689133590) (lf 1515681) (lf 1515681)) (node (lf 8389369885) (lf 127550328553494) (lf 8389369885) (lf 8389369885)) (lf 3440913)) (node (node (lf 1026915284316102818) (lf 1135019267223158860) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 981897982156300482) (lf 9076870017950147264524) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 136904835670185) (lf 945840589646479386) (lf 136904835670185) (lf 136904835670185)) (lf 3457353)) (node (node (lf 33538661834773) (lf 8043537106642709839900) (lf 33538661834773) (lf 33538661834773)) (node (lf 16174948559) (lf 8560199055398266290190) (lf 16174948559) (lf 16174948559)) (node (lf 1675405039931916340) (lf 16778215462) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3506553))) (node (node (node (lf 114910844559503) (lf 774708756708950046) (lf 114910844559503) (lf 114910844559503)) (node (lf 12685107357) (lf 9150666023434607001652) (lf 12685107357) (lf 12685107357)) (node (lf 5973286937) (lf 9224443974938138624020) (lf 5973286937) (lf 5973286937)) (node (lf 114852675792889672658288700) (lf 1044943972181000242) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127663781805736280084) (lf 918833290969448500) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8412670172896167502018) (lf 15973228654) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14967038159) (lf 1107994367903711254) (lf 14967038159) (lf 14967038159)) (lf 3440925)) (node (node (lf 1044936280432255140) (lf 1080981569252753494) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 114362968260804) (lf 1044913185855029262) (lf 114362968260804) (lf 114362968260804)) (node (lf 8389484621) (lf 945846087204519972) (lf 8389484621) (lf 8389484621)) (lf 3342675)) (node (node (lf 9002857885867424645268) (lf 8855274910680699322396) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 118211795902611) (lf 891794094777614356) (lf 118211795902611) (lf 118211795902611)) (node (lf 69827109511223) (lf 1098987168514752550) (lf 69827109511223) (lf 69827109511223)) (lf 3408255)))) (node (node (node (node (lf 13423018128) (lf 1080953530431176720) (lf 13423018128) (lf 13423018128)) (node (lf 8120639543) (lf 6862972508620426952734) (lf 8120639543) (lf 8120639543)) (node (lf 134704470319301) (lf 9002749779680795328532) (lf 134704470319301) (lf 134704470319301)) (node (lf 113643749955258445145505848) (lf 1108019656671526950) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 810733705035423890) (lf 783718705078321192) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12819325111) (lf 88520215805966) (lf 12819325111) (lf 12819325111)) (node (lf 50033349713947) (lf 1044925280483049494) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204578693311) (lf 8560199086184591867974) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 86441664369572614550798350) (lf 1144014371850010678) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12101532535098593321028) (lf 6051198665889813790732) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1712289) (lf 1126035154961088534) (lf 1712289) (lf 1712289)) (lf 3162419)) (node (node (lf 1450033) (lf 6862891440528599253016) (lf 1450033) (lf 1450033)) (node (lf 131405532717255) (lf 891790796242862094) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507192090831) (lf 7748515306650433257508) (lf 132507192090831) (lf 132507192090831)) (lf 3342691))) (node (node (node (lf 112160656195725) (lf 954852741401444376) (lf 112160656195725) (lf 112160656195725)) (node (lf 16711622809) (lf 9297996769550045495326) (lf 16711622809) (lf 16711622809)) (node (lf 65427317907479) (lf 108861583835156) (lf 65427317907479) (lf 65427317907479)) (node (lf 9445854496202495295672) (lf 115462009143366) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10330573028833030774806) (lf 819749701120606252) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 466993) (lf 1098959680723755028) (lf 466993) (lf 466993)) (node (lf 1126021967331868826) (lf 13153894422) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3187075)) (node (node (lf 1319069) (lf 963880282359513160) (lf 1319069) (lf 1319069)) (node (lf 8560262142083443769540) (lf 1107962482066243596) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66528037642313) (lf 1125984577425555482) (lf 66528037642313) (lf 66528037642313)) (lf 3440961)) (node (node (lf 11879686289) (lf 6862900449926877265948) (lf 11879686289) (lf 11879686289)) (node (lf 5436465229) (lf 891790796242960398) (lf 5436465229) (lf 5436465229)) (node (lf 132507191877809) (lf 9003083054849314373668) (lf 132507191877809) (lf 132507191877809)) (lf 3178869))) (node (node (node (lf 113261375897743) (lf 900809546141335580) (lf 113261375897743) (lf 113261375897743)) (node (lf 4094124085) (lf 8855392013067104190508) (lf 4094124085) (lf 4094124085)) (node (lf 1108004270019068102) (lf 9224254823753788719124) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 140204578660539) (lf 137454523727976) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 981871590655615122) (lf 918829992434565166) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 9445588753034933305504) (lf 909815645750247450) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523604059) (lf 137447141163030) (lf 8523604059) (lf 8523604059)) (lf 3178773)) (node (node (lf 3691372583) (lf 981897979403911246) (lf 3691372583) (lf 3691372583)) (node (lf 1679437) (lf 666610812726706190) (lf 1679437) (lf 1679437)) (node (lf 1117020815994978472) (lf 7453367395972985421850) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3260747)) (node (node (lf 64324987412501) (lf 6715398554930970476572) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027432081) (lf 9076743918260092289038) (lf 14027432081) (lf 14027432081)) (node (lf 139104933028021) (lf 115454224252966) (lf 139104933028021) (lf 139104933028021)) (lf 3244411))) (node (node (node (lf 7674638256168252850316) (lf 819744752982736926) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16980091061) (lf 8043699252721969889338) (lf 16980091061) (lf 16980091061)) (node (lf 16711885015) (lf 84664945688598) (lf 16711885015) (lf 16711885015)) (node (lf 1153060609606975676) (lf 1044946171204288562) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 103914386186389) (lf 981883685752750132) (lf 103914386186389) (lf 103914386186389)) (node (lf 1026937276964839618) (lf 135247849472033) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 14966972575) (lf 1071967769371164694) (lf 14966972575) (lf 14966972575)) (lf 3359007)) (node (node (lf 103365905588388) (lf 1080983768276009050) (lf 103365905588388) (lf 103365905588388)) (node (lf 114362968211596) (lf 1125977980355657742) (lf 114362968211596) (lf 114362968211596)) (node (lf 8389533741) (lf 1107975676205776932) (lf 8389533741) (lf 8389533741)) (lf 3424599)) (node (node (lf 34638307680295) (lf 8043681221830785957916) (lf 34638307680295) (lf 34638307680295)) (node (lf 981901281160872082) (lf 1071938082556788756) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1684415537923153974) (lf 1044946171204288550) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 3539327))))) (node (node (node (node (node (lf 188431) (lf 774708755769425936) (lf 188431) (lf 188431)) (node (lf 65424633159703) (lf 8043735265026314502172) (lf 65424633159703) (lf 65424633159703)) (node (lf 46734814781461) (lf 693635709025861652) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775308983) (lf 1071972167417741350) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1220629) (lf 927831144039825438) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 9150566947541339553850) (lf 1564735) (lf 1564735)) (node (lf 16711885001) (lf 1044919782924828694) (lf 16711885001) (lf 16711885001)) (node (lf 69827243728991) (lf 1099005860212703282) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 846764701413228684) (lf 837769597188259894) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1468220762757857351) (lf 945866983227408458) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 761945) (lf 1071972167417741334) (lf 761945) (lf 761945)) (lf 3178789)) (node (node (lf 1433647) (lf 1135039058432458864) (lf 1433647) (lf 1433647)) (node (lf 61028197556239) (lf 738668406764765198) (lf 61028197556239) (lf 61028197556239)) (node (lf 1639371844128178220) (lf 127554355527716) (lf 1639371844128178220) (lf 1639371844128178220)) (lf 3408225))) (node (node (node (lf 24740957921293) (lf 734173610880778264) (lf 24740957921293) (lf 24740957921293)) (node (lf 8120639529) (lf 8043591150937750011934) (lf 8120639529) (lf 8120639529)) (node (lf 134704738771093) (lf 882786895388786708) (lf 134704738771093) (lf 134704738771093)) (node (lf 136905775456473) (lf 14093533234) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 2080579607) (lf 918826693899681832) (lf 2080579607) (lf 2080579607)) (node (lf 12819292319) (lf 1098966829294845966) (lf 12819292319) (lf 12819292319)) (node (lf 138003676356819) (lf 3355754518) (lf 138003676356819) (lf 138003676356819)) (node (lf 9445881521099733975230) (lf 9076843028238220197958) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 855771900802187406) (lf 963872585778118714) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 14027399367) (lf 9002677717688710758412) (lf 14027399367) (lf 14027399367)) (node (lf 1876131) (lf 8781388854094412939290) (lf 1876131) (lf 1876131)) (lf 3326259)) (node (node (lf 3288703017) (lf 8855211858086892765208) (lf 3288703017) (lf 3288703017)) (node (lf 131406606491847) (lf 1107963581577871374) (lf 131406606491847) (lf 131406606491847)) (node (lf 140203773485263) (lf 9076689887159191650340) (lf 140203773485263) (lf 140203773485263)) (lf 3244397))) (node (node (node (lf 43432789811215) (lf 1134996726496591896) (lf 43432789811215) (lf 43432789811215)) (node (lf 67623924949019) (lf 8043735266125826129950) (lf 67623924949019) (lf 67623924949019)) (node (lf 103367511432038939215052822) (lf 135249863294996) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727731871803) (lf 127556905664586) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 972878685320454292) (lf 954857689941966892) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 1564833) (lf 10804838422) (lf 1564833) (lf 1564833)) (node (lf 8389369947) (lf 15972810774) (lf 8389369947) (lf 8389369947)) (lf 3449251)) (node (node (lf 29140078370853) (lf 1144024267454660680) (lf 29140078370853) (lf 29140078370853)) (node (lf 1486237360290627659) (lf 130851279847436) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1621361844068098088) (lf 115459056353306) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3178821)) (node (node (lf 32439284441139) (lf 7895918118056491204636) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965261) (lf 1107963581577969678) (lf 7583965261) (lf 7583965261)) (node (lf 9445818464106941382832) (lf 13288128550) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3252619))) (node (node (node (lf 10035389090458612408334) (lf 981874339434151964) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 4094074909) (lf 9297996778346138517550) (lf 4094074909) (lf 4094074909)) (node (lf 5973401673) (lf 8781596016378737475604) (lf 5973401673) (lf 5973401673)) (node (lf 1144052309766652090) (lf 137455329034356) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 15944730714125) (lf 1080959579020197934) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613893) (lf 1056806) (lf 1613893) (lf 1613893)) (node (lf 8523604047) (lf 1098986069003108374) (lf 8523604047) (lf 8523604047)) (lf 3408153)) (node (node (lf 57728185999397) (lf 963886879429279828) (lf 57728185999397) (lf 57728185999397)) (node (lf 51132458688525) (lf 738668406630432782) (lf 51132458688525) (lf 51132458688525)) (node (lf 8255299691) (lf 9224263834251578359834) (lf 8255299691) (lf 8255299691)) (lf 3440975)) (node (node (lf 134702591025301) (lf 6863008536317934354460) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728595) (lf 9076870019049658892302) (lf 1728595) (lf 1728595)) (node (lf 1135043461982748884) (lf 909834881834975270) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 3416479)))) (node (node (node (node (lf 581655) (lf 837759150552727568) (lf 581655) (lf 581655)) (node (lf 135252682408119) (lf 9150566931048665137180) (lf 135252682408119) (lf 135252682408119)) (node (lf 64327672045589) (lf 90169885884436) (lf 64327672045589) (lf 64327672045589)) (node (lf 136356019486902) (lf 1071984262045827110) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 46732801187861) (lf 981874339568369694) (lf 46732801187861) (lf 46732801187861)) (node (lf 8523341883) (lf 88520216551438) (lf 8523341883) (lf 8523341883)) (node (lf 1794139) (lf 1125984577425457174) (lf 1794139) (lf 1794139)) (node (lf 115457138711704186097745982) (lf 1108019656671526962) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 34636696870935) (lf 927848737836482614) (lf 34636696870935) (lf 34636696870935)) (node (lf 117661167575234) (lf 1126027460996972648) (lf 117661167575234) (lf 117661167575234)) (node (lf 106390194915959185433296928) (lf 1071984262045827094) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3326245)) (node (node (lf 131403519221903) (lf 5829873768000938803216) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912858300615) (lf 7748371179367729233934) (lf 114912858300615) (lf 114912858300615)) (node (lf 69826572574799) (lf 137449960325156) (lf 69826572574799) (lf 69826572574799)) (lf 3514795))) (node (node (node (lf 1207006483456327693) (lf 810737553325326360) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 12416639129) (lf 7527109338470707314718) (lf 12416639129) (lf 12416639129)) (node (lf 1098997070630109332) (lf 1044916484390043668) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 136905641238713) (lf 16509747250) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 47832447000599) (lf 981877088682983464) (lf 47832447000599) (lf 47832447000599)) (node (lf 17114325151) (lf 738678859507204116) (lf 17114325151) (lf 17114325151)) (node (lf 138003676356763) (lf 115454224154646) (lf 138003676356763) (lf 138003676356763)) (node (lf 1056893) (lf 8781596046065551425610) (lf 1056893) (lf 1056893))) (node (node (lf 999903581619609742) (lf 1116994973108994106) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 128107132035269) (lf 84671790792716) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443580645) (lf 882790193923670042) (lf 16443580645) (lf 16443580645)) (lf 3359031)) (node (node (lf 7583703081) (lf 8043618169236979400728) (lf 7583703081) (lf 7583703081)) (node (lf 8781650092566125297862) (lf 111060204470286) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1144046262788374702) (lf 9224281854147646013476) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3375473))) (node (node (node (lf 113810124972175) (lf 756694358065217564) (lf 113810124972175) (lf 113810124972175)) (node (lf 138001394393243) (lf 9298140884738121613342) (lf 138001394393243) (lf 138001394393243)) (node (lf 122609976631495) (lf 945837291111596052) (lf 122609976631495) (lf 122609976631495)) (node (lf 13946297033705294348346) (lf 137452510462026) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 50031738724379) (lf 1116987276527599660) (lf 50031738724379) (lf 50031738724379)) (node (lf 1548449) (lf 108862456250390) (lf 1548449) (lf 1548449)) (node (lf 6241820701) (lf 108856349179926) (lf 6241820701) (lf 6241820701)) (lf 3326221)) (node (node (lf 99517413531813) (lf 981896879892283468) (lf 99517413531813) (lf 99517413531813)) (node (lf 120410416455883) (lf 9076680866765797359628) (lf 120410416455883) (lf 120410416455883)) (node (lf 136905372803273) (lf 135250265948186) (lf 136905372803273) (lf 136905372803273)) (lf 3342661)) (node (node (lf 1482805) (lf 9297870667660967264284) (lf 1482805) (lf 1482805)) (node (lf 7583965201) (lf 8560181040999756775438) (lf 7583965201) (lf 7583965201)) (node (lf 68727597867061) (lf 15972810790) (lf 68727597867061) (lf 68727597867061)) (lf 3424633))) (node (node (node (lf 114908697059469) (lf 1134996726765027356) (lf 114908697059469) (lf 114908697059469)) (node (lf 8389107741) (lf 8043618184630142189620) (lf 8389107741) (lf 8389107741)) (node (lf 8120901717) (lf 9076843000750429503508) (lf 8120901717) (lf 8120901717)) (node (lf 8389615709) (lf 1107993268392067122) (lf 8389615709) (lf 8389615709))) (node (node (lf 51129237069837) (lf 819754099167117364) (lf 51129237069837) (lf 51129237069837)) (node (lf 178126521434181) (lf 137449758998566) (lf 178126521434181) (lf 178126521434181)) (node (lf 14967070927) (lf 1044943972181000214) (lf 14967070927) (lf 14967070927)) (lf 3522841)) (node (node (lf 15637749925) (lf 1135023665269669972) (lf 15637749925) (lf 15637749925)) (node (lf 114912724082829) (lf 891790796242731022) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943819) (lf 90163309232164) (lf 16040943819) (lf 16040943819)) (lf 3227987)) (node (node (lf 1098981675520925860) (lf 7822257242551085383708) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 185823505580115) (lf 9932292116) (lf 185823505580115) (lf 185823505580115)) (node (lf 1135041811574325428) (lf 909835981346619430) (lf 1135041811574325428) (lf 1135041811574325428)) (lf 3539325)))) (node (node (node (node (lf 13490266257) (lf 954852740864573456) (lf 13490266257) (lf 13490266257)) (node (lf 3825655861) (lf 8043537107742221467678) (lf 3825655861) (lf 3825655861)) (node (lf 119311307530437) (lf 7453223277486374420500) (lf 119311307530437) (lf 119311307530437)) (node (lf 66528440393817) (lf 1099009158747635750) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 117108525703317) (lf 1134996726899245086) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243487) (lf 76974471397388) (lf 4228243487) (lf 4228243487)) (node (lf 52232909840411) (lf 891802890870751254) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204578889919) (lf 9224281871739832057924) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 52231030431771) (lf 1080963977066709046) (lf 52231030431771) (lf 52231030431771)) (node (lf 57730333745221) (lf 8781289767206029213708) (lf 57730333745221) (lf 57730333745221)) (node (lf 1826977) (lf 1108016358136594454) (lf 1826977) (lf 1826977)) (lf 3522857)) (node (node (lf 130853696299150) (lf 8043492064049366286352) (lf 130853696299150) (lf 130853696299150)) (node (lf 114912858267791) (lf 9529769998) (lf 114912858267791) (lf 114912858267791)) (node (lf 13503584177088541573198) (lf 1071946878650040356) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 3228003))) (node (node (node (lf 112711552868493) (lf 900809545872900120) (lf 112711552868493) (lf 112711552868493)) (node (lf 16711622837) (lf 8043618172535514284062) (lf 16711622837) (lf 16711622837)) (node (lf 65426781003847) (lf 1125981278890672148) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445854497302812360888) (lf 130855037943876) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1253401) (lf 1144006675268616232) (lf 1253401) (lf 1253401)) (node (lf 516145) (lf 909815645347594260) (lf 516145) (lf 516145)) (node (lf 138003407790235) (lf 135247849373718) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105597) (lf 9076897078030818508882) (lf 2105597) (lf 2105597))) (node (node (lf 270361) (lf 918844288233209928) (lf 270361) (lf 270361)) (node (lf 15638012101) (lf 9395552268) (lf 15638012101) (lf 15638012101)) (node (lf 16443547813) (lf 1071941381091803162) (lf 16443547813) (lf 16443547813)) (lf 3350935)) (node (node (lf 11879702673) (lf 6420178592157042720796) (lf 11879702673) (lf 11879702673)) (node (lf 8781650092566125265038) (lf 134149948997646) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584211049) (lf 9224317882944665042980) (lf 7584211049) (lf 7584211049)) (lf 3482023))) (node (node (node (lf 113260302041231) (lf 819744752848519196) (lf 113260302041231) (lf 113260302041231)) (node (lf 137451571470490) (lf 7822230229749414133804) (lf 137451571470490) (lf 137451571470490)) (node (lf 9076798002144061571270) (lf 8781532965983954173972) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204713140411) (lf 137453047332946) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 120409073885339) (lf 819750800632234030) (lf 120409073885339) (lf 120409073885339)) (node (lf 2105529) (lf 134151224066070) (lf 2105529) (lf 2105529)) (node (lf 1826911) (lf 130849266090006) (lf 1826911) (lf 1826911)) (lf 3457297)) (node (node (lf 1026919682362613922) (lf 1144026466477916236) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1053955576194228418) (lf 9076897039547911536652) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1117024664621449416) (lf 1098962979258777626) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3539273)) (node (node (lf 64325524299827) (lf 6862963500321660567580) (lf 64325524299827) (lf 64325524299827)) (node (lf 14027448465) (lf 8781559984283183562766) (lf 14027448465) (lf 14027448465)) (node (lf 1675407238955171892) (lf 107756703334438) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3539321))) (node (node (node (lf 11879456909) (lf 878296495940796446) (lf 11879456909) (lf 11879456909)) (node (lf 16980091067) (lf 8043618185729653817398) (lf 16980091067) (lf 16980091067)) (node (lf 8120901657) (lf 9076897043945958047764) (lf 8120901657) (lf 8120901657)) (node (lf 139105067245757) (lf 1071965570347876402) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 85837127663781805736280076) (lf 927840490224205876) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 954875284611965122) (lf 16778535034) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 17114587351) (lf 1126008766681628694) (lf 17114587351) (lf 17114587351)) (lf 3473693)) (node (node (lf 1417261) (lf 1117010366271782998) (lf 1417261) (lf 1417261)) (node (lf 936861435992506508) (lf 1071934784021905422) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8389484589) (lf 1044925280483065892) (lf 8389484589) (lf 8389484589)) (lf 3391829)) (node (node (lf 1499191) (lf 9150422815860589019164) (lf 1499191) (lf 1499191)) (node (lf 120410953375891) (lf 909808493555531796) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528440148023) (lf 1107994367903711270) (lf 66528440148023) (lf 66528440148023)) (lf 3441023)))) (node (node (node (node (lf 13423149200) (lf 1116982327450206224) (lf 13423149200) (lf 13423149200)) (node (lf 3825639465) (lf 8043564129339985739806) (lf 3825639465) (lf 3825639465)) (node (lf 117112149942421) (lf 9076536755975767752724) (lf 117112149942421) (lf 117112149942421)) (node (lf 113643749955257345633878072) (lf 1126035154961088550) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 954848893111279762) (lf 810740302842593320) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12819325103) (lf 10805690382) (lf 12819325103) (lf 12819325103)) (node (lf 67626072694811) (lf 1071946878649925654) (lf 67626072694811) (lf 67626072694811)) (node (lf 140204310388959) (lf 9224281872839343685702) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 86441664369572614550765582) (lf 900822190994817082) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 114912455614661) (lf 666609713215078412) (lf 114912455614661) (lf 114912455614661)) (node (lf 1153043564894748832) (lf 738675003834531866) (lf 1153043564894748832) (lf 1153043564894748832)) (lf 3195187)) (node (node (lf 3288719405) (lf 8043483061248158040088) (lf 3288719405) (lf 3288719405)) (node (lf 113813078204559) (lf 909805195020779534) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507192090799) (lf 9002893903664964468772) (lf 132507192090799) (lf 132507192090799)) (lf 3178857))) (node (node (node (lf 112161729937549) (lf 963859940656201752) (lf 112161729937549) (lf 112161729937549)) (node (lf 9150418326558640242840) (lf 9371783745845017919518) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 65426780905495) (lf 111060607123476) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056315) (lf 130855172161606) (lf 2056315) (lf 2056315))) (node (node (lf 10330573028833030774804) (lf 837764099630121004) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 96718788214909369626001440) (lf 1107966880112713748) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1126021967331803290) (lf 13288128534) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3252619)) (node (node (lf 1319065) (lf 981894680869027912) (lf 1319065) (lf 1319065)) (node (lf 1663051) (lf 9395650572) (lf 1663051) (lf 1663051)) (node (lf 66528037642281) (lf 10335174682) (lf 66528037642281) (lf 66528037642281)) (lf 3473729)) (node (node (lf 16174686381) (lf 7379409283991684235292) (lf 16174686381) (lf 16174686381)) (node (lf 5436465225) (lf 909805195020877838) (lf 5436465225) (lf 5436465225)) (node (lf 132506789224625) (lf 9076870031144286797860) (lf 132506789224625) (lf 132506789224625)) (lf 3277173))) (node (node (node (lf 1187857) (lf 918823944650850332) (lf 1187857) (lf 1187857)) (node (lf 4094124077) (lf 9298113870836938735660) (lf 4094124077) (lf 4094124077)) (node (lf 1108007568621101254) (lf 8781541973183208931348) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 1144052860663447770) (lf 134156391448686) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 981886983952629915) (lf 927837191689322542) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1614019) (lf 90168610832420) (lf 1614019) (lf 1614019)) (node (lf 6376087583) (lf 891820483057057814) (lf 6376087583) (lf 6376087583)) (lf 3277077)) (node (node (lf 1384489) (lf 1080977171206242382) (lf 1384489) (lf 1384489)) (node (lf 44535388921925) (lf 81373390077966) (lf 44535388921925) (lf 44535388921925)) (node (lf 1925227) (lf 7748515301152875118618) (lf 1925227) (lf 1925227)) (lf 3293515)) (node (node (lf 64324987297813) (lf 6862972507520915324956) (lf 64324987297813) (lf 64324987297813)) (node (lf 16174948553) (lf 9224317870850037137422) (lf 16174948553) (lf 16174948553)) (node (lf 136905641074869) (lf 130849266090022) (lf 136905641074869) (lf 136905641074869)) (lf 3277179))) (node (node (node (lf 10403094675) (lf 837759151492251678) (lf 10403094675) (lf 10403094675)) (node (lf 12684992669) (lf 8043708259921224646714) (lf 12684992669) (lf 12684992669)) (node (lf 14564384921) (lf 10334978070) (lf 14564384921) (lf 14564384921)) (node (lf 140754468946108) (lf 1071967769371164722) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 103914386186381) (lf 1080962877555081268) (lf 103914386186381) (lf 103914386186381)) (node (lf 1630279) (lf 945863679390810145) (lf 1630279) (lf 1630279)) (node (lf 17114587295) (lf 1098989367538040854) (lf 17114587295) (lf 17114587295)) (lf 3440927)) (node (node (lf 96768634421388) (lf 1117012565295038554) (lf 96768634421388) (lf 96768634421388)) (node (lf 1695823) (lf 6051225688587089690638) (lf 1695823) (lf 1695823)) (node (lf 7583932461) (lf 1125990074983694372) (lf 7583932461) (lf 7583932461)) (lf 3539287)) (node (node (lf 30239992635415) (lf 7822338307344378200092) (lf 30239992635415) (lf 30239992635415)) (node (lf 981902380672499858) (lf 1098959680723664916) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1684412239320891446) (lf 1071967769371164710) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 734170311808974864))))))
set_option maxRecDepth 524288 in
private def p40350 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xffe17283fe86b70b8c1ad40c7827e031a1aac2e306a90d6617183588d031adc340463d8d7218f2355c6b50d5518ee35c863a8c731ae431c46378d7218da31ac6b90c6905560a1815482af050c0ab415982860562094c13b025104b609d812c8d531ad435446a78d6a1a9a352c6b50d4919fe35b867e8cf71adc33d46798d6e19e27c1c2df1f053f0e09f8fc29d8305ac39ec2bf0e7a1c463e887108f9f19a43324743857e143c3e787428e731ce415f47ab857e1d143a143b980d600fa188c2e107560c421d9c5211d821eaa0cdc3b90a260eca0cbc197058a066a3f9c3631dc91c663f987189fbf091c2b18edc8f931eb43e447df8f5a1f7a777ceef03951f763e387aa8d7f159c34286518ca21afc3ee4fdd893e1e663cc83f09fb707fc76e479d8f3a14827ecc31505d9298e52d864314c53f5e0238049143d3ebe09a808b044a02fa377cfaf0ddd3f562f0852c9fa706f403e4fd189e21aaa7e7c0c101413f36141867e9e930f447a446fd823a1bf43f986d10de2019415d80f69f970f6428f45b98d6616e27e4c3e100f919f62f2867c9f8f1adc11b85dd0c71042609e81089f8b3e3c3724f838a623e0a7e1c22f1f693f0623d84f507a6147a7dfc54f0aa2007a36bc50f0dae047a6adc0d10c8e071c6ad431988da0ba418c4fbd88d602ac05d4fbb826a09ac01380f89f73076c0ef8c4c9f6f0b94040842107f93ed623f80c69f670de417b4fb1844e05b236dc6db1f5f1d143ab4f8d8116133c7c64fad8f721b663c786d89f5706c41e78064951714bc29647958a6e1e52528c57d11a528fe09b822908ee02ec7cc861e94271fb437cc78f0df127ee191802093a328fc50989fb01a2274251fca51147e0334545470585e60df2366c6cd0e09294606780cb14a13de609a8f7901e93dd613784d50cea3dd430d4fa9826e13540448f968e271edc3894f8d826e3e327d3c2bf017a1cf4374c7d10dd13e9639e82be9ec33d8415f4fa385e610ca7d0c137017e01a47cfc6e90fa21b52397c7f30e5d3e7679e80f69f3708a430d80bf1f331f54376c78f0dd93e5e13780f89f2b02041fd4f938a1e0194364878a8daf3e3c3c246c98d921b5a7c8c7af1f1f1fcc37e4f8d817e1bcc07c471f8e3e1f163ed87c49df70fb477d81c88e5b1cb40f14f8b8aae05d27c4c30305dd3e1e04d85e69f0b3db41764f83866e0be27c0c2f11edb3db40a54f7f8d9a1b6a794c1351e513df60fe8f169ef71d1c17847938f261482771c5211dc60d227bcc0bf0de71bcc3f386e68f6b1b243da47558fa61edc3aa47b38ea61f443d94f77810e10ca38bc6cd0e2d3dd63e687e58fce1f927b9c5cd08de133430f8f7188261ddc3e64f6f8a421af43c94f6d8e1a1d363c1874c8e5b1cb43e887e89ed71b343774f6985da1d1e29087470fb21e4a7b3c25501c53d96041800493b71ad427d851e93af275c131825f13b5275e4eb826d13f13d8e15f861d1ec31b1c39e4f5f85c20c427aecf3d01f11e36287878d08293d6e35684c30c923d5e2878f570d193d662878f1d1eaf3cd43c24f4f827a3d3a3f8c7f10fe61f8a7aac13d04ea0a7416e4f5387f612ea7a8c2d30586064a7a7c4ef0a3d3d36240842e9e870b7c1e984ef1e86147c1a7848105f9172635d83df0b91145628a851705b93d2e35d85c89e930d3c1d84f4780fe027239dc73b057d16662db85989e870f4c7a1851e9e8b0d3c1bc42fb85be0bea79bcf37057d3d0e19083b09e830b8400241e1842e078279fc1ff186926c635686b113611f3e36687908d8f1b1c3e74f3d8a1e1bcc3f387868f1b1e1c3bbc7e70eed1b2e365878d0a1d36d66d384391b693cee28883b09e73085c2fc82bf1e3a3cde39c8f358fe61fc26dbc34f097536be6db849d1b5d1cae3f3872a9e67121c31d4f31848e3882797c53105f53cb62aa863c9e5706ec13c814f02f5078613381e09e5303e40f286f51e4f1f443964f25829e142613c81ee83c3071c144850903c13c8e13c81bb05b9049e09d812695d32b9457482dc8edf1d6c3b746918d5a138c3484f218d261842398c7f30e613c7e2b6852c86170b841854f1d8d5a1a4278dc6af09aa0afc07c873b1e331f9c3794f178d6616e415f87b50f6e1cfa78ac7c70fb93c4e29b852c8ef71fcc3bd47738f5e1d8e3f987628d831dcc2eb86c10f811e8e3ec87a28f2b07ac0ac46c58f2a1482284c72b0e5a1b14363873b0dea0afc28480f88ea31e0c3a84f118aca3b723adc7c70eb53c3e3a387d90e391c3e2028efe8d871b0c387470785c60dc417e46bd8d7a1c1c0a64f0d82fa0102785c3ef1e130bc4783cec70ed91b763ec86dc9e0b10d41f84f0383963bec1f74f018f061dca3ccc7990a413bfe29083ef0f331e643b8c7ad0ee13b563cc8ed49dfb0fc40e68efb8ee61e0c3924ef984023b762908edd03993bde07380929deb08040e64ef38f321482778c14d1ddf1c74776c7d90e0d3bae7738ee99dba1482773c1db03953b962b28ed09dc73b043ad4ee183ba3b7e29081cb1dbb1e64391c7ad0e453b6e1ae8ed09db33b3c1a64ec99d920bb23afc7830ebd3b5e1b1834a9dab15842904ed386c63b461a58ecf8d7e1d6a766c3631d970d2c1788ec98eb23b1e3ec87469d8b01ac02c4ec385e60dd2566c00d15991afe35f87978f2e1482760c7c70f2d3afe03583789d7b0f2c0d785410b71) (ReplayFast.packedGroup 6 0x1874566c5b90b331ed43e942db8f2e1d6c779877105b60d121d9c0e50dba024a16dc37f1e0a3d7a16bc3b30b310b4654480cb14210b2616d82d705a20b245668ae8a1bb183422d46db8db60c6a86dceed0295436624e83eea1af1b1c3c34a5d8e4607220a9ca7102a62972767cecf0689435607d8040a1a70d8c176874d0aca1482868c3ef0eda1dc47638ef30af20bc20a4c5410291433e07d807f0145433651a8a29015e268a865c37106ad43260be803aa18f159477150c58ce61d0a7d7c2031f5d430e08480da9f3b04d4135802d1f3943060a7817ca17f077c0a550bd8e4e3b9a85dc35d05d942e683082ee87d741841f550b7916222dc2c8889ca16b23b42c788e6a1671f943c250b1880242be3a382eea15b126c1f845fd8c2a1a142fe87c91de53ba677481c8a1570d3c25c50a98c821f627b4c3151ed1429e2d586aaa14b04e43c487870d921ba403382bd017d428e081810704f60282850c1b90b89427e155812ca13b12d404183fca13708bc10745ff8c2617fa84cc75b0691425e27d83ae95a70c4c1874ad195a62b4416e509584c6424e33a87e50e7541361b1904c82df14cc0b7832d20ca055418681bf205942461508252a11f12d404183fe96db081c5b6500182ee4002735c0111cd542361298666a117080c0e64f6585ca3d92844c4b50ccd421e186847b08b542161c687730b71420e2f28664a10310142eb507f87b63d2a83ec405186541ee1b48363167141e624280c6a0ef06fc2e250758ce6131c3a14ed7893a3b5a839c3d5061941c679b868e869b12743cb85210eb63c041a64f759eea3c8a837c4351ebd41b62d881c500b141ae3ac8ec71ee541a6618807f1a6d419e619807f1a714196299816f065a156a831c3ed20c30c4c21a830ea0bf0cdc7924fe586c63f92787cf0f039541761fe83fb0892410a82dc66720b3197c82bc2770d01415613e8680a0a708c431c504fa09e00f2828c3250619084e489821184260b0c108504f84fe05f2826c34b091e0ff420082f09dbb080c76e504b883a0bea824c3250652410c1ff844f0a3d40f61b1903ca07f14d481f4f5d86263d72823c089017d41162ad8557047618e2821c4a70a3d410629a82f8a07f107417e503d8a4240ee3a68fe5a0260dfc7f2406d80da00ea81cc1e70bd940de76382eca06b15b4545503387063b8a818c3db0b8940be2ab902d87aa1712815c5b70a9140a620483eca04f080c806403185da00c4367874e9d933d7c187837f06263b22812c1b70329408e19182faa04308a43a1501f863e0c3280ec0111b450c1e1c18306a0370cb418650198e060afa39ac7030e6907ee10281fb0e85405e196830ea02b1da43c4501386c63b8a808c47d0c71403e399873aa01b076c0e4500b886a4026191830ea00f01ac00f500586c60d241bf830d06263ca2801c323061940060af81549fff18542ea4ff984a23fe27adcf5b0a413ff63da85b89ff70d8c24e8ed084a3093c1284ff98ada199c332869b0cee0b727fbc1dd0391094612882dc9feb122c05047cd8f9a1f9433a4ff3854e04ba7f8c1cf0bd93fbe21b843b192d3d767ae830c9fdb070c7a54feb86c6101c178434d9e460d347bac4351ee93fa624e830d061e0dfc21a834d0ede3c8a7f3cf010e193f96186831305d93f8e1d5830c9fc30a043404efb8812077477d4fd386260dfc1864fd186ba100417b4fbd880e3c22778cef103913b2676483489f6718547d7c6c50f8a17fa7cdc56d05c23c4a7cbc6cb0ff53e36189830c9eeb0dfc7af4f7386c60bc27aec37f06913d6e78083ec9e731dbc1a54f099e120fb2789c1431e253cb603f80fb01c13ca61b182ec9e4712741f846fd826a1bf278dc2951e7128fe09a8f5c8fcf0a3c7ad47db85be3eca3ecc6af1ee91f461338f288f8f1ac47cd47bf826a3c6a0f0c13503c11ef62388f8c8f6f1abc7b947ad88e23eba3d3c6b1147d0c661e283188f1f04dc7de4783826a3e5a3a2c2331e451cde116820c8d731ae4796461f8d62187a30ec6b10c3903de09a80f681eb04d407a40f1826a03c2079c13501e503e609a80f88d1b1ab4346468f8d5a1a3a345c6ad0d15018609c806080c704e4031461b8d62186a034c13900d1019609c8064817f04dc05f40bb826e02ea05cc137017102f609b80bc8ceb1abc33a46fb8e8a1bea381c78f0e051c9e39b87268dc71cdc37146cf8e6e1b3a370c7830dc11da63db87688e371edc38d477d8fa21df23bcc7d10ef11d4e3e887528f031f9c3c047338fce1cca3d0c7ad0f7d1b7e3d686de8f3f1f1c3d3479b8fb61e823c8c7d90f791e2e3ec879e8a431e6c290450f8f22143a3c4c78b0a1d1e1e3c4850e8f0b1e1c28747418f0a143a15fc741057d1cfe39f82be9e930b7c002411b8266046a08ec13302390466099811880cf04e4033411f8266047a35bc4ef1e911ad635a8fd08cfb1adc33e4f338d723cca7e6c6b71f993f260a08fd29f6b05047e44fab827e3ed27cac1391f553cbe1728f949e4b0b7c79746bb84663c92082c13d02090be616f82f880fb050403e4103827a040a083c13d020d0d5e1718356825f04ec097412b827604aa2e3c6bb0b8d171635d85c48b871aec2e145c18d76170217bc2df05ed0bf616f82fc87f70b941fd43f985ca0fe275ec6b31d790bd616f82f4861f0b84187430d85c20c321fec2e507f9)) (q (ReplayFast.packedGroup 6 0x1eac089810f048b3e5407380ba8487050409d8131048609144d280cb149a293c4cb8a631495267e0a08131027a04fc4f98a11141e264c4cf8a0d04860914531c6af045211dc0d887ab13bb1f5c337c66b0c35082631f8517058e018c35385f10d520b3c33f813b027a14ec5318247048609143378209141e032c5264209934a17c40a08131027a1ac411484770c3a1f2c3e987d70e5e1ed43d591b914ce470c06584e909ca04444c98a05141608240d185ab0c1227728e1c58b028204ec4cb916d0346292c2d18a1ea373162c0a0813b21d6032c4cb916d0786292c2d08a44a1d7162c0a0813d132645b41e18a0d0b422812337c2cf0c7e19fc09d813d214a19bc50850a58196135452749a5827604f409f89a50196267a533c6b1045211dc86b861c94c7162c0a0813b026204f409f8a3713322a244f989af150e1abc26a822908ee18743e987d50f6a45b454285a114fe13a41e186ca80c70b3c31f867f028204ec098813d0a3a0b6409f89d10d5a43ac8dc8a3713322a244f989af09d613548e191c7035206c40d681a314c62a145298a6720ee3d2c2a885530b4a2a1c53d8a7f08ee0f340238789214a1b240738062a38f04f44f982cf0c7e19fc54484d504de04ec51b84eb053604fc4d7814113321ab4098851d05b2471c3d587fd0fae3c742f891c9150a3d2c29d91cb150e153c53d83cd08ea1d0a8e5c2cf0c7e19fc544813f135e11dc335861ea39304c43d587bb027e26bc0a089990a360b541e7916d0e8614ec23b863b150d471e09d8a3709d60a6c09f89af02822664356851b05aa04c4112821b045208845298a77150e29bc8e28a85079e471c31d91a70be2181c5408f1d150611947cb51c78a7615542dc8a7b0f7211d436551c58a3a0b642a88f4aa3870b3c31f867f027604f44e890eb2372147416c858b0b8a2a142c891bf14cd47063c486c900cd46fe16c82c7032946f603391bb8d921cfa80cc0a90436406408f50eb827604f4324864321d546e609d813d0c8229a65348a3ca36f12c41fc91b5a2c20962864c2d9059e04f40a090c89b3f0c347af8313086a45720c1c18317d530768da8c1d080e367a8dac4050812304a8d9c4ed08b146c61418097021146be06a8106a35b1a9c81a86aaa35713e409551a988ce138428751a7846e177c31e51a5884609628d1c30f07a63d7a2bbc5770bad468613c81eca33f0d641e8835aa33b0f542e3519b82fe230a8ccc4ff0d4d465e2028ffea0b715c482d519586420bea88cc3d107fe44641fe5193882e3c928c8c40707dd463e2298f5ea31b15843c9518b8ade0d6a8c4c4ef06b11cd6146824d0e6a04728c3cfe70299461634985aca30709040e55181828204fc00e517f828204ec1cf80569dbf076476f517d83b2072a8bdc0f502363e3c3785179817645de3748fa4a2eb13ac14d811ca2e709bc33a517181ee1bdc032514d87ae4532872c4ed21c9060e5ad810d180905fe0bf82cd030500c61b28030a2df008400d847b07c209628b6c1b1079e16e27cfc2ab09fe168c3554461845211dc05e8f9f00cd1176230851108b945ae0228297023d45a61e484cb0f0d459e1af83610f0d4596114861aa2c713fc0975161890211e4187515f880a45761f68f0705dd456e15484f70c121aaa33ec27d0cf945661cf8356a2af44ec83985c6a2ab44ec2e383e3003d454e2b783a506ad39de21c83ec9ce30f542e04bbd977a39dc1c383891ce139de73f83851ced454615784ff0259453e2e78cd8977b2f0c5de8383177d45360db805100f9452e278865d0d4d429e15690a6a2930aa435351478b5a16cc8a2c1b91e95450e23c8258a2830c347af912f89da44ba89fc22f041942ce8598674a27b126c1f7513b87be171a0aac15504f2055a89cc3d1076944de306861108fa18f289ac4fb0d51429e27d90a6a26713bc27a83fea26313c4353473d89620ffa0b4c73d02d144be23d8f54a25b0c8412c512b854e44a627c812ea24f0a84097512589fa13fc2d95123837609cc12b51219e0e0fba88fc3d50b4a06e42e3511d87be170288dc4f90251446623c911789ea096288ac6930c15444e258835886930d8c1a45111854213cc06c812aa21f01ac1dc803d221b09fc082510b8c0e414a884c47d0c75441e23c83f308b5424e22d8421018d1436283850b0a1a190c14790928d7308ec35c51058512085c39d51038446173c30d5101805203ca87fc4f70552182435350fd850219fa87dc48b018d167e2cf85c4a1f33d2c2e290f78cfe15b487aca8b0d0143ce080809ca1e3122c31e50ef84fa14b42b6867ea0bb0ccc2ae50498a4e1562821c2ad0b590b2616490489ff30b247fc4fcb859241727e0c2c92085094616482509eab0b247e54f4f85923f027a1c2c91e851d161648f4e8a3f0b243a242dd85923d5212cc2c90a3d095e16482dc83e7095c160825883e307cc16581f0a1db218c4b480cf124943ae1688a4e94d303344fc4a6794ce29a43208a64a003158c76f4f6d9eda0bba2a4c5492002161a874c8b5116215f444d4f5789d60a6c7ab50e785361a3a53ec1dd1dd1290e362879b2055286e79a868e9403280452180cb14f9286604184b501b926d64da8a1b019e2862872c3f30975438e294865f01b21982870c06b0039437e07b8f950def1b2437b509989360b6a782c74906fe4262574c22908ee) (q (ReplayFast.packedGroup 6 0x1eac15f80e70ffa1b640348505079e1a3c525858b0b890ad609d82090196223c0a08997112226940318131027a0b3c2b98499056a086c11482211456293451391c514960f3c2cf89d10d1217c43038a4909c61a343fd86cb214a1c662ee86808d1304ec09e80cb1122223c2cf89d10282265c1e782610a360b540988fc70c76414c8528a4f0cc614ec2e58b130cea1fac3f687b50d961a248b6459f8a36145c16a82c70c0a18ec8d6905289330824065813b111e2244031813d0b3e0a2c1478a1f13a212648df85a90e32145c16386650d4d1c663498af689330b5416782d90cfe1a0432984990e31275628e82d90b4617122cfc209019615cc0a0813b132e018c098813d059e147416c89d5034606c450f8a4b0b3e17144e4858b0b4a168c5208a4513a2199c1e684e70cfe1a3c8528f9693ab08240658573028204ec4cb8261134a018c28d81310f563e9415f87ef0dd21b644ce8a4113c2289c4ea8a4d0d72172c2ee90a513d319d452749d58412032c09d89e1144e26940a08997026215cc1308fa50dd20afc36c899d1482272452587ab0fde0b3c4ea86810bca276452349e182620824065857304c23e9437490471349276604580be93ab082413080cb00c604ec09e82cf05b2429452786750b9e15f451390c11369272628e82d90aa63d2a4cec3cd132702fc338c0e700d115ce09d86b30d62292c8e28a4c841326940a0813b026204f4167813f1392264c146820914221a042b985dd0bb627940528a0704ba0884046847115221dac4ea91c5141a06c433848698dd202fa3b5c1ad0ce345dc05f4573859e04f41048a110cfe1a0409d89c9051a21a443389a50a3a0b64507822908ee15cc7a58a0d0ce2194c3b5825d13ca178c296476b827a05044c981b108ee08a435885cb02621eac3eb861f0a7e275409e886905aa0b6438ccf1302e919c609e82d90a3a082450889a5141e08a423b85731e962834167867f0cce15b4336caf50b6e2bca2b9c13d141e1ac4167867f0d02172c09d89c9051a05044c9886910ce04c428e82d90a7640d4297861f0b8a1f5c50681b10f56097c12e89d913ca43042ac44998ca62a2a104c13b027a272414681411326269428e866904c60824507822908ee126433185730a7619b40d481a3036227644f08a0d0b4641da336c6690cc611dc11486af027a05044c9813b1392145c09882c70f561ce43eb876b0f761c6430e85f10d56162c8758f17141a16842d18a0513c213a4023838d002206322b9c669045211dc24c86630d5e04f40a089930a2e04c428e82d9058e3d2c50681b1079e1eac15f87d70db21bb42b9861d1e2e17c42c586aa8ae719a4331813d05b214747a58a0d0a7a27f43f787d70282264c1e7847704521abc09d89c900c604c42bd8573140219b433a850f0b9a173c08a81110f3a3e5405d86e31ded19b623b851b0a2e04f428e82c70ce213348b28a070be20bcc3558375067a0e748c544998d5e04f40a089930276272403185170262147416c82c709321a9c4e884eb0cda14ec7a58a0d036216dc838466d827604f44e484eb0d5e05044c981310cda28340d883cf0f561d0c3eb86710c3d19b609d813d139213ac3578141132604c428e82d90b8a162c34787f70ff61ff436387ab0c3e068c33889e10d9616941e18a0489331abc09e81411326018c09d81310a3a17c424c853b0c3a1f2c3eb8f350f5606a40d181b113b2278450690770b46162c34589d0893317c403186af027a05044c981310a3a0b647a58b0f141a06c429f857d0f5627544ec87d70c36440c2e586bb13c9082613186af0cd204ec09e89c9051a05044c989a500c6146c16a81310a3a0b64104866313a2124c7a5863b0c7a2c3c50685f10b9616dc0d8868b0fea1ff43f287ab0cea088426689e50bbe281a249c141027e46042aa801a848747142a78022841319a428b82c704121aac353856d0cc9082609d813d1392269430289e901522b2a031c517027a0b1c31f80630d4e082430286030486124c4d284990196282c4f480b31595126609d8a2b149202bc5654493827604fc167863f0cfe0504098813d0a3a0b6451b8999151227cc4d78a8314ee1abc26a826f016611ac272821b052619ac56b86211e962a140d883cf0e85090e31f8517058e1a9c2f886a9059e19fc09d8131027e124c24f8499048619bc4d186af0cda03344ce90cd146a11ac3bfc7870efa1112336c13b027a26f44f389f10152086c23584450efe3dac05e4243827604f4336420980c60b3c31f867f027604f410482430cdb03440678647139d090e31f8517058e1a9c2f886a9028204f44ee82430cda26740668991079e0f0c4fa85a113d919b6337847704520b3c31f867f13461abc24c8493028204c409e851d05b2299c365853b0faa3d2c30d866d0e86267c0668991036227d24cfc141027626540d88a3884870b3c31f867f134619bc28b82c70d521a9c2f8899f0485277609d813d147603344fb49a3827604f4534499f828204f44ce80cd052e26444ef83cf0b4627d24cec141027626541e783c314721684518466f827604f409f899d019a268a121c2b505721264249813108ee1b2c3ea866e841318fc28b82c700c61a9c2f882cf0cfe050409d81310a3a0b6409f82091e96267c1218a3713322a244d78a87150a1abc137822908ee06c44ee8f7f1ed6) (ReplayFast.packedGroup 6 0x6140a2814f142a08940b640a7827604f44de82cf22e628f434085db0bba28cc511822113b1016e073866f028204ec098813d059e04fc06684df1322016c4e886ad014e27d41e780e90cfe1a0433385cb0ae2043c4ee85db0bba27bc4f180a5098611c40468785156e1ddc24e8412821f04f407380cd014e27d426f813b00b6274435682cf01d21a042e5867f0cce15c4337822908ee148c08a810f0cd904563098141027a26444fa83cf0262147429d85570c3e1f5436584c5098627ac76189ee81d3043c0a0813d01ce03344c880a713ea0f3c0d8813b00b6274435680e909be19bc03181311346198c2638b110b6e2c3c24989dd045211dc3a186cb0ce61f5430f410f828204f407380cd1322029c4fa83cf036204ec02d89d10d5a03a426f866f00c6146c16a8131059e162c34787f90ff61ed42dc853b022619fc4d184c70d9611dc4ee810f0c79044e2b68666821f172c3fa87e50ff604c409e84c70cea1b2c134847113c6177c4f740a7827604f402d89d10d5a03a40a080e7019a216c42c84df0cde018c28e82d9027e17147a5858b0a7603ac34789a30fee1fec3fe84c70d8e029c12189dc814f050409e8991026208a423b861f0d9619cc1e187ab13da068c2d289de80b703a40a0813d01ce03344c8885b10b2137c031851b05aa04ec098851d05b2029c4fa85c51e9627542d0859b01d6277c4f6805b0226268c0d1804507862ab43578693206a2aac31c8aa713ba185c30c90c4814f04f407380cd10b6216433780630a36145c16a82c7021e045405389dd0b3e279c0548ad90d261262053c141027a03344c889df079e1acc26f866f026211dc08b87411f1e029c8b54117827a0b3c26389f9041219fa08ac0e7019a04f40748517058e0452087c0e901ce033428b813d058e043c08ac6ab0d5217c408a89dd022e131c4fc82098ca6044a08bc0e70cde11dc1148141027a03344c883cf03621acc07484df02620b3c16c8a670e861b2c29f87d513a6186c2e586811346275c13490c113c5045628b82c70d56050409e80cd13220f3c0d886b310b6216426f866f05aa04c416782d90b3e15cc4f389f10152086c2358ad50b6e2b44310868115ae41d44d1410f828204f40668991079e1acc42d885909be19bc09885a90b5627b40238113021e27742cf857313ce27c4054846b0dad043e23b810e822704f442d8859059e131c26189f913de04467ea8680821f050409e8991079e06c43598131238103a60a0813d01ce03344c8885b10b219bc09d82b70536044c0878297052627444ef89e713aa167c4fa89dd079e1182073c13b027a039c51b80e9150a044414d829713a227545324111827a039c4f9813b146e24ac494851d05b203a454285c51e9603ac168826f09aa162c09f89af04122a1c23b82290a0e05044cc8063026204444e884eb0d1e1fec3fe86cb0f560f0c0d18a7f0b4a2992088c51d05b217140a08999027628dc09889d50b42299453f81a309d20f0c3a140ef89d6439a076c7cd0c3d03ae16790f681d304fc07389af04122a1c23b82290a0e04f44f98141133204ec51b813103620f3c07780eb01d203b47d040ef827e26bc0a08999027628dc089810f08c103ae08883cf03621d0c15f80eb01de1b643768f95021a02ea088c1b1022e045408882bf0db21bb412242098a0e039c494892b027e26bc09e89f30282266409d8a3700c6146c16a8131059e142c1048225043608845298a7714de47142cf8a8513a20f3c27586710d0218e435c82d10be229ec26a84751ead19c609f89af027a27cc09d8a370262172c2ef85dd15020b4426784712165141e0738929125604ec51b8063027a0b3c28e82d90d661ab43578a93150a274416882b58ca643d47a5420981ce19c42858209027e26bc09e89f30282266409d8a3700c6146c16a8131059e0b6415f873b1f4a1b6437685030fca1c4453d850714a61eb454082b50d0218f4168853b0a9e05b45428145079e15f40348a5b004a0612283c0e70ce2142c10481411332018c8e28507079e2a12338c929125604ec51b813d05360a4c4e8859f14ed142e09e80e713e604ec51b82cf04ce09bc537871905a1141e09f89af027a27cc0a08999027628dc28d8131057e1cec37687e50a0629ec35c82b51502133c238808b0e86044405d45038dda1b6423a899c856b172c2ed82d109aa19d2104c141133206b40d88a53238a2a12073c063028204ec098813d134a082406582611122265c44780e70a06142c283847108d611d423b8a471492290452682b50ae6274433886890f5606b40d88a171392292a344c51b027608941108a17144e177c35c46718a360b5409d87fd0fde1a342f886390b96176c4f445738a36145c16a82c70c06126631d91ad0c710ad609d888f112204f4144828f1456167c4e840e782760824065888f0282265c4488261134a018c16a8131027a0b3c15a8a17035a089424c89d10ae6292c35983cf0ce20a24515859f149a14fc0738fa100d2021c04486d5144e1b1c388861f1f62172c0a281f481cf08940d6813b027a0b3c16c8025004e039c4da80bf030a1bac0a287131f6119c611281ad057e1dac36c86708ae7050409d89970262147416c85c50b422754522805b143e0f0c7eb828b151e46f224cc9a5044a050409d80cb132e06b413081310a3a0b64356828f0ed6)))) (q (q (ReplayFast.packedGroup 6 0x17c482940eb827a039c02d80d10276033c1678681139e131c0538141131e008c4e583cf03621acc28b81310a3a0b1c35480e90cca1e242b886c90af6270408a837881d304f409d884d027e266c425846b08ee271c2b989cc814b029c09e80e700b603440a0813b019e263c01189cb079e06c4359884d027e266c42580630262172c05289cf098e098c33a87ed0d9611c42358477138a271c4e685df0ae626e44e882210a1902962e580a7027a039c02d80d1028204ec067898f0046272c1e786b3027e266c09880a50bba17944e689c5045211dc26187870d8e187c29d866c814b0b3c33f80a7027a039c02d80d1028204ec067898f0046272c0d886b3027e266c03181310a3a0b6416389b904ba088405289d10cce0a3c2b882bf0f561b643fe868f0b2226dc0cc80431f2a00941bc8181138200ac4da40a5827a04ec4dc82cf0cfe05044c783cf109a04fc4cd884b0a2e04c416386ab0ca617c42968fd50bb2271405289cd0986023453385b71575029e073805b01a204f409d80cf109a04fc4cd884b0a2e0b3c16384d909ba125c24a84db138e27444e180a70d561aa43048243137615c429686650d0217842f189c51372029404681c71565029e09e80e700b6033c068813b109a212c16780a704c609744e789b90d02178c87740a780b6039c06880cf027604f426e89d109b6270c2d589b70516162c09f899b109a212c26c89c70ae627341148141131e008c4e583cf0362018c0988f170a7a26fc18482b5160a0044577402381ce016c06780d1027604f428e82d90b8a008c26e84db13a216844e1402381ce016c06880cf021e029c09d813d109a212c28e82d90b8a3d2c07589cf04c6131c357853b028204fc03181310d96143c3c387ed0e2a3dac3a9867501d226fc18e82e7029e27348e28022829f172c09d813f027a266c28d82290b9a02fc7bb89c481d3172c087813b027a2134425851d05b217147a580eb139e14ec0a0898f027e266c16a82cf01d227244e689b30452173c0d68fb1137202fc0a2808703e9043e09d813f027a266c23a8477137e03a44e640a780b604ec07380d1019e04f4426884b0a3a0b642e28f4b01d6273c13186af0b1605044c7813f1336018c098850507860f344e189bf030a169407489d1136e273414781a3045241c202dc0e700c6050409d8131027a0b3c28e82d90cde016c44089bd132a21fc10480a713ba08a40878505079e0f0c51c8a310b8a06142d290f90b16274450e89a30532068c1379070821f039c33780a713ba11dc1148209027604f402d89bd099205044ca80630262147416c810f13a21374365850f0ff6053c2e2858b0d1e0adc0a8414f81ce19bc05389dd08ee04c409d813d00b626f42648209021e274426e8492821f039c33780a713ba11dc1148209027604f402d89bd099205044ca81310a3a0b64087850f029e1714122414f8412039c33780a713ba11dc09d813d00b626f42648131021e143c7b58f7f0d961f54114887f02822654440851d05b20b4451884991e96275429d80eb143a187c4d181a3009217344ce80651466053c51644998276016c10480e70cde029c4ee8477027a26f42648131021e124e2878229028209144ca42d18412039c33780a713ba11dc09d813d00b626f42648131021e143c1148141132a0614122c99f02a33dac7bf8992821f039c05389dd027604f402d89bd099221fc440866f00c60b3c16c84d9092e125426d8a351462061451c810f048a169c16882b50cfe2c3c4d1857d0a7e26d42968a1502a205f215ac69305690b4609d8309073a28b429e8b08856b146c28b845e848b11dc09d887f027a26f44408517059e0b1c35586a90be2090c2b886650a5a1a042f185cb0bc2288c8b28a3301123dc2121c5170a3a0ebc2298b06821f016c09d80e709b628c40c2899f09b228d433780a713ba11dc114887f0282265409e89bd1102145c167851d058e14ec08786ab0d5217c430e87d50a0628b418490970ae22a2c3408664821f14ec02d899f027628e4073866f014e277423b8229027a26f4264887f0282265444080630b1603ac8b689a30f7209bc36c80ed0b9a173c2bd857d1466288c517810f1369061628e82d9022f16842e240a7841204ec02d887f1102039c09e8117030a029c26c84dd146a15cc4e842098276016c43f888100c604f4167851d05b21acc35686af152628e44e882b51479061609d805b10fe04f44de888101ce19bc28d82d508e211ac23a8a33146a28b42b989d101d2267c0a781850c7618f48d386070bb6288c51489a304d2022411082950f7d0616074899f027628e408b8141132a0b64163853b00d21b643dc85b90b1616440ca8a1c829f04ec0a08995027a26f428e802500521c1451740e98a3a0b640744117827605044ca851d05b20f3c1e68a39145a03a62a78f4a814f039c09d813d00b626f42648141132a19bc098851d05b21b2c3c2850f0fda1c5478c8f7f1ed6029c51c8f4b238a153c50a8a2d035a08944ce40a781ce04ec09e805b137a13240a089950cde018c28d82d5059e14742da81b1014e172c340863d134614ec2bd857d145e26d40748a33021e288c1108fa9133a00943828a2c821f04ec0a08995021e04560128068821f0b3c28e82d9030a0df4299814f05e6156a074c13b027a26f416782d90116174c3c18a23004a) (ReplayFast.packedGroup 6 0x8ac0f64a4f801e32ea526c5631aa11f3e24787cf0bad292e035801a949301ac01d4a47816e0242522c5611c5515de20281db0aed290e0dd817c936b10144da4a418a421e5c3c9874d0f3e3bb40a482ec947b091c8004a3b89de096251bc3d300391d2636190be868f1d243ad8346829305242c34a3580d63b1402b8a33855604aa518c4070a461c12517c2cb02f928b60de817c9457031c244801e945311e42164a2782be3db2512c4ef097d288e1ae8f7a94431d347808a1fa0c60bba50ec0fb013d285e1c78356942b06fc0e2803e94230d6c27684bc941f0e6c4f64a0d865a0082505c1ef04f6027a503c47908651fce13881ee8fdf123c3f94709829a16243cf87088fcf02040f845778fde1f9c2bb4a0580f200fa500c339003d27f606b89e493f315945d749f7820a00ea4fac3d9003927ce1ba804093e30a7412b49ef93da0d5c1c7825893db0dbc12c49eb84062daa4f1c03d221a00fa4dcc6151f5d044e4f181131372033c513411381a2044a4f1c9e314de033451149e9858604ba4f3c32b061d279613a810493c311248b083fa93bf2ebc2b48bb493bb15841b1903293b30d6c8cf911693af0724057809093ab144421949d38a3210ca4e8c2ab0b65273e1808b6e935329b451080ab135126ae27981289343268451280a91355268605980af1341273601e827f007d272e155812e937f26fc5b281d9178927261e8830c938f052c4e2ca5d0e15270e15686a893831b343eb499388f2264a4dfc1db03be2d8239dc73b175926f63b68eed1d8e1e440a582ef0a8617524ddc6930c1926de24e834a8d7b160435e49b583b60fb4088876d1dda3b1c0a6858105e126ce1448ec08e8f15943a38fea935f3e6405f49a5801a2d624d1c327061926764ce8ba2933f1124187492b92560c3a4cec01117a1266e2418634933300345bd4997873a3d7a4cac4f10b59264e23f80a090b714843a6892b10b515368a0835a896312c42a6911906b5264618990ae931f00345b5492b886a3d6a448c5651ff5216e56982ee909b003464747cd8aca0d8c7bd457983fe3ba22bac7ef0aea15de178874f0e961b0c3d08577029915d62bc8575029a1f342eb47ef9de61e747bd87a10d86175c2c0814c8fcf15e42ba814d21021f363d0870a8f8f0c5485747bf893615ac76647ad893615ac77f4795886a07dc309860e8f07189c305477783b62eda39dc0110e751dae123849f1df91cee0078b688e5f00345b94719873a0c347af83570e2b44bc1ad45258a4e1494002430b88fe0c2a389c1b903251c4629186f68e0b0d5c1ad835d091e3c2a37bceff1ef6123c1ae835881d304dc07446eb826e406216bc56105ad1b563568f1a827f11c409f4115826e045202dc13700b51b0623f90928d731584521468989a63e72339c565202519c626e87e6848b0a241224209843208220a7c139029d19be1df91a88cdb04e48b4466384ba4412329c31f2259186609b87c6882b0f4420a4243834a090a30bc143233518262699100869315941a446018a6241720a8c47702a1178e26a91728bc314d421482fa8b5315b48c2459f8666464a2cdc47722c915ce27691068a9b15c4889451b854a1cda0ccc2a30331145e15391aa8a1b120c8d3450b855e4662283c2af22c5141611e90f08a0711f48854499847a43ea24bc2a3229512560a1879489270f5c03e44158a320f4c17c82f70a6a10ba1a8c2c505a60832184c4730a7a187216ac27d0cf50b460d98192859f04dc110873a856b06942dc424584ba085c39f42438b2616e2105cbcf17c20e0c5ea4209853211ac05785f902b602f4105872f0dc907d61e98356833319740c2c4f10d510546114861c829f097c0d487aa827f022c09ec0bf082a1ddc37341318dd202f208ac47704523e9a089c0cb13c904460ed86c107d9043e22983fe81d70e948c540e988ee408206fc6850c01008e09d813d01be008c56d40e78dee01a2053c52f0c42155a052c52f0c421562031c2210f79016e11484771ec5008e28d82d5028204ec098813d059e04fc03180e700b60344067899b131e008c4e586b303620f3c05380a50b1603a44e88113051e19fc34789cf0fea1fe479a84c704c61f943da87410cea16e423b85cb0a7618f44e640e9814a162c053813d01ce016c06881410276033c4c7802313960f3c359884d109604c416780e901d645b43dc86cb098e130c4e789c50cfe1a043298fd481d7039c02d80d1019e03a405280a7027a050409d898f0046272c1e786b300c6146c16a8131059e14ec07585f10d2619fc4e784c704c615f43c28787136a1f9436386750b9618f44e6853f220626cc35d89b881d714ec074813d028204ec4c783cf03621acc426813f1336212c28d851705aa0b3c16386a70c7615b44e682290a7a26fc075810f098e130c4e781111389043e074813d028204ec4c783cf03621acc09887890d92001c03340eb827a050409d898f027e266c098851d017a1bac37486c90f0e01a426284c3004a270438289c4814b029c09e80e700b603440a0813b019e263c01189cb079e06c4359884d027e266c4258063059e14740528681139e131c13180eb13a2198c1478b110af6163c2db89c113862c3c087847108ea11dc4e289bf139a0bcc2a6837506a214b2087c13b027e04f44cd851b02621d043a18f35043608a434689bb139a)) (q (ReplayFast.packedGroup 6 0x27dc533ca6d197d054e0a989f7197528862b2892a8f832b5c66345378aca0d8c81d4317991601fc5ff415393ee054c18b8b088a672fac03f8c7a862f0c5c0ec8533143e1b0c52d84070dc6024405b89f70a6e1f02506c6b102291f060af8a0d198914de18b8533143e1b0c52d89f7150114ce0a989f718fe020c66143178a66101c55385370a66077451087c1210219ac50f87271fee072c12084070cd207dc6cf83e7010e054c4fb8523010a0c5c56c839d15ae299a18bc1dd210219ac20385d50c2619a42918317232e299c1ce8d0313763402533ccfd14ce3462518c2ad0b5644d229bc533080e28c44fb8537154f15947ea4a3195ae14ca29bc523146214dc67f8f6b1a2928c65628c988a67054c4fb8b130a662b545568411062e1bcc7b587cd154d1bce64480831a0d0c5e0ee84110ac2463477086dd1d8e1e440498091062e0bc42ea85d704c21354114836b017a1bcc07b47118aca15de1b18f7a82a741dc0a9440b801232920a9cf0702a6102c29b8f6b13ee331c66484051879102e789857713ee148c173851d198e3c4c6528fd713ee2df40b187111c81054e0a989f71555054e78382e7010e102c1f38a31143e28845f4838f073a1b8c39387c11f3a3ddc29b85330b82417420381dd2102072c04980cf23221db476382f10b0215ec0a9505d95ae397a7ceca1f0e4e1b0c371840703b205340e58093019e43427bbca31073a2b5c6c4440b881627dc652440b9e0e27dc7bb85371ed63f5c6638cc90ac2077453e8a3d08153dde7838fd713ee148c173851d1e2607646638561147a3ba4205c0090402102c5d84f1393ee324a783c9f7198129061b5817914813bf60048b769d9b0fc478382ec96fb3b342978b7c9d9b00245ba4e4193ee2df261ec5611eed287e2038a1e96fb00245bc440b9fae2a645bd840b16f92b165628719193d27de5368f9d1d9a27dc29b8efd1c7a39040408c3d1e26388a4fbc9f71d9b003483b8ecc85af062416b4a35a12628d27fdc20718a93c4e2088f730e9e1b8c78947558c3a1d5418d4f138e4e3fea4fbc9f71e2540ee81d9012869341ac1a44b1f87722c7a620c41118813b367668007179f37247eb8b9693ef00346e1800d20ba418c83a8007010203241738c2303b22e5c7eb8dc906c6159481d870d14b605340af817702f22cdc5e7806b13ee006c85cc2cb018d2bd62b28af495e71594579440b88a6102a859cab1057d41d65368dc69bbb00346ee5063a0c641dc83a50a587520e5c12c509388aa0ea47af50778aca40f283ad0631f3a001c7228f9d1fae2ec2831cf9d206d4176006905c88173d7c8d19062862f0c5c20582eea0c70e6c8db505d9a563e74829c0831b95411e7eb8007170140de5368e3ca06b347c03f8c0ca06734fc03f8c38a0432e5c1d58dce9eeb12742b48f74a0330b140be4f75a0263c047ba8ed8a02715a42905001896e0d627fdc1dd015b024405681c89ad300346e143eb861e35a47af42eb87d60baa7f5c565187d3f5e2918f389fab0d8c7824fc7800e2e2a388c5610b061c424f7ca0f095627ba7d8c00d18492d7e5af8c3e9f5329b47114ddb801a376a5e2c00717893e7677e87471dfa0d8c2b28fa91f3a3ec403f8c8e9f6300346114fa99dfa22445368fa7987a01fc6a14f9d893a0b6a782cf731e0a367a7bdc9b71fd21d64189903693af3ef4178874f0dc61c9c4eb4f77a31a3d6c76390b8941f0d6c50783589ee311344f34f6d801a2e8a7b5c5330a460e7438c830d058e0b648bf85c91ec7064c2d84f57854a064a79cd17f0a992e960038ba4971b0eac5c64a1f8eea1d3c50f4a21880e288256bc5611257101c4958ad69dfb3bf47904b8d800e2e32790c00d1b9124ae189892a9e37001c5cf4f1394da360a77ec5231d9a3bde003800d172e2b942a64ecd94da17ae0068dc68b0710048c687a30f163bb42db86b90a8e052c1748613039e17ac2c14ec389fe04aa760c2471c8517ae33485ea9d5f00cc00d4bd5800e2f5228ec39d0e320d5c28e90c906f939de691807f182d33ee67d8d209ad30c4c1bf85450b2e184c341860a99f701fc6074c8f801a34aa643c60f18570aa489a4b5f873e001c5af4be9a2c210b22a6d159073e153255dc56515752f3e28c8375221d2d9625d866696c307140e1801e95770d8c55d4b59846218f2593ccd301022fc2589cc9b010631ea555caab19852c46657808117d92c3e6668cc71e42332a531ca630f392c265f7807f18fd2c1e5f6807f18f92c1675780831ad12bde57b808100fe34ca57bcc2d0106301a57ac5611c912bce2b08dfe95df1a043304adb987e01fc6a24ad9993214cc67d4aad955a322c29b8c7a955b020c5564ad7880e42ba56acd050106321a553ccf90106320a3bcc77901022a9a569c49d0a423b6478083051e452b465fb807f19052b2e5f5808119351de65f480c901062a9a209c77908252aee24e8f39080a436255bc00d18552ace0ff8dc8955b326c29b8d08955702045f74aa797f201fc6424a9389fa04aa548c1c903fe372a547c539192505260bc81489517101473b4a89854204aa543c1c109252a1600d8fb5004129be2038a6e950707645934a8182c6329253fc1db03b2311253dc179166d29be2028c4494db0044534c00f1949299e25b866494cb00446124a638d86296a52ec4b706b5296e0ec814a94a7) (q (ReplayFast.packedGroup 6 0x8c3798b088e332ff403f8c888de71d1c2038ad71b3e33f41d5800916e1165e00680230b131c446604495802600f20f5c1eb092a05dc2c486690bdd055e64c856502ad14ce60d807f1a4d0b6e310860a82af0d8c16d849d0a65055656b802382ae008c0aa85971c0a054c2ce459782ae008c6ba41578b2e008c0ab8caf0e32055c01181550fba1bcc56a80090f522dca3eec0231b491c660ab802302aa326c2c5816f1a09055e011815502ae003438c8e07000e1ea45d04719801a38120abc1550046055c2c5800d02de38120abcec90047008c55580231ed6054c38c835302ae008c0b780010006054c5f48081182230843cd8c0c8e33054c011808102aa1c645658bfb0b3b05bc00180010b391c6601180811fd640f40118081156d055e011808102aa003461740238046157c68c402382a6055c0118353800600041f5402382aa008c72c816f1b11055e0ab808318fe054c0118157000600041a987190b3a055c0418d208e33020c38c435382aa055c041800d1a69055e1a9802302aa054c00180010fba29dc2ce815694ef05bc6cb47dda07a39f21a9cd3902a6000c000835302ae05bc2cec52d2036167483247a98756406a1a9c023010605540a9800300020d4c3d482030fba07cc00682111bfa38543e284a1048e0fdc53b47dd8a5a15b472c47a9801a384a1a9c4530f523d7c75883ab17a9008e011858b02aa0d4c3ee816f16251f760418c8e86a7020c6a440238fba0554011858b06a605bc71443539b2a0d4c35cc39f20350d4e7e38c948047000400181530fba2fa40aa83531916008c35c8ccd048e3be465246b98b161ae2011c02315b11f760aa8157207a162c0b78e468f3707fc7ef472f8552083235cc6b902de344a35cc00d02de384a2a2c60f0c1630ac7af41578f263b1c3cd415582ae15840aa854502aa3c4c0ab415582ae15842b1815502a6000c00080811fd62fa456183f518e9055e0aa81571b96165e0068aaa82b33774593415782aa054c0ac872f0ef202040a980030002055c5be83eb8ade14b20abc153010200040018be915e21e5c3ee87930f1616dc1f5815716222fc43d28c0082af1e4c3c587970fba16dc1f58153010200040018be915e2055c0af86b906260c341bf85970d0a003461a415782a6055c0e78a3d1f611cbe0418081000600045658c11180a2abc1fa8c1b0b6e46345f487970f1630843ee824707d63b7460f415982aa056404081530006000439783631e0e1de63bc8f6b801a2bda783cee31da20dfc2508af11e3e1e4c3d1878b16fa16dc77acf8d0a91390615186aa96fb2ff40068c3095e330dc0068c028e5f2adc5fb415982aa0204607415582b22df477a81548a8b2bc4728415596fa056457887930f163b1c5be8e4102b2054c78385451c0e32bc0038ba1073e0c3418982ed05de0d74200841122b238242b881548a8b1cbc3c9878b1d8e054c1cf830d06260bb4177835d080210448ac8571001a1bcc68481558b6e1ae42a2815f0c2605547aec67f0bcd3c4e2b28e449e0f3b245894ef59dea2bc657883f49deb158472849ef8ae227ba397c0090e5d3b260068d74987b003467c4b7d82a6000c0008b7d02b21e4c7638c3d1c8939060ac8da58192021c0424719801a34da2d3c00d1c310fd62b7871882b3169c0ac83f51a3215bc71543f582a6000c0008b7d0b4e0fd43c945a782b2169c6d280010006054c041852d0ade352a6d2c0010006054c2d3815916fa34642b78cc706a634642b780231cc10d4e000800302a6114c296830f1ebe0c4c1a990b107f1169e0a980030002169c5bec55f0a59169e2d3903d010635122d3c15902a6000c00085a716fa14b42af8d398f263b1c61e8cc096fb34642af8b7d04061e4c7ef8ec7187a393c2b68e489a33054c00180010a592b162b185651c9d1f161b18ec88b4f05640a980030002114c2968f5f0abe1ea43e28cfd0ada169c681861103ee3f7a3e2c00102a6000c296855f0f52114c0068dff06223c6a3d4c36315891e961238ef88d8b32340ff8d3a8bff19a43d2415982b216166b48cba87eb3b1c61e8ddb19a105662b085b7231a1e2c3cb87dd07d6020c0a9800300021ea45f48c8b1a320fd463f85b7231a054c68c83f50ac21e7439387a30f16020c1018ff71dd2073c0ac815702ee057c2c2800d0a8e19a430985e91a710fd6000800302a62fa42b0879d0e4e008c66682471dea3292011c00102a6000c296808317d207cc36287c50f3a1c9c8458203048e3fdc77480231cce073c21a83f50bfe17b268cc5610b6e46343c587970fba0fac0418d4f0002000c5f485610b6e46343c587970fba0fac6658e69048e3f6c6e94c8b8f3a1c9c0418d8d1a4231ec8458c9298f7091c6c74be98ae214b23d4d18d1d8e1ea463d85610f3a1c9c8c687a30f163b1c2db8153187a33041018ff71dd2392c0e7815902ae05dc0af8be898f716dc8c685610f2e1f743c583eb16f930f61b182ed1fa619ca3d4c5610f351e960e785ee8d7f091c35f479b9fca36121f5c45307d5008e1878f5f23460e6c1a983f90046120412c45878b6e07ac24a815702ee057c2c387a50f521e6c3af8f5d2055196632c8fc097d3151c2c286130cd217a25becccb15b300346e94ac5810e03247648aad88a6021232cc4190c460fe432c85e6950332ac0048b6e93ef07746d2415382a6) (ReplayFast.packedGroup 6 0x91c7114779893a393a3b5c7931eb63b1c7c44761893e3a7a3aec56b1de51d660088cf48def004467b46f3801e37da362c4f70d491afe2b58ccc8cb308b41074597855e1aaa2c4c569198d160e010801d038205d22bcc007171115de0048b82888f37542b38dce87ef393c2b38e4887d71dec2234353893a380a0acc22b0bd1055e7b0861a81bf101c37b402382a60fac06f835300462914290874d1976001c5d4839f061a05647af40df82ae037a1f5c02320ee38921a4c4f70d5107ae5d48145800e32ea042cca50406374a011c02301be02140ec814502a60b9c0018001069207ac5f483550e4628f476a8e628693054c1a4857715ea1e740a983490aee2bd4011808503b21c9c0e4903d156633021a4c02301be02140ec83550e4e0d247908cc086ab072c0e48247199a07fc6ea43498aca1d3c3b0900482af369404240df8692020c69f815301be0d54000800317d2020c042802302ae29343ce415787d631fa06fc0df010634fc011808501be020c0a983f702ae0fac2c185770af1161e10186c48b0707646a78d451aa2080c2b58ee887d7076439381c903fe34aa0abc08501be054c001800107d614b43a681568af32bd43ce45778006000478f43f781be020c63f43eb8106054c001800108a63d7c18791a30a5a0c4c17782ed080210441b183f91ad62b742778659097d0d261a48e2706ab008c042834901be051417381eb1ca215841f58cc28693037c1a48085156e0e741aa4349810a287c39386c30dc62adc1ce8407004607640e4814d012605dc0bc80e50692275c0ff835d00822cda1a4c7c101090bae0ff82031c15037e1758e2705d6037c042802303b20d241fb8b050ac215e46fd43f785d60fdc06f451d938a296a1fbc565010a008c1f5c3eb0f390d261758e4505d6037c0038363010a008c1a483eb83b21c9c54843498e9e2ec417683ab1f190bae06f8085156e0dfc175834907560fac3a3808487d72b5c73f4355948a24aa1a4c4070692001c5df42eb810a101c01181d913ae0d741b58363143e076437186c30e4e024c0a681c901ca05dc0ff80411675037e66180850e8e3302042c08501be020461c415986260fdc1aa40df810a056468c82eb01be22440428ddb000e15c42af8e3117520e7c8378fdc85d7021465d41578abe148206fd033010b054c00180010a5a157c06f808507d60bac101877902ae020481e8c3f0ae23f7c624415782ae0fae00680de85d7157c06f81570102311c2298f5f0f8a2d7a0abc0851b9505561cf8f5e81bf2aac042cd1901be02140aa820308761dac01189b505d615c40ab8e6685d7008c06f808502aa080c2cb843b136a055c725415582a6000c000852d010a037c175815507d615c466643eb8b12037a175c0df0e22054c00180010a5a331c2b78cc082af10ec0a9855f07d63ba47d784010a39037e0008153000614b4042855f05d615bc2b88b090aee037c0ab42eb8b0e2b6a042cd19010a160c17585971c9a15c4734879b1995160e0428dd285d7353c03f8c46810b0bac04283eb8abe216a042c0230abe1bcc2cb80c907ce054c20084050eb215c41f585830eba0214664879b1ccd02162b886bf0109160e006858319911d7672e879b1989160e0b1858287d715c42b783eb0f36398a3acc00d19811bce0068b088b0f157c81e42eb85d6165c6e48c23194a1bcc6cf839f0b0d1bce2cb8dc90ae203242af802302a610042028dd10d7e37340038a41172e2cdc1cf8a348d7f1c5431081e91eb9165e24e85968b3b179c13e867e82af055c621459786c6157c2cb837f068a1d643ae8ec70ee20bb483083f08b2f0c347af8313086a3b322bbcc4900fe35422a6cc870c15152631080a70aba070c816451d8c263fc20b7c2031fbd055624f86be81bf10ec1018ef30f92037a011c59d0ac2008c495816f02aa2e240038c9282ab008c0b781550a3a0e7c8bf854d0abe15c47af84351fba363a28ec16f19f507ae2b7851c82df054c011859702aa15241a980c90aee05bc2ce85611b862e5c6e685b703d632941c7839b021a1704094867303e637541238a388ce7054c001800117d116760a9859702aa0d4c6e74587800e2e5a2bbc15306a60e7c1868f5f0de6157c1968dcf1b9a07ae8c685b70f161e8c779877103d515261758ab7073a0e7c56b85379746001c65942eb984601fc69541eb861a3d7c18984350a9229dc1f8415780fe352a0aac0230b2e05540f5815705d61d1c58342eb8046165c0aa871103d732b40abc1571b92054c0f5859d06c6159429b83630aca054c782840520ce0bac03f8c2f0b6e4634339878b0f460dfc77a42eb8aca301c2c38d3483d70d8c2b283e702a6032424e8abb1dae02143ac875d1d8e1e8c3b882eb080215940f58dd08a6f41a4782840520ce3e6c29b807f213230da29bd0991a79055e5108ad7156e37fc1d58f1a82ab008c0aa81570046101c5538c9902ab165c0aa903500461c446c2415582aa008c2038aa71b562e3455b41558aee055429b8e768aef158401185771b092abe2aa8f328b2f008c2cb800d155e054c1f5c00300020fac66346cd9e3a047c36687fc956f101c6cf4aaf955e00245b54aaf8ac20e7c1868f5f062610d477987930ee23b1c1f8848f06ab42ec1aa4a77891e0d741aa47dd80122d8a38ac6210bd91bce8bf839f0e2a45622cbc00d0b2e))))) (q (q (q (ReplayFast.packedGroup 6 0x9ec13e8271013e122412c84f109e6198406d8dd5098234ac1b88247166e05e445f464f80020fec6e58dc3028635b46e881db0a5226d43c888fd0c9e07bc13d827d04e203843328929147734ac1238dd48c9f370c11582370c9e24523c8c3e90f2126d66e181431ada37440ed88f9136a07bc11582370c9e24424dac00104f609c407090ed1a551e466e181431ada37440ed800111f61aec0f7827b04e221940708927019e34aa35dcdc3045608dc489864f8c1e02122bac32515ca05242408259064a0bcc6e181431ada37440ed80010b3e1c742ba81f7010a184477384ff0d2a13c412080e306aa34aa2cfc401028635b46e88dc303b63bb43c8814d0bae05dc2c0817911ea2cdc0f8809b008115d66e18143201a35b2192c5750292370c0a18d6d1ba2076c57285270a52193c6e282f9064a26f427a84f909da0c3447b835b1b8e37241c28b971d7e015a192c64f1b8a15d41928dcd0292050c6b68dd11b86076c5728001061e23ec6e38ad715a60ffc2cf8a3a8c9f15d40a481431ada37446e181db15ca000432788f90d760c3c47d8dc715ae26d46e583ff09de0964242882f0042057c4e380af194926d635d830f1b8e15d46e181431ada37440ed8ab711f51aee6e181431ada374421a86bb136a372a35dc5750c9e1aea52ec35914ed1aee6e181431ada37440ed88f908f205246e181431ada37440ed8ae504b21144108808511dd193e6e8857502922b940008401080a10446e58c2307f60ff405084ed0c9d15d61928dcd0292050c6b68dd11b86076c57280010a4e07c45458dc7061e0c3427a89bd1b8a1aec06180990aea10146e584531f962acc0428a5d088e3ba22bacdc3028635b40ed857495ab149c11982370ab92a2e0a181f1064a37340a48d6d1ba2370c0ed8ae50002149c56a8dc50d7608d4061809915163bb43c8814b02be157430986390baa101456c8dca8d77050c0f883251b9a370c6b68dd103b60004010815f0d7605cc0f7827b013e10047c0835d00820dac59b4ad5828635b46e181db0a4e0bec2008099083e00846e5815f02961c347808ad507d92a2e6e18ca50292050c6b68dd115ca000438e876d1516409c6e58dd315b30fec2288258864b0c94186907495af23cc47b830111f52b5620f8ad39b962ade21c8ca4864b0c9483a49bda2860bea192c1491ba22b946e181431ada149c187843509ea26f46e583251b8a46d417d49bd8a7637446e18453042202146e98615089218d448c432583b610144de83ec82932adc1928dcd02923742568cdc70f3f002c5cb41498a32144c57281431ada14a40a48dc906e60d5c18689ed06da371c59b817f1b8a05e418a88c086e7149c1e883d5071e0e4417c8dc71b9e37142db8315128105260a18d6d1b86076c29385650f3a14843cb86c30e9a1e7c0a483d107aa0be46e2836305da052c2a089508293050c6b68527061a2b0c6e38fd91b8a0be41b98b3702fe0524565c17911812ade6e181431ada37440ed852907a60f641f083571b9215947b7817702f200fc59b432586720c9428c8ab307aa0c346e38ab71587149c294835d05f237141ab8a769567149c8224a7786c63722192cab306ba374483a8527064a468c22982f9086a372c53b8dc495673744559862914d2371c192830d07a20f546e181431ada37440ed88f512a207bc13c827d11862aee2be89549567050c6b68dc303b6149c5598dc7156e155c2ac8313065e057c7c28dc4956f14a42dd83d507b6373c1ab894907063722559c527064a41cc2ab4aa7854a0832548c0db09e6038253bcdc3028626d46b64a5d95ca16ec12c4a4d86e20be2522ce370312371251ec8e7117215f44754a39880a310251ac1891c551bae14986ea8dab138c36a413f899e04fa258c5710961090e1e0824294431594826430b89120c2a50fc0fb01b5277611a81ee8f5b12b41ad4711801e17ae2f587110f5906060dd828103011c463888f20925709cc12947ad8bd61eb2056c1d901591c661ed91448bd71c6449585ea8e3317ac00680c901be0f9c0038b970e3214a47a049d7845608324d7c56b1ba91e5620281db0baa0fb43ca81c8925715c477b47df800e00345cb475189ea184238cc39f14220552171c2e3000919ce115872e860f15a41c185211eb61d4418382e91dc5037e0a980030002037c78f852d0fbe26bc339892b0e32101c2af876a8e332b444ee8718938b0c5474449af8fbe24ac06f8d190ae233042af8ad29257008c65f87df801e1f7a448c5712001216e2b88a5c8fbf1f7c339800d00461d1c6f747df80461f7c7d346738ce6037a3efc00f01be34642b880230f5b224471d46f7935e187a327c0c304b1037e06f864f0dee32e2126c73104991bde06f864f00461bda327c00f0046037c0068df88bff004465340df8c9e037c2af85ff080e1daa327c64f004632fa06fc0df0c9e17fc20387ad1981037e2ff856301bd1f1623c860e8f830cec2ae47a3816e0082327c00f001a008c6e345ff8bfe2c24007864e8f371574387c1c30b89193e0118fa70bff17fc666800f0bfe008c72145ff8bfe1e8c65d45ff8ac6193c0a98247093e17fa327c49f0e1e1e6c32747a3801e193a3cdccc9093e10e43cc464f8c9e008c711464f80461e6c2b180230c9d17fe2ff8efe8c9f371c7ed8cbe8bff100477987230fbe072c2ff864e8f37) (ReplayFast.packedGroup 6 0x1884308815900020ffc6e581431ada375424d89810bba43f447e88cb028e22bc1a88174839b0564000802f07fe372c1ae8ae50a521a0c0e6864f1b9219146ea8575093615ac3f089730ebe0d141bf8f5f1b8e0e0c1808dcf127e1a7c7aa464582222b9434986951b9e09641ec83db07a2468c0538dc71b9a0e0c2db895e8aeb126c2b5864a839b00bc08886230c1e370c2ba81f70ac6072439186451baa07347e6839c8ac704446e181431ada149c0e781d90bda109c61141cd805e0444311860f03ee1a0c0ac8dc3039a1c843918f150c8a37542b1864c8c8b1a4c76a8dce8aeb0564000802f07fe372c0888ae50a4e050c4bc898107d225bc3a589310aea375434a864504b2188c21385e90c1e09c4529464592f20f641e891a3128a19144b1474b82b22604000802f07fe372c0888ae50a4e14a40a182410cca37541ce849b08463724311864fa33e276c1ad4159805e04445728dc30002149c29481430cd2056412086bb0cca25cc6ea839d048e190c695898301c6142c27f84230c4609641ec83d1234624fc4ae86458602371a211c5e90bce183c13d822b013607b20acc669000200bc1ff8dcb06ba0444572852902b2249c332892907d2375424d849f0c8219144928dc91a5624cc8cf835b01c6142c15789db226a168421191610902029c6e28dc71ed237320acc669000200bc1ff8dcb02222b9429385290aea375432f82a30b3e193c34a812b025e056430786230c4a096412883d907ba0f4402c86cf836a007a0acc20d0c0a0562327c5290cbe000401783ff1b960444293859f0d2a193c2f489d70c1d193e017811115ca188c12c83dd07a2468c02b8ad08b3f32946e18dd3042202142cf4575800200bc1ff8dcb1b8618fc0f9857501ba09d412a82a3053a18446e98085194a167e21d89128aeb18fc08885270542095413885ef0802370c08881431ada158c2ba8dc508523b7c61145758ac6288a201c1f304aa0a8406e439d9b8600041208247060f038469540ad8aca3bca017c43506ba04445728dc3028635b42938529015a0bc46e5802f039e076461185e11b8a3c2420085ed08fa0e744ec8dc906ea14a41ed83d10b5a0c346e783071b8d0e7623e84f70c0609644e48456805f370c1ae80ad05e2372c21a81110002149c294802f1b8a178417d8c2308020fb43b687750dba1c9c04981cb01ca09040708d2b048e033c6ea908311f900be294802f0f3a15942b08dc91b9e0d6c1ce83a515a100be056835d05e2372c6e18435028635b47848fbd1846100c5718ae70d9e1b0c393814d0296072c0e481a702be090412f828904320afc37c8ca50e2234ac07a8f2d166e007c02f802e85e304446e181431ada00041fe8fb7080210746118dc503b20bc47c0874f02be1b8c3d18090815b10d41ae81111b86050c6b6857508020bcc6e282f10e9e1d2c37187270ee20fb46e58fb7184602b4652457580020ff46e5852915ca3d3c1ad8dc907b211ec12c84f9086a0d7400083790aca0c9469580dd006a015c5cb8355800e3292192cf230ede26da0a4c00101f60372088cae51b86050c6b685270a5237440a4832506aa10d423d85751b8a193c6e5859f05fa44bc0888ee70e4a3c041f887951b92126c7918dd51a561e4412c84f70cce093c34047918f22197a3cad12f1e9e0d6a088c11115ca0d5419285751b8a149c2cf82fd225e11ec0a48dc3028635b46e881db0a5209043ca88fd1476260433285cd1baa25fc32182371306180c31c4a3b84fa096433d89b589ee199a3cac24115ca0d5419285751b8a149c2cf82fd225e193c6e5847b029214a412c8f4f09ee0d6c3338dc9093637523c8c4f704b11aee12085290cd21aea088cae506aa0c942ba8dc50a4e167c17e912f1b86193c6e584351ba2050c6b6852907da04444b487750cd21c9c77382410d77191c3328dd48b3f193c6e585751b8a0d5421a832508020bcc1f6859f0ed9193e2ba8dc506aa0c946e181431ada37440ed8ae50002149c29485d705e60fcc20f83591e9e07c46e488f711fa0d0447a45d785fa44bc1fe4575864a0d5423d8435062605246e88ae50002457c6e5857508020ff42eac4ed04b115d60a18d6d1b863744192831306aa10d48af8dcb03b60bbc3a7874b0d861c9c3d0814d0bae1754773835507e619a46e181431ada37440ed8529048219946ea864711fa15d40f845d586aa0c94572800107fa44bc2c0894a8aeb09046e180010a52026c1f980e10cca28ea1aac3250626050c6b68dd11b86076c2ba8dc506aa372c202915d05de1d3c3a587270ee21e8435d85d486ab050c32781f11ada15d46e28325062605246e88dc303b62b9400083fb07fe106c20082591f820bbc254874f1a561c9c1aa464f828635b42ba8dc5064a0c4c0a48dd11b86076c572800111f6193c200848105de1d3c3a587270ee21e842ea86130d76372c1ff825909e2241430585f31ba51aee0a18d6d1b86076c3ca81c90bee374a327cdc3028635b40ed800107f623e42028dca8aeb370c0a18d6d1ba2076c000857507f6372c32781f11846102447c464f8aea193c6e1800107f6372c1928149028635b46e881db0d7623ec05180a109121d147af8ab71b8d1aee2ba864f00020fec6e581430f2207bc11582370d76183c652843b1ba51e4629382fd064a05245728dc3028635b4000852904f2)) (q (ReplayFast.packedGroup 6 0xfec6e580ad091e18440fb81c90e4a3c0455b83f086ab0f4c1a5c3d700390d164aa86170afa25421a1c307015a00bc0888ae50002149c2f780a111f220bc61184070116371442a82fb05fa0a0c7aa8105095e19fa183c1110a4e050c18385e7068617b413e81ed04560d146e5834b0c1e167a1a5c52702220c1c2f683430286179c13e81ed046608d42888ae522dd0d162938111060e17b41a181430bce09f40f68233046a1444572800122de0fea1a1c30708c604442e58dc30002021c1a183fb0892112c23f847b1b8e084404285e11062242448c8dc504520c5437b43438a2202b4017848f15ca050c6b68dcb068610d423f83f10eda3bb40a5815f22dd0d0e6e581110a4e00040e881e7060e167c305872f0c1d0c1e088800108fa188c1fd834283a33fd42f640ad8222370c0a18d6d0002073c0ec8c23015a158c2138ff4815b0d141a583071b8a02b4017848f15ca14a41aa84b31b9609640e884010e0a0fbc1c88771088e3bca0e8cdc3028635b405681d91846073c08880010a4e07421aac345015a050c6b68dc303b2308c0e7802f0222000429381d1084212f21a2c34b015a37540178dc30a2213b42778345095a3d7c69581f31b8e091c493891f0602248a1a5c355015a050c6b68dc303b2308c01781110696108425c434b815a37546e4856b028635b41838dc51b86076461181cf005e123c1a584be86ab02b46ea8dc90ad6050c6b683071b8a370c0ec8c23039e00bc247800109da0d541fd84c106971e5c867875b166e0d941a54355805e050c6b68dc303b2308c24781110802108477f8dca868b00bc27684ef1ebe144c0a18d6d060e37146e181d91846123c0888313067a0d14200842105de44846e54345839e0444000852707f61c541a1c59f1b950c1e6e180ad028635b40ec8c23039e04440008527085207462f78fcd014502b60a18d6d1b86076461181cf005e123c0888ae50002149c0ac85ed0142122c0568dc505f60bf41ae8f5509563b946e440ad8222149c0e781431ada370c0ec8c2302b217bc2f680010142122c33b802f01462b940e8810705da372425884ab1b9602b412c42ed8fde00ba056c513005e2b9429483e709760dbc4f780ad06ad074617381110a4e073c0a18d6d1b86076461181590bde17b401784b7219e37241bd864a82b300bc2478111080210a421084271b8a372c1f78f0b0eda3b1c1778313005e2b941b1836b1586372459b84ef13de0964056cdc707261e7a017c1110a5200bc1ac8dc9015a10040ac8c2308521f346e241599b86050c6b6852903b207446ea82ed0dc21c940ac91830ccd056617686df0e1607446ea81431ada370c0ec8159015a14a401783591b9204445728527060e090484188f506820d8c47b814d1b8a13ec2bf82f9234a0f7c47f430785da1b8439281431ada45f46e142ed828635b46e181d9015a100404982ed1dde050c6b68dc303b20394017814d05e3050c6b68177008229ea176c0e502b2000412080cf060d07460a18d6d1b860764056840103a21b7c391809305da072a0e8c529005e0d643ae8dc882b302b420081111b86050c6b68159184607640e88dd505e2371420e8dcb07de3c0c3b683b307390bc6017834485db03941ce41d1822202b40a18d6d1b86056461181d911fa00bc4a784010a520d646e4908304823c0c6e5841d05e10566017894f015a14a41ac8dc906860442056c529005e0d646e4852705fa37141b181431ada00bc29382fd1b8a02b408885ed039e179c334800107fa372c29483591b92252c4a78407093a308c69585650e1205dc0bc90d5166d02b601781111b86149c056831302b20bf46e281d1039e17741aa894f12aa0bb435d8f0e86ab00bc293815905fa37142948a5c83a30564017852705fa371429483591b9204442f78363000205641fe8dcb005e149c17e8dc50a520d646e4894b129e101c24e8c230aea34aa0acc529005e0d646e481110b96370c0a18d6d0802176c2ef8159129e255447a86bb098e07640e881d31242308c21484211b8a372c784849b093a19d469587e90fda1ba437c80f510be025c06988390f1e22120acc1110bbe176c294802f06b237240ac8c23068710a4178c3631b8905666e181431ada076447e89030d76072c35e871c815b14a401783591b92149c17c8dc5015a372c1b182f0815b056421a802f0a4e0be46e286130a520d646e481111b860d0c6e98355093612746ea8d2b015a0fb4200840718461914325c3630ae919162f7865f0cca073c34182410bf61c7c0e545758222050c6b685dd219e2cdc0bc8616815b14a401783591b921dc40564355805e149c17c8dc5068b14a41ac8dc906c6253a1a1c159086a00bc29382f91b8a14a41ac8dc9022218846e6834307e224fc78083152026371c186835520410d0e08886211b9a056430181431ada00bc29382f91b8a14a41ac8dc9093612746ea8d2b0cbe176c2ee85650e8e290461190cf166d0566017852705f2371429483591b92044400083ff061e372c6e381591ba618846e68315127e24f449a83e906861daa0acc43712e624f44a682e906863d6a017c001005e0ffc6e581590b3d0736153820e82b300bc0888ae50a520734305862302b237248cf835b04b20e8c1cd8ad082b300bc0e6861103ee370c29481590cce09047884159822200bc0e6860b0c4a) (q (ReplayFast.packedGroup 6 0x4ec50744b1827612c24e4c13b13d90fd609d83f4938f04ec8d249b7827645ba4d9c13b225d26a609d91228ca704ec32942c982760b224d0c13b1ff125fe09d8fca911704ec7e0425182760942440c13b1ea921de09d8f4e906b04ec7a147f18276276a28fc13b0a3d096609d825884af04ec12b47ef82763d7c27791a313c209623ecc6430fb11fa622990088a3b10a417e41318262047a16cd05f0c7904667e28118826304c437f42c783b6271a0a0c1d90a3904ee09d814115da003c5634141827600440068ace82771fbc3f482c7153e050409d83ab00ad0b1e0a0813b05b20b1c0ca805515491fa63f782d9058e162c0ca8141027601543f447ef8012001c56347e99532003454e47e180460012212c42504b11f3611c8faa8f4713fc355479f89063fd23cbc781018d1e5631d91090f23120c1fd478188fe12141fd476f8842028a22bc48508ad1dae5cf8ba307062e7205cc1330152086c8bb80b88ec30b0c16081ec8ebb183c353475b846a0254063474f8cae142a3a5c217038e078a3a2c4e30c861a343f886748e4f10b4820842e8e47025c7d546db88e6150c36d80668e431c846b187611d351c863908ea309423592390c49d0936359a38fc341098a1e14251c78109450c6e180831a8e3b0c041c6416b82d61c5c3eb470d906620d4002470b84fe05ea384c1bb02f51bde1ee83768dc306f40bd46df9116222400246bd90ea21dc00246bb90fe2204002466980663f22326c035020d192e1ee803506f105661f181588c8b191457f8ab908222c2a322c645156a10245804645880a101c55e45d7828e0fc22eac03506f9167e13f8257037606f400d4575959200345714563852e0472286c22b13e10746297842107fa0fec38a84ed03a2117a256c1070139129e4d089a888b713c412c44578132031a223c44708ae127424f8e9688af3a642508e94888f35846af849b1ab90fc61f88d291a4a126c69143f19b5e128424f8da8876746d41db439d9c3634dc2508dfe86a70d4c7068d33094237ea1a9c353093e126c698435386a634f21b9c34f097d0d961b28de91bd61024613436586ca41f461643658822101c7044347a10e1172183c05515260162178c25d05d90bbe1f185c685db087c39c41cb812a04120b2c4fd009e04a20acc1c500f9053615281b904ad04462438634815b10741fd408588f22762017c111005e123c0428401012605346e280ad02ca0dfc1e983d5014e37341b98dc91ee60d8c1a340ad829a37140498085015a044429381592346371c0b283d307a20f540e588f511e623fc18a8dcd0aae176c0fac57b1205072e049816507ae0f541e98111010a05648d18dc7029a371420080ad028635b429385df0aae373418a8a27003d0596049814d1b8a14642898085080202b457281431ada05941ae8f5507ba3e040e4c15f003d0596042814d1b8a100429483570f9a37220acc14d1b8a024c28c8513005e02142008529086a0fcc22b8dcb14523c240ac835d142e12e20a6c085022210740a680930a2614642148415203e11620a6c0ad1b860214088841d1b9600bc247840107de1dd439381c903ee024c8d18dc7194a167c21c860f11f618842864093810a1004056802f091e04445728dc3016a024c278814d1b8a10746e583ef0eea1c9c0e481f70c22167a0a6c093010a1004056802f091e050c6b681651b9605341f78177230d0596572802f010a02d404984ef1ebe371c6e184a7095237540f98d2b048e249c1828922829b0b9c01784ef0a220214200848f0a52372c2168f0b02b21c141ae84c11b9243541b28b36812700bc0428401015a123c0888ae315ce2b946e181431ada469412c8dc5084e10648b08c231b96371c1f78f030eda1dd436e8eed1d8e1c9c0488093029a052c17781c9043609840d38315136502d623c85d4810b00bc5728307016a13b412c802f091e02d421a81651b960fc43b68eed010a13b418380ad0222050c6b685270396052c0af855d0ab618841ea830d08ad072e017848f016a10d40b28dcb07e21db4763808515ca14a4189912f07a60cbc1ab8dc51e5237220b2c02f016a13b41838ae50a52059412c81cb225e07d20e5c1431ada149c0008ae5016a02b46e1802f02ca12cc69584b11baa091c0e5871d1dda052c0af8723060e13b412c80850ab63bcc2dd844682cb3724293800115ca02d40b382ed1b8902160b28dcb073a1c2c39180ad1b8607241788084873b2b94183802f016a13b412c81651b96050c6b680ad0296057c178845f064e007c1eb830c8687179c13e81ec85e302d4229907482cf175c17d4165805e02d42768435060e02b4247811115ca370c29383e707e21dd439381c903ee05942f3825908b618341788655097105960568dc3005e123c05a843507e21dd439381c903960a243b68eed1e020f9c0a18d6d1b9a13b4183811115c62b9c572839d0bba09641a1823d0c7617c43018905029a052c12f816502ce0bc439c8dc909723cd4809863f0d150e76120802f016a13b4183811115ca149c29485ef046e18ec301866104b212e4178c0b5060e00bc8d98327071e0c3205ac307015a00bc2478ae51b86050c6b6800107f6372c1ce83b314d2371c8d1830f0e8a3d541788ef1029a1c3478083f1016a32921d9cf5f20e90e7600083fb1b96167c01784ef1ebe371c2788dc30002) (ReplayFast.packedGroup 6 0x23ec27d82091209079646a89030a5213d427684f70b6623dc32f88fd120a16543208e1a82d30f8429482d305863d440ca8051062213dc8a3413f8d5e20bc09b88ef09ae0bcc191841d11ea117426888fb015e11ac05e86e902261e1c0ad83bd078e235447b911f11fd044e6558cb7086e32ba018c631047a08ec010801b07c20964312862f0b96000429382370462085416582d31836028409f82fd006201ac7a881130e5607942f5801b0f7a20c40b488a08f7b1ef43e8808d18b6080462547d19052056c41647bd828635c461381d91bad1cae0a180e51e1907962e581e50bd723bc46a889f095f056c01741e5803607944508829113a213c09b8471011a0a4401980bf11361b9c3768265033e1cac15f81e31562080456041e5828605a44188825105a056c019882b028e30342038d7482d3050c09b8471011a02fc37386ed0e5605a413281e1059e056c61281d3181905a60f2814703c206840b482cf917a00cc42b41e1917200cc429416982b60a448594113804a0004050801b0286244447c88ab107a252c47081370342056c148811310c600cc463814704ca2b7c0b4411384ce022426980f915623c6416740318c5e08f411d802100360f843188527046208dc312813f05fa0cf417f80010142096460d85ef0b9614a40a1821505960b4c1618fb502f604248ac83a919fa3d7c257804d09da13dc129866703c20b9c01888f9118e22ac089896885cf214442a884f10ce044e0a38b408063133c52a8031105e044c238808b1ef100c652a80210626006c02f8001180e17ac3de82e7006222f435e882b01522fda2f5c4cf1052228c43988af08e203447bc42e7980e050c0a38beb183217ac60241e18a4e0bf46928447122a232c47e894f125225a443381a7028e00b460381e0827f0004050802100360f8412c8c1b0b96050c10a82cb05a61f447da817b0212275c17383231a4a117409f8967122223e4463883d10c602bc044814717d504fe0a18c1f027e215c428885510ca051c60380af17d5307e0a1882f105620fc6038147183e3fbc60c49d78a520cf479c83768fa3008400d83e104b2172c10a8025006e00d40358f511a52275a3dec4cf14aa1ef43e84a5584c209ac1338a549a5300040508c1b00420b9c1918d2508ba34a4470891111f220f44b3886302b602246994d299a52214c42b885510ca20940ad8c071a6702bc5f64d29899e04fc3e8c82f1056301c0a387d09a4b22ac414813f109d3466165868099fb3d7c27c805c98db08b46364cfb8386050c23f823904b216ec0ba4cf78d6606bc39c4ce589ca13ac4bd4ca78ba2088c30d4c8f828602540f64c8b88723ad260ecc1d19e932260088e7a944f00040f9829f144d30de0008c36990f000420d83fa98eb00240174c6d8552083a628c479213a04aa623c913060224225dcc02f11be01740c48bb8988306d40c94c37890211ec1fd4c2f861e0c3427a8c2d872a0962615c02f184300346654c1d802232da60dc00107f613b41fe4c118002113c7af84ef07fd301e047808d10492fee294836f06ae0f5c01e4be9931625bc2e889028687149c0a181f1046a0d0a5eac0011252033435d49d787b20cf44eb8374977f149c1ec83db0aad2e7600080c3013d2e5e45888b30a7a22924ebc3d904b214a41cd89d713663d7a5c6c9610602250a257c0010246037402e80db095e0a7c5b9c27704a929de53b885096bf24cc2ca88d8968300040a183f10806038259dcc1d1b3a36cc2088c18966f160445d4a13942603d2593c5a122692c8e0ef8b228c2f05e41b486169627077c7164a39947238d42048c3a94df29bc71c4b0b828606ec5854b1182862c2e139817a960b2c140ec81df1d0d2c1663681db18a12c0604680be95ff0a04578c143037e05f2516c14304e629ec516803c880700042014aed807a05fa573c3bd06820e2a572c1b303292b8e0068bfe95bb3d5c4724adb8002149c2f780a318652a6654c8d208ef31de472b4ad99a8a126c6a34ad39426178a568c00104e2100a567c30106312ae655c8b40958f050c49089570c862d240bc8d8e95872a9445f4abd82c603b255cc36316892ade15f8ab58df203d2552c9310b02248254fc931125e17344924a9d90c60ba442f4a9982f22cba549c8c7005a252a545c0270052230a53dc14302fd104e26c83e908ca104c3c3471f89b60ef438f4a7790de160442f4a6997fe30cc0ff8c5294bb000429381430a22458446389e708fa11ec23f844d119e0c34415821114ba22f44db801d038205d41618233025e3f3c45d85ed10ea174404680a917fd29761d4839704b2149c8b09195118e0eac2948f3910ee11f423f844d1182233c4158211117a26dc00e90e10382013c1bb85c710ea230c46680a905d214f46724a53844e14fc30e4a418362019a51dc081083e04ea514cf5f234613bc12c4a2781ba09d412a4a2385060412197c3d1065e0be250bc4f505f20f444de4a0f944a0ffa196c32d003d24de0428359006a027a487c90d121e00122b8c5711e7104ee09d83fa926b0f4c1ef85a882cf24d449b852c827704ec0b349bd827626f2212c13b084927c609d9142829b04ec0a6408582760212327c13b0c9d276609d89d888b704ec22d40b5827602d2286c13b0a190ece09d83b28b3f04ec2cf49ef827642924f6c13b2369276e09d89ee93af)))) (q (q (ReplayFast.packedGroup 6 0x16441f48d06841318440a1820902b61f4446a88ed11c6175c61242e7890e0f4c12c4267847608f4694878704b105b60ad88d4827f080c79f411182da04fc601811b006208ec11b8231047a0b4c0108487022209647a582cb05a60b0c173819504ce20bc47b88ff11aa164c0ad8cb3015202bc43d84f911f5099e173819502861be43dd84af04cd1eee01780010a52050c0ad8d4911ce163c476869509ee13c427f825506b623941ff80e307e11be63198d791b2e07fc64f46338c52058c75c81db1d0918a63148e1682db04fc6018031028608ec11b8231047a0b4c16188ef121a05b4010848702220964167891705ce065446b85931c2e35e4314c1db1bbd05b611e82311062243411b813f1806046c01881430476085416582d30586006c010848702220964167891705ce065446b816d02c6164c6c442e78a521a7c2d642cf85a63d2a09fc23b047a04fc0b4c54f004104fe017823d0462300c3198d250c52046c018823b046e2acc12c84d70a7600042948143042a0b2c16982c3066e0b3c2c585b10b5a3d4427b84f109fe1a64021806b07fe0d6c33d825502f610ac1bb80e3014204141738169027e29542eb86af0e2e1be44778915121632641a0890c8e2f06bc0d388cc8df334e43758892859f050c0ca87d11a9205b40ad868102fa28f2133c14302fa1ef20b6c14311de245c46b81af04861ee43dd86f90e2e05b40a388bd02f600dc01282cf1216099c04484d301f1353e46f895f0b222592104c00104110d96025876a841310ac0508365107a25c4470820912cd3526486815b11bd1f463e888309a7b11547af4d39826e1acc00086eb110e1aec1e082891e2d34de12e8269126134d63fd870322e934ce2d1819499af3e4408f4c03847a08ec3c3c01b07c200823a8c5270b76156a315c5290b7616c21b3c5290b7616b208dc031047608dc118823d113e18ac69486350ea2046c28989b706cd046e11d8751115218ac0188d290c6a08f44148137046e227c11888a10a52050c10a825909ae00842a788b10d660f0460188ad0c5e11ac60f80bd0bf21b9437488b71f1e1e1c27884ff06b622bc4398c9909220a4c08d4c03916222a441488a10a52050c27b84f9116e16b4439858f0152335c6598201183d1d46694862b046e08ec44f80310a4e08c411e8c030ea134a611d823d19a3121c0104c038a320f4c1ea855b0c6918ae11b823b113e08f401882310c56300c3a883d70035300e31582370476227c11888a10062000411e82cb0586349401083e104b2300c34a84f109fe19ec12a88af10e622d445180e31ab5300e3158d25047a08ec01083e104b222a43148237113e20a411888a1006200042948143116e184422a84f909da0cf4439835b115e02a464c8341114e346417988b50cbe02844558641011a300a64cccff1932076c6684d25847608f400d43678a7622a428983bb105204dc450852902860b0c456862f09c211ac60f85f9116e1aac2c585bb0b6222c45598f510d660f841ec8043100a229c0d8916d0f5e1ee43b186d90d960e2c1b3806499fb080462dcccf086e334a613c20119651d4612c87f10ea220a4450814304b21fc427e84f5116e175c4568c258bf2307e66d8ca303b6346a602c17d114e22c42bf889a97ef24e41f088149683050c0be4adf921a23dc0e38922958f230c56389549583245447e81c712512ac64858a61923615ec48b4a59916a229c2bd88b093af13dc32f49a788e211d449d49818a4e412a433c0cb19011ef644e814711711cae0ff8201180118be45080af1159189646283011191175e2eb8913015222322ebc0ab015e21f20f2c85d10ca0c0443041e1811a02244314169800220c44178839107a20fc413870d104a132c603829301660984065917a827f246c48188471302225c498886f09920a4c0548261019602248bd40318c4a18bc318823b046e08c411e821505960b4c00d802107c2096426b80310bb604fc0b4833d05e61074214845d03c207942eb8979108e22d4057846b022602f40ad86e511d63e3c7a8804d0086225c149811e8baf008400d82cb05a61cac2eb8839028615ec2c085c902fa269a395c94d02860b2c169857b0b0217240be8a608baf04dc10a82cb05a602bc2358113017a1ba42eb84d109aa229c42f815b021223740358f508baf1abc3c385c90bae25241e089508baf0ef41e3895e83cb050c485891b0af616042e4817d14b1078626b80010a520b2c16184ef09fa13ec32f835904aa038c08285eb03ca20c446b890b10ae246c489891510fa13441378089052e02ac0f041e58002038c0f285d68bd701447a845d7905a214c47588e311ca21e413784d5011202bc14981e1819a45ea0b4c02100360f8412c800105960b4c1618c1113f605a42168087013a03942eb889d11ae20b447586af04d217ac7af84fd0752124c43c81e10526069c05c45eb8a5213d427c84f70b6601742e386691479175e0728c11000214a439584f509da13e427b865f06b6017412a807d01c6175c017815b0bd5175e0a185d68e570394608852902863d7c27784fd09f60ea4249839b0cbe19a401a90d504aa07942ebc8a1059e175c48a41e58a52197c0f285eb916a22bc4398d5b114507960ad8353130621041048972827f008400d83e104b20854477882f113e240c09f833d02d223540ad81e51ebe) (ReplayFast.packedGroup 6 0x25544618e7d10bd3c1e35986b113093c1629483b72312066a781c2ad053e19825d0cc1b08b92e065c08ba09df313cc15080d9025929ae148829514d5390627b8e409853003c6144ef782b6164c5d14ef5828600dc370438d86020e32778c29d041d3bbe157805c9dcb21ac0f2885d10a621842c985411d49042e08584350bae02cc4184ee38d5a3b7e275878c8f0b04e423387849ca713b412c4e39890e0cf26dbcbf903d92e6e21d820712252e065c08b690e222e6a680c4ef1b6d2cce67a8d01070a2dea348c5f916661a42676c01119d902ee0a884771f3202ea58eca8303ba076c58e4db38c0a4522673c2e7061d115e11a845699c701ac18347e185c21f825fcc0fb007528ce02b8a3300b12fd6155912897e736cc0ee8d9294072fd45018c0097d72fac5ff8ce7080e34225f5ca7317f210446714bd3994232540ee8bea94e710242028bf28d2317e43484a5f809e04ba52bca5714be09945394a5784da09a452b4a8d8a2242aa3c2c3cd0f092826180804717a5280e21b8bf893ff28244ff84cd099e280a4ffca0913fe13545464a09899613442698a0899a3093c3304a6f81c204aa238c5db08550b7e23882e105be29bc19e8fed1e962afe0e2801e94df3fb455f499b83b2077c66c454b8d5a3d62238c54b028611c411bc27d046d11c62a58471006200043cf8d5f01460964018863b13361eec27a8a6e95fb1ab4570c1330f191b3646a82970d99266e34a8fcc88e3152c0a180310daa11c44cd8abf891633424cdc0310c76096434f85c088e3152c238899b14df18441a88f4a933711f412c84f50f751e56044808b11f11b560e1817488e32bfc0188001028608f44cd91090c7618dc6b1879508c6172c10887bb223e11c441f882f10622124415882d0bf209940cf8a6f0daa2b8457e81d9157d29be2c585c088e30844238891112ce25c405785f9199511c609b8211061e2bfc238897b1192244c47d88e304ca086c046819f14de04fc79381e288e304dc1088aff1c7202bc45e88d711de2474132819f0532088435682bf0dda11c271cc1370422044c71c88bd11ae23bc48e8265033e0a64110808d0d5a45e271ccc69011a057446a4c698e562fc2629c211128e24ec4798909106e24f404680af0bf230023ddc529228e1702238c4710f75313e17484cb02791e361e284cb0f1929be35682991f4928e635690709337176c4cd423d891608f431d4a1b83122daa2ecca3914de394a2a5c54b059a1a0450d85d91e3e17022a5ca1b0a963c7c2e34c19989e314c2028c4a9697306463481db189d1a4614a8690966738e42224a8396662a0c5a54a1b9e960b3433f428f8d5a0a3c50d82f08bbb1ab427185f91eb108de11b85dd03dd2b4e14d868c81ef2b4c07b47c38a26146422c474983be3ffc0b187490f853b7627784f300b93b5e20e83fc9d9b0e3c80f43498c1e183415183489d8f03ec04e4ec3889e0962073c1a901cd04f6238813c9d730f4c1f080569d6b0e4c1ab47078e0e0dc429183569593003c5644ea389520822616c3a7185938de8048e3706193a7e27684be9d370b9478f4e99893e12847224e978a323cea74ac1b302f93a1e279909e9d033d7c8d184ef13d939b60ec8e81080e39b2742c25d038e198c399824a8fb7122424285190fb60dda73fc0cd01e939f60d484d501cd36a614f89a893b70d2435a83b71b5211344ed450d84e2143273bc7410ef6110a72ec4ef07a20962726c4f513790cbe298901720be406c23c84f5065e09623e2c4830f89105620a901e9c970b0416681928c6318c421390389c6f13d471b4e4987f6112c12c4e4785be0014293916105f5390e115820f058207ba71cc77d0fed38de17c82fb07a21092718c02100360f8419e4a0b9416028270dc0dd224e038270bc2cd05a607ba70ac42121393836763875f14413816851809e9c0711fc04f4dfd80e6015a3f7c7ef07fd37e67af91a30fe137be21083fa9bd70abc7614c0389c6300a6eec67b05aa0a0c05140e79f76009c073456d8d2615b42d74ddb8d5e0a3484a47c9807e041a2fdc5fb0f923b526e3c3cd1a491c761df871c844717441114daf809e141a0b5c53f02d6294a366c4eb009616543664cd78486012c14b8cd68ee70f04842438d8782164c1218773071903de26a826f01ed36ae14984e9023d36a627783b4827f1cac09f8bec9b4b0ab43534d9f9b8e36760068cbe9b2f11ec12c4d7189e212e26b6c3cd08ea08840448fa09ad745b47d68a409acf108479743c78d5a16441e38f589acb070c2a9913a8f1b11b4174878c9ac7153c7994d6185061932199c3331e49088e111861e9abf176c31e4a3f805228fa6aec62704b1152e2a58f4a9ab70a3408e4d398bb618e2694d07f20be0df2692c0450346019a653c0a9043602f264fc46f194d1b5e27486d6863319b43a9831885670adc159917087730ee413f803c99330be400f8a4d0c953096245823d0c71300e2fc868c8e3b138438e4b438c064042580c6b3051e163c32184e720e129061e78a409567360c0bc8b428f77088458046f988fe0962133c3d11e8908ee05580bc841311441ff411b83122eea088c271053e095a018c2670a2200c4118811109f613d43088635000213bc1ff823d09fa046c294823b046e006c01083370bd6153c21585af041220c448a891d1226235c48b89110bae)) (q (ReplayFast.packedGroup 6 0x431f802f18fe07e406d85bf8266050c13d81ed03de095c04d85cb033a259c2668dda88470744030863f0422244c2df89770846195439685ff0fdb00bc1008cca8bff18fc0e885bf12ee018421186550e5a28a42ff8cce8e5b249c4bc82630422244c4468527015220fc612848b0932172c04388670e5a259c2f784cd0eb619d443287ed01962ad2433c2110f172b2448944238422244c493888d000225cc071842310ce28322dfc2111226073c0e88927111a0184000878b0b7e19544b980e30846219e06885868b7f184c1088913124e149c4bc886711f617a40e385cf0b7d219e4bc888d0422244c054883f0c26249c000852708ae2af44b385e701b621942e680cb0b0e355a3c5c613039e0744493888d00c20004506865515a61e2c55e80db10ce21923c5c9790c26149c3c588fa95a708444898927111a00040e388fb157a036c43280cb0e492af6293814304f607b47c381ee941b08444898927111a00044b980e308460344392cc7d040232320e7c88d03a2249c146806102860b0c16982cb006225dc392883f039e23ec11582330bae22b45508a0d04c2097c43288c91d5e05ea550c1a1035e238c6998974839f1c9441f803112ee1ac416982c3111a0744493828d00c209740e78211045a17c434988ad032a238c0d0805b0a7614fc2a18975227624f20e7c1cf0e4a20fc018897703a2249c03085271226175c30781c7084619544bc878b8bd2453a392c03112ee074449380610a4e08bc11a89130c1e23ec0e384230caa25e42f485cf19b216fe6f082071d1d108e493888d000225cc07180d11ab232041038d2c8427037412941d183a2223403082a30cba25cc109865712f2131c29381430c7e00bc21185bf12ee07dc4898351041a08b42868215045e22b447d85e9107e09a46c58477157907de01781f703fe081c3078e2e8b7f00bc00085270062083448985d703fe20fc69f8e2d0916126406e85478eb6025c2f74423805e07444468061054619744b982130cae25e429385cb0846244c2eb81ff040e20fc69f8e2f049e183c34a80310916141412b8259067205c42df855a884708441a886050a1a25dc2e788fa83a3223403082a30cba25cc109865712f200041ff8241028618fc6618cbb192631fc06e84230b960742211c527028633242a389130422181421145479992050c6498cbb005e07dc1008ccb161e183c3108613198a058c2db918d0f16151a109c0c9019a094c13a886483a3076c77388fb0e4a1fcc780803107da17344bb406195422b4c0e88061005e08041094aa180c208445504f6191da17cc4744f55926617cc4974f45849a1ce2550c1d115a600bc1008aa100c200042948f431e7600c47aa84830c7234e42ef86610cbe23bc5148f5d1e8a423c6f7879713ca042c418885701122fba7aec437087632fa7aac00107f624447a2843708760fa465f8a2912293d16661843f021630561c68e3c93ef27dc0ec81db18c127de4fb8c149e5f050c5a58bf3028607645a541d195a63cbc7a281d09e9f24142f989009e8b10fc2ff41d19e5e2b4c5508061042207447a18f3b071a042c65d4f438be617dc48e4f3b931a17e448c41d1842200046678b990876042c48e8e730be60fec48c8457047a30940e884989e5f2b4c0308a4f12f6084448985f5173225dc1878031202e3cca5cccccf040e3762514c30f090e28a2396c0870b96176c2ef809712f223ec432821704d21cb42f14b6d96da2e62794c2330fe53c961f185ac9e230c3c3ac4c05861e12245144b038422241a569c06118552b3e13881ec9543018444c8aa1111a084443e85f919962b260ff802e95432234108887d0bf238ba3abcc211bc50e3680b823c85e30e441c9819680c3182c018861100c20ad6160820c80c3182c01886111e160ad43058f2505e2087c03085290cce13bc12c8e5d0c160e34308446588ca3c4449e438d87aa00c40a1835102ea3012178c6230d010ad6030860b0a521844018820d053a199c27782e702be3c6c30585290cce13bc173815f04b20a3e2458020843f188434040618c1600c4308852900c23c2c33340619ebe050c3058f25046e18442f880010a5218fc32d8f2f050e0b0416282a50b66017403086bb111a2264443887b10f2138c34685950ff21ed410f887303420a3c5648b02843f00c40a181750a761544121889280c314a42d980310286339403081750a7615542a88d4f043e2b4c3fb87f90ea61ed417888df1272257c1e582b485e33cfc47188db08ce0efc18d421f99ca25ec4b288ed128e2624025838c80c3339409985290b66050c11b8f2912f624cc4b28905116e23b412e821f0342012c55082f10f560afc7c787570db2356c08f80c9019602ac43888491446041c04b802512e2018441180151ac2251c56789569e5304cc3568ad31e6a3cec79f88d5113a3ca40d781a711ce2bfc45c4f3f809616545da4f3b924623dc45488df03420bc2797c60b00623cb610686109e532364178889c9e4b182c01886110a521984785c29d04191d0606b8f0a87d7119c18083bf07d61d02791c57f0b02261a78dc3d7003d353e6a790b50b2a164c4c44f158eee2ea2787c5bb1e1d3c4e58b836b17951fce0a187f29e2311b423389669e1f15b42d4819309de3c361cc82589e1709d41294bd589a2134c43740cf97aa033c065888e9e13) (q (ReplayFast.packedGroup 6 0x2f3443c815b034205ac70988930a860f7c4414bcd843a0ab40cb81930b460674449853f02d62d060ff8e88836f219c059891908d22d045e688d7055a065c0c990a70b16168c0db890d122e203462dc53f008e35aa5e6c513030e2f3412d8c5b0d560b148aa89170a7e396a62dc5290d36095c2de807b0b620f4c00f4bcd83420a5c11386b102660eec39f87ab0d921f5c6928a53101a0f8c48b4b4182860b4c165823511de2d0445e81471b192b8605d851315c201825ccc8a1016621ca570c72d055a2b841cc8dfc971b0a3405d91a3183a02ec0308ab58d2e2ad2570c6ab032a0d443074ab58c1e280e106888b845a08bc3c3484f8992131442f47c188d2119c4a147a79dca213a34ec6af120223e443d88f30b9a2b8234cc4e509c2221a221c4cd09a2252a146c5f10176468c0e780610002084434c83e7211e0ffc1fd865d051a042c21f84430d3a2e646a9887d120e032c42b469d840621f448388570196350a221c097020a0b2c83c428d8be20a34017820119750a36108887d120e0a3448690a707ae235c4068055058f01145b5428d90fa0a342218b6b00960b1a221c87d09ca010c75c811f12121bfc23383010efa110a34cc5f10176468c0e78113001a0bae7ae8cc2858f011c46b880d055a04c60db81928177073c0308001017604c4163830f05d6122c3c0860f0226101c006869580021e0408983290a4e121417d848b19da2444293843707d2337c48a84050caa179c67944078916183c0008781061e044c293848505f6050c0068cdb1946342c67480c314060d0c20381d911f1193e2f680c30685044e089864f1bee10e470542eb858e0c3c00081cf00c2096434a84f107fe0bac0898c2b0c9f10ec21f8df085d7018412c869518420004030825909e20ffc3f882c7061e02ec0e7832910fa0bac48643298402081c62d42eb80c21fc412c869d0d322b4c02e852909e2193c00083ff058e0c3c05d81cf177a080448488d7156a0c040258b9b17990b1e09880bb039e01842948489139e37e412c87f10d2a13c434e86990c9e2b4c02e82c710fa243446b804b0ed62ad46108b9b087e2f32163c1610166221c5de81ff04060bac21c8df682c3044c67e8cca826301840b08131061e0ca46fc413180c202ec0b08583039e042c09882c70262058403080bb0b06073c08587ed0f82149c0b08c7d0aae018405d8583039e042c0008cdb199e316c5c6873d0b42425a163c5f7183904c63e081610a76073c05d810b000201840a18831123204c41ff83fb0caa222c48d8419190e07c44778bd30b9e266c3d34131817620c43e089190452073c235887d09ca31f448481610a4e15742ab815f00c2160c29d810b02262ad428882c7121a429c2d088d7076e0a5c0218130858f050c1808ccf192e0b1c0a087a6956b09643f88ab4991b33641008d1a98fb073c05d810b00c205842c189cf0226332c62d820118fa0cec3f84c819a1608046694c7d82262ad4587c33b04b12ad6486887d0d3a1a6456988d700ba012c50d8b768f83018405d81610b0614ec0e7810b000200c43e08df904b21fc426b84f10d3a1a641ff81131842316c100887d121a2ad44848d63122e335c46b8ad3832a065c0db8056956b0c0465f47c1806200040a1848709060ccc316830f07f6282c50181f117d623e44cd8bd28b071a546ae860e82c301840b080310b061a5412c8749890e08ea2c1c0311e6608ee0a1858282c300bc05d860f039e042c0b08f110176183c0e7810b02c20184506875882c3058405d860f039e042c0308749139e283462d820110fa20c448c88a109ca11ac114823b002e3f143e04a0d865637e24e7c00107fe30dc44547498176058450681cf02160004030852702860c3c010801d038205d411989cf199e335421b8cd307fe0fec32a888b080217a46438cd90e922fc24e7c20110fa20c448c890911de07640ed87a70a7a245c17785a30b42235c02e890d0096273a506c60f039e042c00080610a4e050c6518c95193a080443e883112322284272846b045208ec30a86e519423e3c3e081c1002e05d418782331fde17a464d865507fd1f0643e880d22d6235c15690a7036a015c0c941618176183c0e7810b00c2050c0af80210f82324c0af810b0042183c0a1816302c2344c66a820110fa20c448c846b04761bb43ea861f0b96076c47781f1156a0cac61b8a0d19dd2ad60af85271bf238c46778a3b141b10dc68247c18002073c03087c11bf2096408984f107fd1f061958c370225042e08585d7104d02ee0e78061141a0b4c10a8031045a08ac11782110be21a543498259017630dc01040bb8a4e1f0400085270b8e02ec0108335090202842f68ab50bb22224055883c956b149c2f6814317d623e44b6896b17a614fc5824a3590f202ac41640bb828621cc41480ab192620a444f88b30002149c05d8b97090202842f688ab133617445ff40bb99aa076405d4a0d8e5e0182433c5270aba0f7c82445ff80ea01522dfc5ff005d108e2df819483a3065c47141cf911a01840e784230d2e083448980b103a11cb603980548bff28d45d445bf80f6065c0da8eb9003d074665d8423039e018434b820d0c1e244c0e88927111a050c31f81c711f608dc4bc85ff019600bc43281f90b7d17fe0a18423039e018434b820d0c1e07444938913038e23ec11b8979111a) (ReplayFast.packedGroup 6 0x6d412b82511342064c00e825b0cee03540218243022602ec24c8329010e1112126c51300c2165c0e782af0b761cfc0a1824d051a095c209c27f15d90a360d981bb0c560f4c3a8424d8a2601842cb81cf03d2093406a89a10a26165c146850684972034405880f04ba092a15dc2bb1191081648589511242081447a42bb919a232c46188c70d661314209424d8a2601842cb81cf03d2172c1578731049907a628c863903d109362dd80c900c21cfc29d858b077618fc394824d14ee03dc2f18a8b0fd63ff440e424d8192146431f819d056e0aec12b825103d20a1456186390bbe27fc33a824d0fc51cfe29483d703fa01342d8473180021d3c32a80e08e53261c4aa857f11a1111642b816b1235092e144874b038e1ca4398824a8773240c59b88f4843324344af892311ee081635982891d09073e03081cf0a0d07f629483d7026216c20a7c289029d073e28c863b039e0184157820f0a26165c2c591a30286010c1cc828d02ea095c12d86f31f3e01341dc87b31e0e1f94222891912c2261440f84e103fa35ac09c81af043225841dd854112860f644a9877b0e7e0814017477b8d921da40328369071507f66b5802f027206bc10c814302c6366452081fd237511161dd877b088a1ec44af477b844e203440e85f70a7e06bc5868e131efa3a22222c3bb088a0f643bd87b112811dee0d683010db511162948357088a1ec44a844458272138423485130776200c425865509760f9c22285f714c11116234877f088a13443bd89870f96294a425c7b112f91f9678383bb114222cc45488b1100a11a42fb84e102721f941ec88a70af622d44018655115d200e57384c520291f964528b9706023a9a1dcc0430a3218ec8d1908f0f660ee40b088a0877314645e68787003e031c1ec8ccb02c203f41dc890b086e203442b802916551ece4bb88ad12ea20643d8c53f1ad51bce1cc852900b20f8c2d8428d87321bca0e7c51300c2165c15791a30a3204ac2838399039e18ec14682570de7063c03a8058851b018484780c9055e083c0a1863f059a096c1278175051a244c4938977115a087414486b1154210f4103820304962bac807443d8de6050c0ff8d9902c63a22146c113051a30aa211ce7b08723a0a146c143173610fc1948da11d42058c45041cf8732010c03085130256423c107858b2346146431f853b0b7618ac026818f04ae07a431c85cb134219dc06a82430226073c194843f087a245c406890d03621dca121c975103225e48b688650f621f942f141e98b76149c19c8556839f468c12885bb0192162c28c80610c7e18e44d0867701aa0ce405dc5cb04b614ec00e8499010e07a405d816b130e35ac410416b8bc6135450940bb90b2215442b81e5038e39ea030c52700c2073c05d851923460a340b580310486084431d8639183a042c24c8b410672156c009817108460ab485382c68847021c1dd852702861cb43d9869b0c56095c1e8867703d217bc04b803d02fe108c4018897109639f443a442381662ac21f5c8d7016621e2163c1b51bfa064a121c16b006202ec8d181cf00c21a5c349860504862d041f58423058e1bbe0da8194858f0f5c1e885290e5a066c8cf8655058e224c55a8884858f1bbc1638b6b008a2d9e46e857b11d50b1e16388e68ddf204c410857b1039108e569872d0846221c46f895f0d66069437782c710291bbe48688df052204cc02f81c117ee095c233801304b620ec653821b22ed108e569872d0776050c211869907c207040ba8257002614ec12d8b670096235c46d882d08ce0c6c3778ca696cf21f443c8893104e0a440d28593026e086c78b469998fa21e40248802884714a45b78b6916ee0c041c18a1b16e2236c1ec835687d702ec8d1816b00c21a5c349860504862d04294814308461cb41f5801f07a60f6419c8b8d06ae1f045e686990f4e31f45b3816316e931f6025804710111e9e656838516d11a6640a88df1a9201145b443eb82d602ec0e791a300c21a4c30282430d2e2d043c38499084600c414685190a4e050c1f083dd07ae01ec03c855b0d32095c31e867703d217bc0bf80970f4e04d41f58bcd15ae31f418086251a92051c6484c7d8a4e14a44a281670b0223025e6c1431956325c0b18cee87d7229445888a9114e1acc5ea83ea971b065c4398805116222a444e8593008e2dda570c03102862b825a0c3e30062050c0db8fbf0da9090e030816b0c0a1a4c34b80310176468c0e781430216108c39682430032004c3d98ae18aa21b523d9c7b310f2220c401889315c2221c2c9830100922f42570c52907a2066c442919f0caa2ad62bd88968f670eec294813309ca02cc46b8917121220343598467008a371c36886c90ec61e243d9890d07a2066c485919f09a2195448d47b38b261c72121c72d07762e640db87c10166235c48b8ab5003e24241eb84670a82243418d87b304852ad6294814307c20f4c1ec880d121a0d5c02285931ad61dac504c16317251f0643e84af10f106de1f183df003d05ae05d8061156a2b845c6828d0176468c0e780610422042c0b582390032004c0db80b3121220343e083d5141224323e0c9091232149c2ab89170a7a396a0dbc7c10a4e21f444a8883043a06dc2ab88930a7a2d0470941b78776050c1ea86d5110e14ec180875482d708444338b99036e21f444a821d08d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ecc3c347d7916e22cc4568b970be63aea3e9c2ab20491ece2898143038205d403989e88cc7019c28980610a52050c3c3801d06720f4c2d686ef0cc604bc16182c502e91ebe7a1897b0bea244a3a5c2a70cb11bbe15586ee8e671ccc4c2854112851cce29f85431281198e51b805880cf019c03082af1405165e29f8ae8839f050c41f8837039e20aa15dc0010caa195c070406f84961f5c428406780c20abc289800100de195432b806714dd092e12580270f5d092e400802b10bd081640681c7101d019e033874e80eb066c4af8917125a23fc0e38bbc80cf019c307803100c20abc037828304ae01d41028109093227d403a80310b3e00fa102c59700ce183c0378001050600c403082af04ae0aec0a182370a32149c05082050b96092a15dc5db0d010816033860f00620184157806f0506095c03a80871bd6032407d819d012e0812125c63d067205c42ad42058c7e050c033860f00de08dc32b824b027214a432a919f0b2e0eec293817f05760bec1bd82048577050c0bf81390a52467c1dd83d90662081615d8249040901be03082af0a2601bc09581c98a5203543a5406f80c2050c33187d3039205fc01e806f0a0d0726331873307a60f5c0e447af8fae204a399c5970cc61f4c39983e10f6601043d747d7951600b4403473380c2165c33187d30e660f923e9c15f0f630f641ee801e8b33050c0bf859912c50d161a285e39e46178a331c5970cc60f841ec87b08f6700f41a246638b2e198c1e883d70f6300f41a2803d0f5f050c0bf87af1e4623423d7c14302fe3c8c2bd88cc8f132a2c86f477b9e12204a331c0610cc61cce03985068cc701848d182af00ce1a4c33180ba8637119c18d472980d206c40d188e68db7050c42881e51565198e0ca819715ca06d403684688b33050c4bc88d1039e25122cbc0670d26018415783d507c6093405d446f838606da234c143115a226c45481cf114909360dc8194829f0abc169819501770164283406780c20abc28985970176093403383df0e7e06da033c0bb0062019c16582d30286053c0be88ce829f02ec0188067130a166403082af0a26165c126858b0afe254c36d83d922da250c39f8ebd172d019e2cc8139017600c47838061055e144c2cb824d05960b4c1dd80010286198c3dc87b50db2019c1ae874f00860e643bd814f08d2423c1ff865502fa00fc0838bd50f11053e05d85990cc61ee436c80670e9e010c3bd851300c2165c1cc835d0f6a00c478382af049a053c16582d30a320eec2378729004a00fc7ca81770e651ca61ae8139028605ec340872909a21e263c484e1118a257c0158f948ef70b2c169814312ea3e54012802b02f62322237c14308d211dc2378975107e259c7ca842f004a00a4015809702f621423a7c50700c1019e33185990176018415785130b2e093416582d302861b6c033817d1185019e3dc86d90f5e1d8c2c583bb0a520f441ec85b11ea2010c033873f0ef622b2033c1ad00cd1b6e3dc86d90b32018415785130b2e09340a780bb0596468c1dd852903521b6c1e883d90b623d440218065004a009c3a7477b91521c74452474f80c214a40a186811566079408391af0e97034c33246db92a21a0455d46638b32018415785130b2e09340a780bb05960b4c2c581430cc625d48b6853d127a05f434083d911923c8c4a646638b32018415785130b2e09340a780bb05960b4c2c581430cc61b6c0be88cd118645b41ec853d11811b6e165858b03521b6c8b6857d0a7a1a044aa83d912891b6e1dd852912a20f441ec85b112be25047a8830100861b6c458873f84720072331c0bb00c20abc2898597049a053c165866305960b4c0a187330af605f434088d08e670b2c169814302fa2332331c6811e45178e466857b11a1166605d8061055e144c2cb824d029e0b2c16981430b3205f44034599903a0b2c2be8681104109361f1873e829f02ec16580612346149c294814f07aa0f6c1ef8f9f15e20d5c01f82f900b2090c12688c904922532126c24d1182231445c862500922eb2126c52705f214a41ab8143156609240b38301129109260158ab88487050c40c8807102a20440e7c3011565053e2e580bb0062085416582d30a2601842cb858b23460eec0008143048619541ff817d029e206440e881f100e11a40d581cf0a7e20141168239101a1ffc10cc0af02c1073e566861e829f090c32a80610e9e172c05d851300c2165c15781cf0c7e162c0a182cb05a605f4126813900623c1c10a80610422178c2348599029e245c49688cd11fe17dc12e82890352055a0a7c24d042a00c42f1846902723c1c1dd81b1043217dc30d87d30fae1ed42dc853d049222ec0a788f0849306c409c8249117e097414487aa849309242bf892107b2247a10cc0311e0e144c48a88a1047204ac00e80c907a60f6410c871f1215178e7838919130a24bc4678249120116660a18599122e24b446688ff038e17dc0a38d988b3311a429f861f0b3245b2126c13900623c1c1dd8975124e23240d8825f049a23ec124888b1225092612f81b102720a240e386630e660922126c03112ee08541158233122622b4144853f1e2d090e05d80310a4e17a40e7c23504661e1a05dc0611bd6144c0308597039e07a42e582af0b761cfc29d820f0b16468c29385290c7e0324847824d07a20f645df85b10ab6) (ReplayFast.packedGroup 6 0x14a42d8804d003508fe4bb853f12e9053e018904901d6149c2f485ed029e3d7c010806700c2120419e8259085213fc45a414f8a4e00c42f6806700c213f4234825881d70b2c018806700c2149c075823f0456053c27e8259114e1f4c34084690bd9229e0a780eb00c2210e6d7801a8afb210c415857d108d053e16582c300c2053c40fd09102561cc629484f309fe199a1dcc031042a218c4b7896d09aa173c07641e1980e078441e414f800208fc115809d01d6050c16582d302fa00c403380610a4e423c42d873104b2207c3058693029e141c15d85c50bd20ee40a185e300d6008419a837909022cec4a543b99d7e412429385e907722c142f1895312a214fc453481f842208fa398c4ff0b4f182c108423f80620b2c16982c300ce0184294860f047e13f427984ff0cce1ebc1298123032644942d3423f81d6019c12c823f08d31204010423f80020b0c030812f103e0134095846900ce03ac018823f0c1e0b4c29385290286027c0f885e70e621ebc2d985a7999617146a785a6903f03ac00d446981d60b0c030812f009e006a075c2c300c203ac23484fd14bd11a60a182cb05a605f40308067000208cc04e80eb08d2010411680310586149c294881f09e613fc1ad86670fa60dd41298681024617b40c982f3224a23462e2812c903f01840338001046602740758469058601ac09747a393362fc2237c14317a611bc6b78b9b1b2511be0a18bd31e5e11bc5cd8c0c8cc723ec4778329022511be0a18bf317a607745cd8d7a88d300c4116860f04660b4c161852900fa05cc00b804d009e3d2c2d887a3025b14a42d8830f0c1e1ebc6a787e481d70004119809d045a00c4307815f02860b2c169817d0586019c030803b08d213f409780eb00de04b43d78b4d166a2cf45968b2903fe0502075c0310586149c133837d06f203ac355905b138e17b2234c14305960b4c0be803b0586019c030852908d20de41ad885b095604aa234c14305960b4c0be803b0062183c030806f025a1ebc125cb3d001a2cb2096c527028637ac39883b90bd22c745418b231661019e09683e307be0074096846f07c60f54289806108d2092c03386810582207c2dd8662903f050c40f406780ce01842e1c5290cc2444432f424b88d204b41ea83e300ce01840a185c304960d9c40fc6d5036d170e234812d08de0f8c1ed806700c22bfc33b85c3007e23422e1c3db07c62bc4037803f0a520f5412b82a7055618442d980590b8606dc2a887af167a002458c4469825a0f7c1f183db07aa019c8d1806102860b4c1658031045e08e40be860b0f5e219c01f84690fa61a04468806f166a2cf40b18b528fa70b2c16185290cc2197c06c82528d9f050c4ee4663832a0164097424b8a521984150881e825b019c8d185190a26018429381430cc61b3c09683e107ba0f5c3e982f91a9e25f411b824b0ab6004c03980790252423c3d98f4708e20606294835703021b6c4f481cf0f2a319430b8b24839f073c41d49e9828640746bc424b80ce018433180310a32092a4bec06700c204b429486610cbe01cc77c412d80c2019c33180310a3204b429d824b849618ea45ac7b31445207e29486610cbe036477c909100b21dce16681948497207c308412d84960f641e8806100ce198c36780310a4e04b41b787730076217c4358ae50ab6353c72c486b8a5226a40dd86610502095a42fc143058240623b9c3d907a2019c28980610f661dcc02c81288ee7018403387b30cc61b3c01885190a26000429385290556065437782cd0ab60414848863d1bde2d92096c24b07b2018403386630d9e00c428c8527025a0aac377855b1e5a18ea096c0612346019c367824b07a20f6442f814302fe090c28980590ee6009c36d87b3020e0b0409647739a9e234c46488cd118a230445c84e303621894024877290bf007c3778d4f168d092e03080670cc61b3c0188519028618fc42f86110c7618e445a817f11a201bc5a38143234605fc037824b15660eec4be8d4f07a627a44c48975103a25044a8891714d621ac35684e30272119c60184d31f2d27a62bf89570b2223724bec52911160d5c5a2838312be25562bf89488497184446988c9119a22f42fc8b551096163c44588c480df092c03788c291a314a43d981070cee09d433048b58a26149c0a1803f007a09fc3d9817d058a06ec0d9812d0ab60f4c02c485f8cc600c4030881f854e08323d9c52901aa034c33346cf8a2614a42d785ad0732272a331c06700c214a433185af0b5a0e6415583d307ae1b3c0c9466380ce018430586630fd61ebc29481430f66207c42f8d4f05562b943779049116a0f641ab803f066223446dd8b530c2e3aca468c03f0b6e20744a882491199232e4b0853f12bd22d603080670c16198c3f587af0f66207c42f8d4f11371bbc00f485f8c161fac3d787b3103e468c1e883d310be222e029819690bf149c2ab82f90f5e182c42f8e131bda37dc18a89471282164446d485f8f5e182c0a1888b10be3632445c5270aae1ebc3058e5a90bf149c2ab814302c62e5c11c8175037600fc42580111565212e46988cd0b2222e240fd1a31d56004470c47eb854e426a3d7c7af1e7625da3f2c1431d1a36fc7558c730faf076456b47b387ae1f4c6a7801307c2149c2ab87b30e6639623d9c5270aae182c3eb466380c2149c33183e10aae)) (q (ReplayFast.packedGroup 6 0x3342076c1bf04d6172c03084cf02420314106860f1ebe423c033851504b2118c29381430c7e1aac0c782571342096c33b80d50bce121424081e702ea14ec87081cf0db6166426a8553045203b20f3c0670a2a09ac2938061099e0484062820d0c1e1aac0c782570cee179c12c8481090a00820dfc26b00c2133c09080c5041a183c28a8527037e1aac0c78257050209e42f441bf80c2133c09080c50a52050c0df85ad15ca079a135c061099e0484062820d0c1e3d7c84780670a2a09642318529028618fc17587af04d621ac284843d037e16b45728d4f1d56322c68b41bf8a522bfc0df82510cc110f630787af1ebe050c4bb891312f6256c45688fb043a0a542738c1f0d1a1fdc21e86c70a761872135c061099e0484062820d05d61ebc3d980670a2a0964231863f0e6225dc489886512f6256c46486b1043a04d414a84e704d61a343fb87fd0d8e1eac30e81ab0a761eec4ba473180c20bac3d984cf02420314106885b211e0324033851504b218fc0f28a4906f107967af860f02261ebc23180410e621f94037804d03ca233c436802d12a507960208f5f02261f9423186b1043a079446288511172230c46984e7026a0a442ca83bd09a63d620f2cf5f02862acc41481e5091208644124829826a09ac016894911ba255c27382910b2a067c51c47319232243448e8857117a242c19ec6b109ce0ef434442eb80c2133c09080c5041a183c42d8f5f211e032428a80670a52050c31f86ab0e6207240c7825704b60cf413c81f105d616c4026803b06f201bc3ee8113103e109448c481f86521f9659681ff16991f764bc88c90f2b16044a642eb82860cf40f8808700c2133c09080c50a2a083430786ab031e095c13c825b04a21cc40e48f5f211e03247cf85530d620bac489886512f2249c47188c9043a04d426a82890e93067c55b42eba11e3d7c03084cf0242031410685150c1e1aac0c7833d04ae09e42a9814303e21cc412d81c910b60324033863f02260bac21285f7088b07fc2114425810e246c45e84450b0217344858911084a0dd2175c60f1ebe0bac66545538c1e25dc48c81f782260ca40fb8cca867b154c267851500c20484062820d0c1e1aac0c787310392019c12c80010a4e14a40a185b1009a0cf424484850aae028c0ba8a2a867b133c030851502420314106860f0d56063c39881c91ebe423c03382590a4e050c7a381610902155c0ba833c82c3183c0b0455380c2031426781210a2a083430786ab0e6207240c7825104ae0a140a18f9f03cf3b140bf416182c2079c2a9418f8a52063c836473185760a0c34044cf80c2141c26745e5831200ba267c0670a2a096406284cf0c16122c31387488a9707843ca882e899f1cc403087b300ce145412c80c50a52050c0e6812f224e0a1c16082c505561984267854b0fba17940f747dd80ce145412c8481090614a42d980610f663d1c468454b84b200042938143013e07b42a584870f3f17b4300454b8002027c29485b31ebe096424687e50fae353a267c46309121214203893d12ce21944bd895b11c604d426783bf09ce16542a5473180c21ecc84780670a2a031429485f10e62036433081cd04b21f4c2f88f5f000214a40a187af025e08dc241879f0556198c2d981e10fba353c6188bfd1736319a3eec259090e1f5e57080208fa717c424587eb0f5d1cc60008e1a8a2b031403380610002149c29481430a2213f427984ff0e623d7c1ad83ff0cbe0a8413b825301a61454091819d041a184461587af0c7208dc2ed8663014612640f080eb1ac6071457f82fb18a600ec1ba86db0486073c0378d6c81d714a42d681971a9e1f7461840c580ce018401880eb045e183c062848904b213fc096c7af185503163e980eb047208d4117803105a60b0c03380610a4e14a42ae80c50182096427e84ff0246064c09691250b8d1f4e16580610586207a38fc14318e23a2c0ec8dbc8c5f41240a185d9115625b44b5853f160a361a125c06f0495180630785530c022114417883d106217440f08a688c03180448c88ef122217440468c768c03050c0578cb718d2307c3ca88548aa725dc489896711f617446038a6883cf086448c88ef122217440468c6117fe10fc63b41618c1e20fc422882f107a20c408985d10bee3ab475b84391919053e67a8c1f15ad03ae01882cb05a60b0c03380610a4e18fc075814f0b8a3d2c88a860109fe3e7c2d0816104b208b4119855308c604ac28380c9211e03540e4885b00b21a0432586310c5e04dc38f87d103cd1c7e48c891512161ac438f890c8fa33d7c0898143065202bc67a8ca319b61f5c634462f9ebe20fc41b883b10620c040fb8cbe8c030b2c03380610a4e1f4c3d988b50d024244318873104b1058603380310a4e0b4c0a78f4b0aba273c2e2911501d60b2c030863f09fe3e7c2d082591ebe118c24086011bd6032406a81c910b61a041ba85ed04560584317883f0fa2044a317cf5f026e18bc0f3c97712e6256c0f3894c8c5f04dc0898d490432246448a890b03cf1ac438f414f81d60b2c030814f0d021f4c0e48dea829f03ac16582c300c2053c0f387b3103d079e2938031046617b4165806700c213fc28382590c6212048708108829f03ac1658061029e08ac0f3810510861eca0b0c829114222b43178160908713fc16180310c1e1aac2838843067b) (q (ReplayFast.packedGroup 6 0x154e000809f0a1214562128c388577145407684e7055e0aec13e807104ad0aee2738061043e11fc23c82ba8a2b018410f84f909ce11fc23c89b704660aee0e782bb1bd5139e076804f00c2087c23d830d09f2149c23f847d08f2013400085290b6626dc03584e70aae353c11d82cb04663f3c08484251862004462f44e781da01c410f804f0a5201342d985190b8909e60e285c4843f03b403084f900e60962076c16500c213e40a180ed0a2a11fc12c83bb043e154c13c806708b2117c3068693055e37ac84e84e7113601641e8801f04721f340ba8723010e06ec15d833c89cf0f542734279843e018428a847f02ca13e413c850721b9154e10f806109f2145423f825901da149c2ab886707aa16ec18686ef08b2016413c421f80c213e428a847f04b203b40a18031003e154c2e185d1223604ac03382c1058a117c10f81748ba3050c030851501da11fc2a985c3046e007c24c80310002149c29487b30146176c6af817104a2199c25a91b31c6e10aa2a9c4f9055e154c2c1c60308bd154e27c825900ce04ba2a5c30d08b105b60b688ee86db11e41b6451581da0072284c0010a4e050c04f85e703e10db61f990e508560db417c44e7849a016226cc3d507b60d5a267cf3d01e9073e00090a30142073c084446f87e63d3221ec1a503622022212c1e10a962152135c6030d5503b603084f908f609641ec826b10ee0b1409780ed07be063c02c86ef02560b4c16683bb136e0c9c7d58459010e427421087230d020cf62f1877a84d7018427c847b04b209ac175c32708bd09e603084f90a5204a42839127211109ae03084f908f6096443b8529126a086402c81290a0e449c33384b504970c9c3e14219855606520b2c061054e083411784f9011f08b44db406d87ba00ec1bd4067872e0c32030c067011e01b428a80610a5204a46f58a8902ca0e945b241658a5237ac4e8812a80cf01b4033851504b20184000852907f610640958deb15120b04577416193ee39e47dc8d9081ef050c0f8883f108a20bc41b88471076173c18089f71cf103a6000825304ea09c404e408f80c2019c28a825900da2a242948deb0cc204ac16082c5054e199c047800101d21cf407b81651a020584308821910be1f2210cc143007a05ec12541619bd61f4c3d78487003903de6f5812b054e184415582c5025209642948a3306ae35842e28d4f1cc200040a187d30f5e120c11b809f0c221f4c3d78663090607845be40e980c201b46f58515025614a454486670582198403382590a56000425d8f5308321a02062c90d11ae165448e408f8a5201840368deb0a2a2a24333812900ce0964295800122c215c47a9406d80c201b43d982af018a03a413f8257037606f40a1817f01f628ac2cf406d81d2019c28a8259018a018400085270286023c10c84870902027c8d085ed01ee01b488a81cd0c02141c3d7406d81ee019c28a8259043201b419583b681ef019c28a8259043212042938487018a03a40a18001011e027c8d085ed00c2048410680f702c2180418886ab0f5d0866047830f00da01840c0826a811f03a4033851504b203140a18485011e2e748d0408f80ce145412c8489061e1214245908f0002028c07b808e81d3019c28a825913ce03a20fbc527028609e2074c0e900ce145412c80c50a4e050c0fb8489090e120410c816104f307c40f686770bcd0586062806104d60484106908f0a4e17b40b041f780da0184074826b009e07da135c06d0a2a019c00083b1096e386a0fbc1f70039099e13382f8843303a4036908f0192019c28a8259018a018400081430c7e027404f8483084e03dc0f787f3039a0b0412d827d01c204bc25b804f0076154c13384250fba01bc0f341f781d2423c033851504b2122c24280f7173a023a07bc0c50c161a5c106860e811f019c28a8259090a149c24583430bda0bec0628061039a023c089840701ee1a543e9408f8a4e17b44bb891310ca259c47d808f03cb174453440e980ce145412c80c500c2149c0e481cf01d2122c2428c8f0bda1a0207bc1430cc611bc1038b9b1696077c736891081d301843d9850700ce145412c81e50902121c03087b3055e03140e78257033a034c06a806d211e032431f804f00a6083430786ab062216842a98f0701ee03a40fb883e81d308a407482191192249c12f82891e8903a648988bd120e235c48b8915101a244412f828b09b2130c1e780e883ef183c0fb883083cf207c08940f7827203da0f2c0610f6601b43a78181809e007207bc1370ffd01b6033851504b2031403084cf02420834036848b090e060407b8257031e1aac2c1823a81ef019c28a825900da121c24584cf028603dc870817e81ef018407b81cf8506072207bc85b0a4e019c28a825900da121c24182fb06ea093c12d818109163d7c0648001028618fc15d809f00820a142cc81cf0db607c42e580f702d6022c54941818a4e019c28a825900da121c24182fb091601842678121018a083442d8f5f000214a40a187b30c22438c04f823703ca0b3414086770c6e0dd402080210aa216b40ca8d4f03010796033851504b20314243848b0d0206fe316823a81db06f40d9805880db01842678121018a083442d908f0192019c28a825908c618fc13581bf01da1ecc0f3825700da0de40f2897710ca25ec4ad88c9067a25320f3c5290cee) (ReplayFast.packedGroup 6 0x4346865f21ca03a44f28107014200fc23f807904b1018e01b806105820b34165827704e209d40208b4700de01f40ac806301d300040518fab041d018e28c85270a520be4030814306da10cc32f80e91686004c43381c91d62185c6dc4039806e03b403182cd04ee09d431b803880c70184076803704a60b0c16282a30fe6018c134824b00c214a41ab90e50d02197a134c0370002028c05081070496005401f424b8d0218da031c47b00ba10d4294810500720d741ec89b31f4609644ec8c1b00c6154c00a820f884a2df2031cb8513be2f5c1928bda807301740208fb50aa601bc58b403780c214a453d8039006e00cc031847b07c2083a0dec201040632ca03ac87d121a012c46b4063807206f40a1806300ea28bc11d4223827e3ec45f8407594f600e401980370a4e0be403c8063044601ac030852908fe125412c84f509ee1a3403a8aff0b62353c0e48e58844701840008143006211f4884823b04b211443468fab08e208dc051406394f600e403c80370a4e00cc030852900c6155c23e820f84b213b427b8a2d0ccd018e53d803900f206f403185c481f32ef42df88de80c729ec01c806b0446149c030807915fe1a3412c847d0aba05cc23f803308f2142421285ed006e27fc5ce84630a760094076885f15e228b4435825b0b42018c47b887b11ea240c274869c80c7149c17c814300c603e46098c4b03b63162031c83710ba018c49d40f9953a03e437886f51f1e1b1c107888911c22564492804b09d2032c6ad420f85d2083a111c1970b4a01d603a8196843f22a40258872841f088c4a942059282164c49c403980c200e423d847f003907d62e2855683931ccc5cb40758a520b44781869b15fe16b201cc14303ea2bfc140803900ea3a5429481430b6216bc3f8828d02f905960c385e500aa2eda052c87911ce202447688db11ba238427586b308da0c6203ac06103ea2bfc293803900ea21dc0a182811486156a03ac0390a7607d41408aff01da050c02b81970aa601d46a78ba31786217c0be8fe105a606ec052820f17ce08044068d6b122d01d601c81f515fe018429384f702ca01d42ab416580c213dc12c8339007101d642f826a807307d414081431486217c0fa828114f603b403080010a52007c00d816500ea00e44d980dd211901d639e8ae503ea2bfc134868b14f60a04076801f003605946a7831300aa009403084350a4e14a401e835700ea096426b84ed0cce24ac06480fb1f86072469e844f064608f4216875b0bda087c34c84e6839308140e486d11f1e092c46f8887008a158a125c05502861a643b58a0917c1081602a8809040a20520e4c72907860f3c4af407594f600f457281f515fe0a0400f801b02ca01840a185130662072403a80971f86274c2ed817d0c1a0b4c3604205901a056c34c876a80eb007c19383bb0a520d5c01e8d4f0626006c0768055004a18fc84e825313c6072c0608257041a06743e0807502661acc10287290da21b2479a80ef123a24141228932840b202c5fb820517790726125801e82cb018400084f70caa059412c83d9007a04140e4809707f91a2e34580608e7b07d457f80ed00c214a442f857b05a216c4345c877003d15ee02b83ad1e1915b6077868b112a17d443e426983ea0a0457f8a7b004a050c4028e9511620f3c0d880ed10e618fc44e804500ca1b4479a8f8f04d2195c32a88a3115e137c068856284d342dc07788b683eb29ec0a1868d04b207d41ed8a15209d07d6346825901da0184294885f03ea18dc1e8805705a216c4134803104d621ac00f426982862efc00f81bb0e7e05d20faca7b0d1a217c12c83bb004a03b40308143007a09fc0be819d05a606ec0d9856d044e09ac55e81f4844f14a432f87410cc107d652c80550a4e41242f4874f0e7a089c0fa895311ea14fc3bd42279e0e224c4c2881d11fe261c0998297044e019413491ba83eb149c2f481f50ef614fc2bd898a8ef7050c5e08b9103b62f8a3a7c5270bd21a6410f85e50e7b2d9c473421fa092007c43b821e8adb050c53d868d007a09fc0be81b304b2018429485b10ada1cc61ca845e8c6f018423d86368dcf0f441db8697889a096234ac9bd06ed1a36030852909da275a31bc0610a520f644d989d704b118ce0a1823b003a0b2c37045c39816315c3888bfc8aa71a644438815008a237a273cbe51796457c5ed44b790fe203c02288d8896b179446f421f828623dc46586331b71072628c832708b1059607680010cae195407140ed80c2072488d80ed096e018427c816504b20f84186821f096a11620b2c4b7043e07240b2806108fa139c25a855281e71b9c3768f190faa03cc42a886d0446218a2a9c4f9068e141c30644e780c2072488d44b78392018488d806109f203b40e483d7057621dc2938e4d043e14a425b80d5076a36bc2e18bf50b5e2bfc4f943b9927625ac52b88f912da14f41dc42bb84b211fc15d421f8392141c10f42bb80fa07044db421f83920184294866709f2449a0e7c1ff17d623e40e389248393018410f847f08f64384030821f08f211f429382bb0bce13e427382af18a211ec28c89bd08fe00040a181c90596282c0f881cf0aa50726030821f08f211ec27c85270a3226f427382af18a211f415d85e7000211fc0e4809f0a12154e2a984250ba3050c60785d914fe23e20e4c1c9020d)))) (q (q (ReplayFast.packedGroup 6 0x18401c887709ea0f4412c824f0a4e39341be806109ea0f4412c847d10ee00dc01d826b058601ac03084f522721b9c1a786ab20b509ae0e08527028640bc0ba424f88fe26da01cc0ed0a5200e456981a785821a04781406394ca313201cc03701da050c02e8039019209ac03181a7117221e446f88d7101204cc14984e9078606a408e87011f1e1b24032802710a60c940c588d504ca085c39c8aa91546076c54d41a784d600e442d80ed006e18fc0d3824100ba11c41ae41a780ba16fc06482bf034d062e13d86ce80c709ac01c885b019203b402e803700c2000431f818b01c6036c146848f06320c3407c824f00c60d72127c14311ae23640e388d503e209ec0f78233012a26da031c319061a277c13681a700c61dac76c8b9e80c7277c03141a790fa22f4486890709d2097c39a418b81da017401c885b04d60324120824f05de085401881a703161b3c1ae843308e32edc02e85bf13be3baa219c0ed00ba0c9643c88d7105a02a45b541a781da0174135814317120bbc018826b007203b402e803704da22e443c88df11ae069c47487bd04ca13a435882390dd620b2136c7770b7d062e076803711aa23dc43d88ef11762404099829309d2067c35885630e023e3c38d873904da240c0c586570b2a2412177c26b00720324076805d006e1fcc12881c1038a0bbc1928bb706ba076c47f88f711de3bdc44f435d82862e22192c8b910f2237c46b88d5113a239c099829309d2085c1328cf71f1e0472177c143171616fc3de88d484d700e442d80ed00ba01842a9826b01f20c3418c82918d1a415c146426b81da01d401c805d0002050c1358241038e036c12581f11c2e09ec36781ef01f608cc542426b81da01d42a98039006e09ac43c88df11b20a4c1ae81a7064a0a4410a82170fe6092a0d3c037117206740d381ab04a22274473817305dd0d7607688df11b2154c42d806107120e1c1ae868d06320c3471d435d81da154c02e81430cb6195c6a781c502b20bbc0a4901b03e227dc1254325917209b413288eb20aa092a148c0ed10f213a409980610c7e28e447684f71c82195c32e8603063223ac47288e911b61abc26383bf08e61d0a135c0ed00ea00e401b85e5052209ac1928875033e0d74257887286bb00dc07688750aa6018431f81c104a20854018823904662254413824b0d6204dc23b82650e723e9479a86c70ada226472086570be2440c44b43258bca03b403a8553007200dc02588c5064a257c1ae8251006210cc0188961002e004c0b98939107614f40548d0e8867149c454855902b6232c707435d8bca154c0a181c11c2e22a4125815b028e35e2192c52707c607142e38251006205cc2ae88a9002a056c41d80a9196509ae192887e807303b401c826b0aa60f8c13c43258096248a135c0ed00ba2ea4076805d176a09ac46b82bf805e07fc5b541cb84f6072a135c143176e2e240ed8561005e050c5c48ee900c71e4c0ad90da807300e4076805d006e018c135843306ba2ed419282bf11be24340e3802f11ee056c11988a8886703b402e8ba886bb00e4031826b01da017401b8143176a0c9415f8887121a071c5c188f7019607bc13d8860857f3c1c1ae8893130a233448b88e7026613a4149821d04be067c15f802f0e0607fc08f435d8286164c45c887911d2235c12f81ab026613a4149821d038e0afc37588d50e0620b40f8811d012a032c4294325925a23642c9892284d703b402e806100622d0c0f0cd4f1769018e01c828d01da01842938553063209ac031803108fa2d0c31e82b10ab6070412b406384d61a040768061006e00e41468553063209ac03181c10a4e155c0a181750466092c000801305860c3403a805d0a5218fc33286610d6a07841ee807906ae12b407c800b13ed0786000852704b226f405a846308960284082802f077207840e78c1880c7149c2ab80750392018c12586cf004109ae0308039051a03b42a98319061a00dc293852902860b0416682cb064a09f413d86650cc209ac2ab817503920d741ee8e53079f11fc010435d8286010472c85e51172237c1c48ab2864b0b2c0308039051a03b42a9831900ea00dc293852904960c9423e8b4304b219846a7866706da0a0c074432585960b3429381430aae05d40e48062863311ec1f08258851b018429484ed1369018e03182698bca3962031c14311b21ef40e38d94807303b402e803700c2149c0a1803900c609a41468d4f0546195c1358253059a0b2c13a804106323ed42ab817503922ecc2f28a3c8633010402e8318851b0174146804102b20c662a9806f16290a36000827513ca094c08382c3007e1fcc1f1899304b1018e0318269a0ae1a32031c03900c60184293826904b211e423d828185f60dd2134c14307ba0f641ed8d4f054609ac1298bbf003e0b34165817480c70184000852909620d5c1ad84ab0cba083c6a783db1ca500e6076805d00c200042948063007212c41ad84ab0cba083c72983dd0aa62ed2107c47d0c1a0d1a01cc063007203b402e80610002149c5da855307ba09a434682590d2a11e423f803508fa142404e820e84d3017418680f9176a050c140827704a60b0c3f9826904950a060058da284d3076c0058ea88497235447b804b10f5018e01c80ed00ba14a41ab80630d0203b402e80390a520d5c031825305861fcc151803700c2) (ReplayFast.packedGroup 6 0x18429484f50d321ad4109409d8522079479480610002088c04e826707730a4401c836d81da018427b869b0d261cc412c4267806e0a44009803b00720004030822306da149c1dc84bb09da0fcc05a8cfb085624d413385a8897714a482c43b980c20db4294857320b10db6000809f014608d43f9422388f2380a0f2c0610002088c32a847f03ca11e404f41e580c2088c32a847d0a52199c330800101da036c1468291006e149c1b686eb0e9e07943a883b909751d46030800109620d3c107474f8cb20b0434046eb80c211ec23f847d0a320a4401c80370a52112c4dd851b097616cc1d2834f00821a2e15d801c8cab14a4333828d052200e407680610286096437582c1059a0b2c39e8f0f02e90ee600085270276146423e844b06ea0796108814303e200b41dc8924805b0104108814303e21a2c01688bd119e079445d402d8422050c0f88c39027e23bc42b802d16390ee647c8911038e30e2142c041118e218c4a5802d1641088e00080ed051a0a4401c803700c2050c31f869b0d261964398825908c611e423e847f08f6027c0f88741050a088c00e86550b560ee463a874e8ba3050c0f885d118710ee6165814303e2149c17d800101b6338c1d286f70d021d441dc46558522050c030828d01da00dc01c869b0d261cc412c847d0a4e11ec111847f000211e404f874103e2196400e828505f6118c294863f068e16c425883fd0326195487083b90dee1d462f1868a8447018414680ed00720a4434d86930e62096423c80010cb211fc04f85a10b4601743a7822300e91d3e4d28b5c850b00e4349869b051a0a4401b80610002149c0a1825702ea0a142ab86550b421d0e1fe83468e83070400e47318a52146439e85bd8b7a06d439885b08e7b1464251c529077a30bc22f41e9828607a40ba446f8d5e1ac44c543bd90ee11ec18c825900ae0f7c7b142b9857222144ab8d3501dd0a46148846e85730ef415c811d0e021c0c3b487fb0d1e25945738982877b221c44784c515ce0d042518764857304cc15c829b052625944c68983123a0ef4401822f08ee2122237c06108de11ec43b8039006e03b4294825907b23ae41ef85b11c961a042f188c315762542360c5d317d111be3608abf08de00e403085290e6a0f3e1e782588e6b13d427b85ac849f144412746aba13a0412132c8b904ca2352237c6c105a611bc28985190d551b062378061004211fc36082cb0d321aaa399c8bd028e23ba394c01f036e07f603981fc8df316bc1ea85b28d8311bc36080208dd714a457746c18072018423f8c2f0a4e1b0416180311376117c22e868d0426306c8d8809719322752109c0ed00c2000427682128d8300e403085290d56095c27a84f7051a1ad614f85b28d5700e40308c2f04b2117c3a88693226d1a6634682770519089e14182268ccb1a04346446f80720184000852902861994161869b054a0a742d785b3051a0f542378fc30041199689f80208b8730cc0088c60814b30bc22682108073018401c80a5045a08bc2e1868d136d170e68c80a48b2b23dc2ca88d48427084c14640a580c200e48ad8351007214a40528257053a2bba237c25913e211fc505436d88de0db405a42b58b86319a135c4eb023d029615a8039806e01840008529028600e443b84f504d6029401f804107ae096423c847f0cca0ed444883590d320284505869d8466008234cc06109ea041451182c113b6089a332c061007213d401b826b014a00fc1eb825908fe21dc870465b83be39b231bc8c711c22224488883d12da25c4132819f052617d4358805a895b21ec47788f9105e02a45f5443380a2065a052c143095a029470b8432814b018401b803904d60294256863710ee149c17c80ed000214a404e80a308fe10ac1f98a190cb619943338681055a1dca32dc29f0ee6094a31bd14d00de21dc29382f909ea050c0f88637140e109423f82590cb60bc455c88f48cb7050c58e8a8303be2cc231bc06f164112b60528061007221dc13584f5006e03b40a184ad04b211e423e847f173a00740f882bb084a18dc29382f91876196c549868b05d200b4460468b828607c447a890b03ca254a32dca9d10b918de58f800d163512b61eb83d50e5a01bc5a3816503eb22e40d3c8e7031715fc46e41658bca2c52083c681044d02962568529020e05c40d38061095a00e443b81430a4e000401b826b03ea0f5c00e823907aa041c2ab8b430a32062c17c80ed00aa1c8c31b82ff02ca029231bc06109ea00040cd84b108b105961eb8055028605945a38bb5095e17fe0bc8d88895f21d4022880682cb0f5c02a85bf07aa212c2f28165175a0d741c781db1016092447a4107895a018401c88770286149c000826b03ea0f5c00e823903160f5428c83bb09ea03b431e8175058a0b340da810702121a042ff8891012e089c0cd86ab05fe17c425786370cb616fc2f2816506ba2dac0ed887b016223ba32dc8db11d214f447346579172202401588dc8c6f00bc2b1c00d198d12be5d9826911ae236c47088e908da08743aa41f589ea21dc12c847908fa11fc00e81c103ea05d416582331f9e0422256c061007213d443b8471803e26dc1eb86f8886714a40d3c1a703290c9627a8259089a0eba135c061007221dc29383d11c9a0df41358061007213d41e8825908fe21dc177c03500390afe1a7837484d7)) (q (ReplayFast.packedGroup 6 0xdc04e8061086a0c34083806d0afe07940c3855300960f74442406d80c210d40768037005a027403482590172041c0c3806d0316154a036c061086a03b401b802d013a01a412c80b9020e01b40c5c3dd12a901b604e80ed00d2061c12c872d061a01840168037017210d40c581a50b6a16fc1dd814307ca2054036837b004a019436c87b908b206ac39f81a7003a05d470a809502020b14129835115bd06ae0d285b5030e149c29d8557014e16e430985910bf62ee20d3c7cd0039062e186898108b1041e1868af5030e1cb4293887511822314025859317ae2f4408383dd100e062c5e582fb130210047ad8bda83170c546b541078a4e0be44618363179502e60768069030e09643968037013a018429380b9020e062c6b283d507c60be41868553007e0d740d388c31e26059430b8bae834f07944a482491029062e0c3872d0a4e224c4668951031621dc1eb82f9007e092440e418b92be012c4d181e4820f061c396913907b60f641ee822712bd02e601b825900d202740768061000214a425889d90172397408340b9830e1cb4293852906ae21dc1eb83d505f200fc44988cd103a2544022802b02ca3c4a034c03700c2000429480b900d212c44ec84ab04b2062c26c88e6831714a44ec88b9034e237c72e818a834f0964294837f06ae041e1ec854a80d303b405c8879006e22e404e80610c7e041c28984d709ea13dc46f88ed05361c3c4738d4f03560f0434787f90d921ed42dc853b0316050c34c851306f200940348809038200d40ba82c30425041e01b80b9117202740768259020e0f741f181a6820f1cb4083913907b2237c113c553061a07965d68bb507062eba083c8091172149c01f88dd0492040e19882f88173027401680ed00c2149c0a18197036a0654161829f02ea0a3412c8eb900ce01cc02b854908bd027607680610a52050c1b6809d09ea096435a83d50b5e06d47a8817510ee00b40308c2f014e117a04ec36d01da14a42d981b5013a09641468699053e095c0b99146813b14a42d685b302861ad41b38f510da900e6033845e805b018401c8291013a00b427b869301720b4c0f2402d805a0274148803901da018429486550b6613d4375402d813a0a4401c80ed036a00b405c865504ce1baa05cc09d007203b403084f70d361a4c251402d852206d404e802d010e00e4076806101720414081810709ee1a6c2514107852202e404e803901da0a12081c09d052200e4349865504a200c411689ba81730274148803900c20b2c34c82270d26079204ec143005a021c0f8829100720184288847908fe11ec212809d0d361a4c00e81c10172429c0c9834700d6427408140b9806e00b40a1808703e2018423c847f057e03b408a8039013a1a4c148869b0cb21094293847b05f602e408384ad04b61aaa15fc8bb105602344634115826604dc41341078072027434982910d361964030847f08fa050c016808703e203b405c887b11de240441788d5052602a4358819f022902e600080ed00c211fc01c809d0d260a4434d8659028600b404381f108f2109423d847d08c6144428c8037003a02e42588449213a040c5118ce3006a11bc74b8107108e160441c4107811a2224488893b12b223844b7829301520efc02584430dad02e60e08143010e07c42128527068e11742d083ab0aae01f40ba803505961a042be85e3011a252a04ec143005a021c0f8806108f211fc2128227013a0b0c083409d80c203b423c8143005a021c0f8847f084a089c082909d0a220274107810908f611f401c85270476007403b855704ae09442d282b0813b02741488529045a3bc43a78660813b050c016808703e2018423c847f084a089c23e8291007214a44dd8351045a0b74577402d805a02741138291007203b405c82858caa199437542278582089a05cc68100c211fc23c809d005a0a4400085290cbe19844fe8f29014102760168291007203b403080010a4e14a427b869b0d26027416982cb047208cc39e8259077a11e44de80a1020a42742e8409d80c200e4349809d052231b434d84f7005a00dc07680010a4e050c0f2847908fe11ec50581f10e8208ec12b855704b60a0c2d1846f017231140f4c6c117d2173448040b9918e2224488883d11c20a4c0cf80b883cb14a412c85bd03d102760189010805b0a4401c80ed00c20004293814303ca15cc01684f70d361a4c32e83b901ba11e423e847b04a60ff43a082cb068e05d42d08556805b079414882bf053e1cdc15f806101da00dc01c829103ca02742b982670dd611ec2938519137a1be414f813100a211f423c8001041e12c487086f7005a0a1215fc06101da00e414881e504ce1bac23e85290b660afc1d5873105860b2c11682530c1a286422e4731807214a42d982bf074a018407680370522079404e857304ce1bac23d85270a3226f437c847d08f2438437b82851e1600b6306802c857f14a401c85b300c203b401b829103ca15cc13386eb08f6149c28c89bd0df21d0403e80410e620b0434082be8e6300dc148806101da00e40f282670dd611ec2b987410a32149c4de86f900fa010429485af0b661cc412b8277057f0afc32f473182e63d2a37cc47b00391bae29482590d6a12ec37c46b587323c942bd457383ca0a4401c80ed00c214a423f83b9002615ec1338cfb0b5e12ee14f8c4084cf) (q (ReplayFast.packedGroup 6 0xde653e820319490db61b6837382a614d46e8436d86ce15941b5c409016f1e74048c1d902a61b8c361809114b602dc0af89fa86cf0fd46e4415386ce054c6e24369801a32f21b3c00d02a632f21b1c00d19c10bae2b2834c85730c342918f5f06b626cc1ab42b38f36155a148ca451755061631082db0c1e0aa40c2428d8902116a142cb2f167e091c5a44281a0120c8c20a8e4d061909e60998dda84c7098c580426f84c61d12136c4310ba1066e136835c81f3066c07c426b8b0e1c92133c4e30d21094e1908e4684a30f6c69441e9880207a20b5c26f02d5093e1918e368493132473f4227804a185a10fc29b04d5086e2008464842701fc763420f951a39720fbc4831a7107d62418d5e83570a54601413d89de0dca08ac52f0e29040e240888081df0acc37e40ed8c1e13dc306409d82fe06ec82740618c2218343e184f9007311f412c403783b22e4a016c3dd0501005e2938061005a005c288847908fa11fc2f680ef006e00e40168061002e11f4293847b08fe18c4036c527003a08ec21985a50aad00de01c802d00c2005c23e852708f2179c33b85ed006e144423d8519137a11fc23180010a52050c03688b911d220b446d8229013a23741ba837d069e009407681ed010e24dc40483cd03523e8204ec061002e11fc23c847d0a4e00b42f68511013a03be0fb80ed846626da04ec061002e11e403688e1099611ec46d82e908fe20b423e88e9045200b42e58087027901b601c802d00c2005c23e852708f2179c33b80ed08fe04542f680370a2211ec28c89bd08c6172c00081430c7e01b411981ed010e088c00e823b038214ec2ab902d04ae162c2d082870baa03a404e829d0206230c442895312ae24840cf80ef0d6207d2081c103128e26340d5897082071ab408188831182250c48f80ef033e07d6114825f1e6d040e0818895111206ae1148c4e82071ab427580ef0f1a1fdc4b686c70452187a074c115104e20dc41e89b110923b7c41c409d80ee02fc37286ed1e6a1f542b6861f131901de10d8229123101b6030824f002d01a628889b6807331d40308017005a144423e852708f217b42f3867708f614644de847f000214a401c85570aba2b540e1870f04ae1a6c2d9814d0222064410786670962123c4fc8bab1da62eba01cc9b7046608ea00bc03701da00e404e8069002e01b41f183df007e0c340818875118a011c403406d80d2027401c804301da01842948259051a079403682790aa5005e034809d002e00b403085270a520f6c729825913b213dc34683750f76417c19b85db0ab901a604e8039008601a400b803701da018429481430c7e01dc12c84ed09ee1a3439a89d9032e227445c887911be239c2a98d4f11da1c5c1e080ef0ff21ed42dc857f0a7614fc46e88e90c9600c46af823701d101de04e80610a2601dc2d482eb013a144c03b85a900c20c3422f41038286002c5594039802e018401c887709ea019678d8258807303b4030803900ca01dc27b828d0206017414f8ad28207065c0f0407780d2005c01b80ed04b21ec46fe819703e9019601c8069006e03b4293852900ca09641f183df07b6015c17c8357032e040a032c03900d203b403085290a26135c27684f7051a1a644ec90a10b8a21e402e88df11da0b140ce81c50536094c40480c90786047438086c900ca00941bc8076807303b40308529007206ac1ed82591ca613dc146826700da276414f864b037215ec0c941ab8072005c03085290e6a16b412c869b07b21ca201cc0ed00c214a40d5857b04261cd42d48259063200e2109c0ed035601740c8857b031e162c030863f07c6168c12c84d709da0a3434c825304ae032401882b88357005c030852903560964146873500da079614f8712835700dc2948357036e16b42d8869b026200fc03b4103807e22e446e8249101101a600b80610a52061c04e806900da16c40db825880d303b40c3809d00ba01a400b80610a52040c12c84ed09ee1a34146869913b206ac0f0802d0d3200dc29385c5058a285410981070a3a04220d5c02d01da061c02e80370a4e050c1bc837503560bcc5da8d4f2062170416282d3038a153c1298db70bd906ae29382fb0bb615743dd81c91765040e0768187013a01740348017006e1ec42948357140a149c0818106813b005c03084f504b20274030407782862e245d78617162901a60c3801701da0184294806900da096403b809d90ee3c6a03bc5290b620f8c2a9406d89ea13dc2d94069834e179400b803701da01a412c806d07ae0f4401f84af02f22d1a036c02f034e17940c385270aa6087c1f083e302c6156c72c4069805e069c2f28187006e03b403084f5051a087c0ad807500d221d402588c480d3154c0bc8b47028e092c03b850c802f03b4030809d00d2061c036851309ea13dc02e870f1a9e2ed42a98017061a02e60058e3e80db01a40c3809d01da018421a80010a52096439680b900da12c44ec848f18ea2ed42c687991761069e2f2818b82863622036c0ed00d2061c12c872d006e02740308527028601b443b83d707a200fc17c8107095e17942ff8b46820f0d74083816502f2230c1b4836b179101b605c80ed00d2061c12c872d006e0274030806d06260c641ec8553007e0d7408381650b2623145fb802b1291041e5eb8617168d01b605c80ed00d2061c12c872d005a) (ReplayFast.packedGroup 6 0x1596103801703e602b41b0892908b60e9c8d1830f065609621d3c0ad06c23894103836b002e07cc00084f507fe152c494845b07520e9c220c5bf032e23921b0c0171449081e008802e815b0dac1188017015a1304712802f00220dac00b81f3005e152c494845b061a3d7c21a832708a630841088ef3122a1dc410390ad19a502b62b2836b0462005c0f98001015a0ff45278e2506c2248c49484a10682354c4908c1102060c321b0c00107fa100400b845b13220c32118c56b1c4902b61f38017091e12fc27884f309da304460d8e25080215941b5801703e615ac056897b124e116c32187c712f238a414082db0bb607d63ab82110f5d02b61b5856b0802135c2898565015a005c0f98001046217c4305803106c207d471c835f0ada1abc2b786bb123e04cc180846708821df48b38eca8adb005c0f98931128a0c0422d436186d615ac2b2801703e60b6c140835f0ada0d84498456d802e07cc1b5835f0aca15ac2b6866b1cf115be00b83618ada116a1afc92312ca190c4b14281802e19e2118c40106d6005c0f987570502248c4b286430bf217cc4b1890d12c208c40fb428186d615ac2b2856d15f2376457d8ed1215e00341af8361050115b618090ae8acb02b471045618226084461083291229152629382fb05fa11ec44045378a6e14ba299c14303e2000447886bb124e1c340558bf113363252056c36b002e07cc29780ad1c4a14cc2a585491251152e24d84a11aa9152600b8dc30022400c22d453f8022116a299c36b002e0004293814314763b5c61c81f10a6614dc47e86470cf2240a29bcb13187114ce1b5801703e624a447884a103be355a056c0170002149c26084bf09da28ec60880ad149e14c60a181f1002e07cc22d816111e114be0a18d808a4b050c00e801b066e05d2291c5290b6603e228ec5270a5229341b890cb06b220d419a80b686d7005c1b58de4810b0ff404283fe8a1b0c9c12c44d98c162d6430841b383660654160817c8993392425283fc87270a8c35440b7872602da258cbaf03123722257cdcb03122ec2255c3e300b110562b7835706b20e4420a44a3802e3a6a209c41302f911de026909e88cb1d4c3b34417882e105222dce231d82350a1fcc41d07f1115622a8449071e3b0a22ad01f08923b0a18fca3306320c3217ac31f08aa0bd217bc31f05ee11561e8901e88a7115434b444385fa26cc17d40618a0e018220ac4a504b10fbe7988d40877f077c5f943bd962a05e45c443b999721efc65643a388ee21a21c1c48104b10dee048852486f302443f743738122149c171436d802e3c7a1b3c47f1ca50d3623e832187ba394a16bc4670bb90ae6009882f00090a06270830108ce39da127c24f0501054e2858d7101c502de1d18258812302dc0488a8f02a502de05b809102a614e46c041458642267a05bc09102a614e45368d8302a602dc0a283231fc5051604881530a7215e205bc1530a6202dc04885350a72051415c8d790a6636f469381ff010636c48058efa8573054c2b0836705ae3f5c76682b907360d344f680090122054c29a85310a7235ec68f8d7700fe020c2db81f1181a35d40ee840914e10d9e2b0809102a614d429c800d1af6347c03f80831daa30346ba87710f4207747708409227a09041b38d7e869b02440a985350a722e545bf8b8700fe07fc53e8b5a85af02440a985350a7235cc6d68d2303fe01fc53e8c16828b054c29880910a7214d4003800d1af635e46bb8b870ac23f5c8048d73086a05144dc84531af9051604881530a720bac764405f80be0c1a048c14501223ea20a2c1450122054c29a8e2d206634fc04190091c4e10d41a64145828a02440a985350a6214e47148e2d17523f5c712832320123f8c05b8e2b1eea16dc71380810fce114c2248c391c5e18d40ef82d6828b02440a2436b801a33721a6c40903be40a41a6876d02be1b7452389fa869b42fc7f39028862f003466c42d78c2a29d20a0d11b025213f47af4091828202440a5c00d14cd0506048814105ae076c0b1800d0012052c776918d0f26159466083f51fae2dda048c31720ea024403f8087160e411c1a64317862e41d40488081194a372c6e780071eea2f3a18bd075012202040a983f5069a372c18b8dc8869b054c048807f010e2bdc191830d06fe34c480484350aca054c7ad8fd1218d0b5e0a985311b9a00340a98531198905060a985350a620504708800d1a2105060a9853514da05040488df5010e02048338e0905ae380418bc56506463fa216bc1530a6a050465a8a6d1bea3f5c5d2414182a614d4536816302820b5c0068a6306d633ca16bc1530a6a003418b414182c6054c16b800d069a0c8c0a0434d82a614d45368cf28283054c29a830f069a346c100814115550d362298d0885af00340a9853514da33cc1b5834d19fe0fd47eb82b91a2a2de41bf82d686d715842b28d1507ea33fa1b3c5230f9e0fba05bd11d1ce20c32048cc2302a614e429a81f106ce0dcc04881530a623732048d075016e3d7c15c843506f640a420480910ee902de0ec907502a614c473880b706d63b341cd89ed06da29c42b0840906f10dae83a8af306d60dee579815306f30de46e987e91b9502de0a985b706da37fc57980b70812381c3f4837a86db3f5c29b4367a0ea054c1b3836d0706414c556900887070dcc1bdc5651ba6))))) (q (q (q (ReplayFast.packedGroup 6 0x5c0008527015a10641fd847d0b3a17b2056cc37061a005c033845b00c600040a181f1015a0fec56b8483038e040c108860b05520834082c22d0041040e623890c815b050c0f8852906b612940948c3706ae00041f9844b015a109417790a2815b08440a181f100c604fc43e88ef14fe060a033cc37061a14a41ad8063002e07cc0008143123e1c34491806703e214c44788301124e0fcc22589250422023409f890680cf1464031801703e60004293841907f61324492847d0422179c4838a23027e022c42c4063802e07cc000852900ce02b409d818700c6040c2df810506ae16c42d983db09e2454412c84bd06fe1e0464383fb083214ca082c13b020616fc03180ad00ce005c000814309de04f425e841507f61e046438419025207c429b88fb105e21ec0558cba820704ec0c380ad00ce005c0008edd097a040c05b878100c602b400b813b030e3b7425e810300020fec1c181810286018c05680170276061c76e84bd00ce040c05b8c8700020fec20c81f109060e942a686a504221ebc29b84a719b5040e0318001015a005c09d81871dba12f41fd80670a523ce40f9835700b20dfc08183dd123e248c49382590602321c20c853080c704ec0c380ad00ce005c000814309da12f41f98063069e041402e805907ba0c841b3812b05820b0c326822303da1452082c067015a018c1a7813b002e13b425e81f507e6061c00085270a52050c2df85b10b660f6c1b38e5309921a9c16082c3020a07bc0f685e71f9a088a082c0010142041428a406380ce018c8a981ea838b249404688f080c7019c056801709da12f409d823104b211242948357030e3c1403185c5058a0714183406380ce02b400b84ed097a0fcc000813b04621324362852906ae09642248f0504221e0443b81f5030e07cc2938557003a013c1588e290392338c11d8e05214608cc2128062846314a41ab8eb5072216fa0fac4ed0a5211f412c81f5082a3ad42df41f589da11f412c81870a520d3c1a683db00b216c42df413b815a019c00b81f30a52050c0fa823109da04ec1ab836b08fa27241ca436b83ea005c0f980ad0462019c294813b06ae26cc48f84ed028624bc1f78e5313920f6c5df817f125a22fc29e836b1b290fbe09d80ad0462019c294835713660c3400b84ed097a07cc0fa88d9089636941088933120e17d4182cc891bc504ee00b81f303ea02b411884ed097a0fcc49280010a4e04ec46c8067027a21dc1788921123e096417484491cd6375a118c01703e607d446c80ad00ce0004118830509de0bc425e835f8f220962182c01703e607d44938923060a0d7a1cac17f117e36041b5c179167d0d7e05682311452388a16fc17f117d08c600b81f303ea249c46c80ad00ce00042938529125e08c42788a311386168c25e83571ebe248c49683fb0206247c2ab83010a7a39d2118c01703e607d449388d9015a019c000860b1eaa08c427782f1097a09641fd8417186e1e048b08e6f123e10cc4e28e7a8463249c7af8923060a39ea0fac231072a0fbc29782df0c1607d216fc0670a520d5c1bf851306d6005c2b281b90ada0d7c16f86791f9a18842a5435f9ebe005c0f9856b06bd15b62a785c88ad7005c22d856b0c8615b44bc456b92f60c044a34565815a019c294835706fe13cc2528f5f06d6050c2d6819715a6015c16082a50c9a3a54308854b0aca190c52889888acb25e448d886f112e044c19480cb1ab1152e0188001028608dc0fb80a309321452297c017072a0fbc7af845b11be0c1447143ef872a08c4056836b002e000427784bd07f60fbc476864311d614bc2ed86788a5f0e5447182310c163d8471743ef86d6005c056813d0a4e019c2778001097a0fec1c182f907de3a0422d814305e209643c08c870906106421981f10a6e38a418a88f2872b08c4056806706d6005c000852709da12f41f9813b07de0e5409e887708820bc412c84c90f02112423e845b042210cc7148315128e24244a180110bea378a219c5270aae16941d3c43300390e560568067002e14a41ab89b3061a0e52118c52f015a019c1b580170002149c29484f1097a0e9c1f9813b07de152c1ab89b3061a116c2b28da50992112c3018231177e0c54714456580ce14a405683a706d6005c27884bd0002149c1f9813b07de152c1ab8deb00ba21e469f8ba90196154c42983dd006a0aea2a5c01709e212f41f9813d146221dc220c8dd11c20ba446d438387a60e0a1d3c017015a13c425e800107f63a041caca4f08b50dfe00b80ad097a00041fd8e8108b614bc0338143069e040c1bf89c904620a140bf81790c490dfe00b80ad00020fec740845b0286321c20c81f10a6e2b5a118c01702862724142817f159502b6033836b002e07cc118837f149e02b21bfc52906b6005c79c899707360c3c2df819705ce239446c854d0c921a94476423180ce14a48cf836b002e07cc52780ad1e720fd42298230815b019c042836b002e07cc6a9845b1ce6127c4944085800214a4042406786d6005c0f98001015a081c1b08067141e388c00083fd08f2005c08789ef185a08c636285bf032e23b4472864911b1019e05683611c4a081c1b5801703e6152c494845b0aca21dc1188067072a1102118c36b1c4a152c05683610aca21dc49f801703e624a41d3837f0462149c4de825907de11e44b482e91d9d) (ReplayFast.packedGroup 6 0x12fc093895d008e018c00083fd07fe354400b80010c92191c4b2896321fe19f448781c711ed049e4ae8049008e03440e482b5110d0126023809300c6005c294814306ae0d6c024812702820dbc0bf8285118a05e463d8a98824f0124294835b008e018c00b84a509e213b47af845b024e05342d988df069a17941a78bba809314a41ad80470126005c024836702823d7c25284f108b6049c0a685b3069a353c294814d0b660d5c1a89030824f018c308813b0f1610e421f8e54815b000446488bd01661af2024c52906b60d5c023801706de0f6c1ec830d08b601240cb8e870b5a0ab41638728809301240a1817f008e14a42d888b9069a0e241de4049828605fc0238529030e16c41a683890b260ef446640478126005c0f985290286248c093835706b6011c46c8131015a05041b7804905bd02b600b81f31246049c294835b008e236400084f109e616cc5af80ad0d75050600b8001097a1e0412c404982ee3d7c294835702860dbc1ee83d90092090a098c14306ce0dbc1ee817f101e22fc024c0490779011e294812706b60d5c00b81f31246024c0a181971c963a5445f80470b5a05041ed8366808f000400b81f31d0e1aec0a184f1055a12f40988781101e272402383bc8283005c0f98927000214a4093835b1d0e1aec031814d120e184405987ec824f005c0f989230126000409386bb028212fc0c48c0509e2249c49981eb029a241c30880b30bf22cca0f5c141002e12fc27880930312301400081f3024e1aec491852911b216cc5af804b13390506000801703e6049c35d89230126050c49482ef08fe07ac27b82590282236402582490d4a1aa430182c3058a0d4c1a08921177e0f741ec8175003d0d4e2588bd6849311fc12c85290b6233ec0db414189ee000435d8923002e065c2d18da5055a162c496860302620b1c4978141101d07ae04982ef08fe005c0f989291246000409386bb09d224cc0f5829b032e392c7a8814d0b16241c0fb87f51e32043406383fd010e3edc04c80970cf623c442c8d37049107de00b81f31252018c000868f1e3a19042f882010bea24c41a9892f03ee0ff2177c001024e0ffc086414198b6228a093c01703e6248c03182b5005e050488d8127124e0a9c483806103fe0ca45994267802e13cc25f414d8a52065c7258f51029a16b20f5c01703e6248c29488d90b662d7c056c04b1769024e056801703e600040f583e7056a024c38689230d760bbc49484bf031213c44938933015611ac13388d900962daa133c197060e162c133890686d72dac65f838519810bbe000801703e60ad435d892305de23640258bbb170612845d742ef8002005c0f982b50d760c1c48380a9021f005c6608c7f09423332049c1eb056a02b403180170002024c247813b05de0c1c01781ff121a21f40688d45170635441c2864908b62474608810f1b490bbe09d8001091e0ffc15a8063002e14a401781ff05de091c3248b8300ea43fc2d988ed0bca352a177c13b00c600bc0ff848f056a005c0008e4f1776354403a80d10422221c087838508b504ee031801718fe091c666409383d60ad4056809316d604ec0c4895d111e011c40d82ef00962392177c529032e0bbc821813085df3d447258063002e07cc0a181b9029a064c56087611f6e07ba0c4c0171d3d04ee5b581eb07ce02b400b80010a520ffc7af84bf08b613c409d81971c963d442c585ad029a062400487a6831300044ad890f12ca20ec2358266827714a42d98cc7071212d2049c1eb056a02b403180170a520bbc25f851309e213b4049813b06a23d5c2d98321069a046c0c4834f848e2e0a1a6c063002e352c1238e62864328d4471430786a23d5a177c1eb056a005c000852907fe2574420888f015224541a890ff1eae260c2d98f3f11c90ad600089ab22360ffa0f5c0ad002e1304017810d0282446c8a88127054e0aac0e48841122a25cc05781ea83070724494410d805e005c26081f30002060c49486bb056a0434250849f18790436177849d17be043468642ef97b2043468142b5802e07cc2608929005e213415a800d19090ad624d800d1905072600b818515b235420c2ce99002e1de20c1c0170982018c0c182471c9e395c6668bbb093a04344474183805e005c26080631a8e354463f8d451706126c0ff895d111e2454025835115b902b601781850306005c29480ad14220d6c25e84f300c604ec15a41858306005c29480ad142200041ad84bd09e63d7c27885110a260d5c0a1821106a2182c7ab80310ada16cc1068d4f05822ed42a9864d00fa0dc471c818503910ad600b852914223d7c1ad84bd09e207ac0cb8e4b1ea216b40dc814d0ada18440fac7af199507ae00b81f30a5216cc6638a1b11be236422d838916d5060e00b8529015a28441ad84bd09e613c4289835700c6008400e81c100fa0dc401a81830b5a065c6a78bb5005e07ac30880750276080468b41eb8002005c25e851102860844116823b041a061416081c9885607bc05084250569060e2948357003a0d6c00b80ad097a144c01081c100fa0dc450884f31ebe13c43dd85510c1608443d781831bda382c65b87111a75060e10880630eb204ee2eb81ff021626b2080c999170102b6294835b06ae1294056825911020f7400e40ad8a520d5c0008c37015a321c111841b1c0a0404326801c815b)) (q (ReplayFast.packedGroup 6 0x172033c01703e6018c01781ff120e003c2948067011e0d6c25e84f31dba024e1528ad2811f005c0f98063005e07fc4838211008e003c05b854d0062122c10682a70235019e00b81f300c600bc0ff89070422011c007800107f6019c05b84830a99019e00083ff094a003c294835714660f7412c8141190e019a023c01703e6023c27b893309f213d402388d915a60b1428989230126163c2e2892c8127005c0f9804711b2023c27a84f915a60a9448382c309ee24cc00086bb053613b449485110a52276426b800f0086018c0fb839d0ff607fc381821e811f003c047825900e6024c519800e8127023c12c83bb002e07cc02388d9138624cc356800f0086000405b887707ae0f541e8888b097e247c407892d12421aec49481390362131414d84eb012620cc04c8f931f2a11cc368892f1f1e00c408e80cf10b211b43918924813324840a1802b036622fa049c13908ea143c7bf8a40811f005c0f9804711b211fc23d83a7002e07cc000847f008e23644e1808f08fa183423c800f0a5228cc1a3847707fa2b4c25f82c100ce0d5c3268222811f005c0f9804711b20a9428b808f15a5011e0238211008e003c0c3851700ba021404782c30582005c0f9800108fe1c3423e892f045211e449286bb026613d487f893305321ab402a872d0a52050c2258325097a0d64494864d1dea130c04f8859117e07b4066808b14aa1d22047c47f09ea023c106408580ba1cb427a8258808f005c0f9890702ba00ba007c01703e60004049800f223604c438686bb01a2241c0548047032e0262023c093002e07cc098800f008e21dc27a80a50722096423e808511b23d440364085802e07cc098800f008e13d4052839104b211e4492847d0a4e21dc72683f501260004386911b0d76034448380a9123e018c080845d19960214100813d19520ba44904101925e162c2f8860d0b4224b40d2817681a3024c00b81f3000204c43868047001e21dc48f847522361aec27a80a521fe0c1c1088607126623642f8892f053213ac11480d10b160e4478e82590fee11e436389250c36327c2e58a9f05aa23c2068c131002e07cc18388d90422011c0078877123e13d405285270a521b9c1ac82f9124212f41f9829105d22492007c0a5008e003c27e83a1020204340688b828203011c052800f0742065c27e8093002e07cc08d809991b22dac2f28cc6801f024c023801703e600040948101001e0fec1c18099124e046c48f8303150104c609d80cb801a00ba04cc0170202032a007c101012604a400b81f30132046c007845a823700040b2870c8133011c04981290202029404c82590236049c1a883070a52005c25e8359076e07cc09d88d902620dc424984b716d504c6000870d0be2162c29381310c1624bc2d086a1125a08340d2822b02ee247c1c18fcf124a17b45f54177879614f457441318002050c01884830c4624945058bea824f183c01882e70c4e08ea08dc017097a0404049812900c607cc108810f027624a4483892704d6044c6408201093e3472087c5d7021620fa080c001012604a40528047002e07cc2938997071e0c3c1d9825905ce46541fd85450d4a08443d78101021a1c342eb8cca821b065c049813b069a179419040a5805e0434023836100c6043c0ff811b10ee13d41d88259076a112405281268237005c0238093021a046c087806303fe0d840008a0f0392210448a8973042202ac09884fd111d059649380ab0d7504c61d8845319ce182a087c04706c2005c0f9813b021e24a208dc10d008e0d8400b81f300021fc474b916107fa046c09d81828237011c1b08001021a1fc474b916107fa00bc031801703fe046c87f81278392245208dca0d061d03460178063002e0342086c09306aa011a049c09302ed032e103845a8127018c023801703e600bc04980cb06c2061449480d1848e00245dd40cb805e032c006813a8197011c0498099019600bc00b81f31252034412c83a1032e2364086849f0236398a086c4af1ca10346049801703e611fc2428489061e249c49283e91762002c71e40cb89de050204cc0170a52144c25e919e8127011c031801703e6000429381430f02012412c83d507a60f4417c8099091e12fc1788391071e032c496891f12422364068829105d2249404981a71711024e0ec81db0126043462184211cbd04362b385910ca10346023839105e20f441eb801703e6203c49088f111b2072c42c8bfb005205945a340cb805e005c29f4099808e00043c0804904b20f4400b81f30a52050c8cf83fd056a033c08680cb01a219f404c81cb046a468453b40d191e221ec06888fc821b018c00b81f3028631ec6c78d85094224a2065c00107fa018c00b81f303b2076c0498247125221642508097187d024e00b8c490842399a024c0012265011e03180170286024c0238049026204340bc8c7b048e049c26082671836221c06588610396025c47b81d9189105e608681310092024c00b8179098207244ae4179828634840318c1b02f2115c47b41898286392c7a881ec82f307640ed8c0908423532086c047002e043422d804900c605e45c183851a8905e600b82471c9e0e145dd410d826201246088f5f09f20432098c049008e024c0318017026205dc1238e4f17760e14760830d061614320bbc577005d04c600b8049097e25740e480170092) (q (ReplayFast.packedGroup 6 0x14a40338f3913de0e5c1d5844908a6094c031916108fa11fc1c984b904220604870809911ae21e434a88e9105a23b405485f5088233a2033c0670286033c46c810d0042007487081c116222acc45c40cd802e0332086c04309ea003c064801708fe096404283d507a20f5c09080d901a6239c00f880904aa2394429884f047226a412d8788819f13d400780170002050c0298051003a007c23f82390f9a06d40ba825908be15ec0ca83d507a20b0414f80a71242036c50f867b0e16178a066c2c30596095204cc01700a6289a049c3510422181c04785f1002e43fc021800f019200040a1818100420074071851b045a05d41eb80b511d220b447688790a76269c114917513821872047c4f50a4e050c23f822f04b201cc1ea8f8b003d019e1208d9d00c713d40078017000214a479c89ef089212e423f818101c5017e13e827b0a11013e2ca8904801f04c4007404787aa12aa007c00f002e07cc0238099019a013c49685a11bd60172027c01703e6019c049804701321a7c00780cd0de60964231890711b2018c00085290b6a06942d883a506c224a401781ff00be203c02786bb09be023a02fc047001e033403380990d42017a066c0cd002e07cc02380990b56248c067892709c2019c34f80930d421d74483858b001e010c00086bb052602cc08f87010ed21c7448f84871d720962067c01703e6011c04c85ab1246168c49683c10d66019c34f8093120e17c42c5800f00860004301892f043a033435d8057026613a41498319123e0c2423987cb0faa1d8c7c786cb0716047419f8491097e24a2066cdeb0133005c0f9809300ce011c00789330c22033446c81912356005c0f98933019a236404980670c1a184423e8907052a17c4023858b001e010c03180010d7615ec27580511e3a248c3fd8703005e07fc6d5409380ce17c4023858b001e018c00b81f30002033c15b82bd012624bc04c90ff0a2e24cc35d80cd09d6236478e81910fee1b1c106822f04561c3447883a303ba166a049c067002e07cc3028093126502660678067008e005c0f986130c16026451885a111b20694496409980ce011c309860b0d42033c007801703e60264106805d045a168c45181af1259033e00b81f3019e24cc6f5801703e6019c0678933008e1a841068001002e07cc35d8067019e24cc302892f0d6243fc49385f1008e162c007804300c60854117822b045a1c3408d88f11146043414b88d90b56168c491892d0782165a086c4e50266047c37f8f8f0dd21ce40ea878e819f019c2f880470b16003c031801703e6000434186ad019a23640c88093125e182c28b86bb026613ac14d8f1d0fee3cd4363820d042a08bc11587390e1a23c40eb859a8127011c007801703e6033446c81910125033634180670be2011c2c5800f002e07cc294818705321bcc2d985af074a0eb41b082591252137478e87f70d8e03341738ae1051d033600b81f3008e003c1d2836112520eb412c83ab00ce17c40008527125e182c43b847f137a112c48f870d088e1c8418a815080cf011c0078063002e07cc00085290286019c2858933019a236489286f30b660a6412c83a5009e118c1b0880f125204e40d1810d120e145c0e68927141e0854018822b07e224bc7aa80cf11e1043600b81f300ce142c49980470a5203342d9800f074a0d8449484dd11b2013c40781a302724494379825908c60a642d786ad0b16018c0a1802f040207e40ad8f1d11461fdc3fe8ae103861b1c3d5892f0c3a186c29d81d702ea08cc47840cd80ce011c0078063002e07cc00082ab019a0844095890709f213cc0ff892706220ffc08940cd802e07cc033800f00a6248c026880f0786010c00080cd0fd607343a5870d0062228c49781ad08c1033600b81f300ce003c029804d120e28cc00b81f300ce142c4998047001e000427c84f3124e0c4405ec3ff0bf20296610811280cf018c00b81f30002019c49980a51b4a144427b84f11bf2249c10883ff120e044c058c2011841029600b81f300ce24cc00086bb008e003c03188d900ba015439683a5075a16843f88361229224b42318929120e069426f8ac9011f005c0f9890711b20a5c023858b001e010c0318001023e1bfc38086e90e3606340fc815b1146004c05e870c80cf005c0f980671606000400b81f30d760a6c2758683008e162c007804300c614a410185f90bea087c493892f0e0611f401887fb010a15ec35a805104b213b48c581f680cf000400b81f30d760a6c27580470b16003c0218f1d0ff61c0c10f82110162241a023c01703e6011c052808f120e019c0528047001e0334047861109fe1a8c569805c811f023c00740cd814a011c00780cd0c22023e04c808e819b005c35489c31ddd0296023800f002e0294066854d0c2228c427d9135055e1cb412c848b024d040627d86a481a3050c6c640cf8d62076c0e98156819b005c0f980a5120e019e03387ed00c502960238099002e011c052821101261532052c01703e6011c49380010d761394033800f00860a1c16082c3058a0aa4152811f11b23e3c38187fb042224cc356892709ca04cc00b81430be2153478e8591125a467457082db114607bc33d81a111e234dc1764067802e07cc023800f00c6000401781ff120e019c04c808f06c2283c0c14099842237ac153860b012700c4106408f8126) (ReplayFast.packedGroup 6 0x43c09dc4ad17d6307c4b389110bf225c2099c05b001e14a415885af02420eda093c01d07ae016c12c80530042050c0e08175023e011c187800f002e00042938daf01c6083c17c80f305820aa4093810f023a155c241862d141607bc5f5802f095a259c4888329183d03ce00b820d0eba03cc353413187a20d12029c02102e6014c0108131059d045602d800f002e00040c083a50229014e0238031019a016c0108131045a005c161860f0d4e1ebc187873f0bd6014c0c0812b821e332a08fc021023e04ac098c3d70e7d04ae023811f00020ffc00784b300920c3c1d88259190e0334165800f000243840c090c2823f047c000804707fe003c2598049061e149c11d801d0aae0f5c1d883af0302168430582110253043c0fa411f808e0d2c086411b859a046601f81178cfe0d12086c00100920d7a079c6110c4e1fc2074c6110a0e043a02dc00f000213bc27e80e280a7005c29483b70eba16ba023c04709ea0f3c78d8047808e149c27a800f002e00040a1805308fe08e4009825907aa0f4402d80850aae05d416282cd037604bc12a803f011e036a042c23907a20f54063800f0286021407e80fb0e1202fe00b808f9f9a0d12042c3d107aa0eec04380130002050c24a80a3046e3cac19e405b89ea11fc12c800f002e00043918e1b07e611641c784b880a713d4029834b04b1014e02384f5001e000428c847900a628743454053810a11e423e851900a6011c2938a1709ea003c00b80010286023c11d801d00da14ec2ab82bb023a02fc0978287058207b42f6867b00b6386c0748af10081016e23785270bda003c00080d50cd20ff413682bf0bb223844b8896d107a244452b819f0bea016a05fc01709ea0214293847d011e08ec2ab811d008e146400e82bb004a05c429d806d08f2014c50b80010286023408682c103da17b433d80bf13fa19a41fe84ad0bb218da05fc47908fa118c00780c9002e000406e842501d227fc09580f300ee02fa086c00f002e000412b89a904ea037402080e98d6e1124107408d801e000406d82b10119023e0428053008e13d400b82c3025e1a9c165801708f2149c23e82330bda19ec000800f019a036c0848f5105a6146450b84f50a5200740b98669006a3d2c2d783b7089229742568a3d0bc62a942df81c71215021623c847d0a32014c0238527142e13d400081430896113430683b700c216842ab823b046617b4050802f095a019e008816080a7011c29384f5001e005c2958001028644ac10883510c0e018c11680e301b617c40ba853b0aae0f5412c8453016a118c23f86b7003a0aec7e68a1d0bce2af4017801102c223cc15c890111ea0f141148754808f003c00b80010286014c0c3804704220d4487f860700c617c40478067045a08342ba818121c20b0404280e301b6118c23c844b041e04240438a0b0b9603a430c898d112a250c4b68ee312a5019e02382110c0e0d440478020808f13d4238806700a6061c086804715c22d8408b860c821b046427a8527021a096423e847f0aae08ea086c0670232014c0c3800f002e050c1dd851907320f441cb83d70f861cb400e8121018e44d4043860d021a18f40ba8fb7059a06ec06a867f06790436306808707ae0f441dd800f02e2188412b89cd01fa04344d48277067904361e8800f002e000407083f31bba028c28f811a811b03fc12b406789ea043412c847f08fa04640298187002e149c11d81810aae023403382b1023b168435240678582149c12c847d08fe08ec2ab802102e214ec870847908c6010c00780c902860a8c0338f2903da172c043825101d201dc05f86e50dda3e3c3ea861f131a45d444a406784b211e423f847d08c6010c00780c9002e000429380a10bda042433d80dd084a04741f384b30d2a04ac03b80bf02521b940338f8f22ea2472046c4f5021a096423f8021023208ec0b8853b21c2060423c847d08c6010c00780170002149c353825704b60234138827704ea0374212811d07ce12cc34a89ff023e04ae41e81e901d1047e00780c900ee04a47bc806710ad023608c84f5021a096423f8021047605c412b80170d4e14ec870818108f211f423180430a4e285c00780c90002038c06d859f04f60a0c08e83e709661a54563811f00ee04a4033891911de2444046891a8253000444a887b0dbe225c046c08d0f6d047e00e80210a5600044198837106220f415c82e9038e388208ec0170a52117479c84b88233014c0c384f5001e000416182cb0062033408c810d04b211fc23c81810042438406d82330142042208cc4f5001e005c000860d226a1bcc1d2825908fe112c0c081158972038a086c4f50a320e5c22f40cf8e563fec6344093802e071404988ef120a240c0ff82010c863472049c1c7011a2442031c0cd1e15014e02988db0086003c064806303020084416887908ea019c46b8093053a1cda033c29301520464653406380a6010c27a800f019211fc086825911b2024c1ea83d107ae235c47388dd1012007c35981b1148204e43e686d30d92021c78c82450c12235404a885280a7018c17f806700a2014c00b8a3109ea003c0008143019e007400f824108fe08e43e681b501b6096422f8e5d02ea287c07e875b0e460f5438581150cf6046e2f18ac680c7018c0174099889227ba033c053001e000404c80e280c713d400b80010a4e)))) (q (q (ReplayFast.packedGroup 6 0x242c45e8467078a00ac344885701ae03ce1ac8ab881cf019405b80510472003c000852707a2039c06382591cba13f406e809705f60df205bc05100ca08e400780b707a2039c06382591cba13f40a440e7811e0144032801300a6011c00b800108c6122c3c0848501861ebc1078343080e24f440c897b12ee259c47d8973079a04e43568c9f0986137486b40b78052014403282390026011c187800f0a52125401f80d301ae03ec6d4805506b23a5c063402980a201940098143016e00a404e803e816f016c047805100ca004c0298047002e000429383d104b2118c2458781090a030c3d7820f05f60d0c20389730bda24f440c897b124e259c32283cd0ce100a60298047011e1844028806500260c3c000852705f202dc014840107f6044c0738131022a204440682e90bf203ca098c113123a251c19482e91cde07fc674411584361844187800108020fec0898131121217e408a81ff199504c627186ad0cda1d4c1e4861105d204c43d780f2826308f429d831c81e7003467440e780a6011c0478611061e000420083fb0226086c02d805100ca004c00b85270a52059c48588131242255c1e685f9027219c4203894f04b212e417888dd199607fc1184029816e014c023808f0c220144014890b1242252c4ab85f908ae23d40e38756805302dc02880650472004c029800f019200a44088823101e205c23383c50d5a138c22b9079012e202c043880104ba04d426984ce8053016c047805100ca08e4029800f019204e4073891d12e224cc242845720f2025c1448259120a021c43883d5038e085c12e802909a6262454b80f281cf02dc0298047011e1844028806504720c3c00b80e709a6049c2fc8407018e04c442c8bd510c6045433e81c710a904c604a8097124a23e40e38114824f244442b809720f1039e05b84e30d5a023c02880650472003c06480e7121224443c29079012e3c64043860910ad039e05b84e3079204e402d8053008e023c308805100ca08e4187800f000217e414a8407018e09641ea80e7123e24b4492846705ae025c1e3858b01b6222c46c40e78472031c08a81c701ce025404b88f881cf08e406380870792049c22b8f2b118e039c431412789c61ab41e488f310aa119c1308a3e822b17e418240b780b6014c023808f0c22014403282390026003c0648819122625ec4a6892702721ab414a80b712ce121422b907904b223ec043809707aa085c12e886512ea134c079c1b1156d02de40c893d079a253429382f90286086c26582e9016e027446440b78d5a04e400b802b0352097c5a78b3916a21a1c0fd408f80a2019411c8053008e003c00b8001028608441a88063041a182c0ba805b05820a9c245849915c2029c12c80db143e19ec1e8870b068901960298051008e0214047806300b60192047c0f3016e023a079c04700a2014c04280170eb6007c1eb825909de2b4402d40b780a6011c3088051010a0c3c00780010a4e126411e8c25003e021c2ad85cb1ace17841eb8b6104b2135c27784fd0292037403e8097016e1bdc61580f302260ca4484891d1222242c57e887c81e724f44bd8967111a2bf44a6408f8a4e1574023805100a6021400780170002007c1eb825909de13f402d80dd019a09d40638255012e03ec16282fb0bda01f4588867b016e0eb437b91550689021600085270286122c3c084850aba182c17d82110f5e101c06188ad12ee24f44b383430a8617b447d8dbb0cb631ba029c051008e003c00084fb00a6021416082c3058a0aa415782a301b6323c047848b0a4e121417d84fb002e000400780e30f02083c51881430c1e04742f6867b02fa03cc50f834481e7149c2f6862f21d205b4017408f89f6014c0324085802e1aa4042913f0eb90216245872904b1014e27d8051008e005c11c80530fe2122c042820d0eb9021627d80170a4e050c16282a902ea183c08e855680a7014c0288239002e003c00081430a320f541e880c7010a0b1415780db143e1c2c047408580a208e428c80c700a6005c51884fb008e003c000820d0eba1aa4379812f010a025c06d405380a208e4009801709f6011c0078063054626a43ae8b2704aa122c24c827704b22fe40984051808e050c0108053003a0f5c0e0817500a2045427d82a301e5045602880630042014c00e8047001e005c0008611022a144427784fd01ba043c13a812721c202dc5858109023e1ebc57086390bc21bdc047412780a2018c023811509fa043c00b84ef144e003c00080dd0c2200741eb8021061e14a454380351e0a16bc57081f4823f308465b411580a2018c023861100a600840a1801d038205d41eb811f04b20454893810f011a07d208ac05100c6011c30880530042050c00e81c102ea047c1878181021e0234036c7af183901460298021028600740e0817507ae047c023852700b609640938783042201440368181011a0454159408d8f06084408780010a4e050c241862d05f6282c0f8813a80db016c0e0812f150e064c04640518582049c00e83d700b609640298021028607040ba811f008e0c3c00780170a4e0844028806d0aae123415881210762056428e867f026617a421381ec8267003c0a181ef042610c2028c2110582049c00e83d700b609640298021028607040ba811f008e0c3c000852715c2120c31682fb141607bc09980511396) (q (ReplayFast.packedGroup 6 0x3ec02f800105860b140928121157a096403e80a10902007208ec00f00ce03ec07e8029002e14a406980d704aa289c16282a3053a01742d9860d00fa154c0628115178e2e9c0ff8b7a80cf003c00b8f4700ce0964059805315a20a8c09284ed01dd02ce00780011521019e000809f001e3d1c28882230902109c033869d0286390c00b81ef05821d7409640678c1619cc3e2405f823a017c0338259002e1a9c05987c502760832059c0b3023a017c0338017000204ac007812701b61aa4014812f031e04cc09dc2cb0cfd04ce00b852704ae09f42f68678826311fc89f860e824f005c7e6406789fe13c4093405f816604c4099813b02a213e412c847b08fe00a427c860d001e00041a383fd01aa027c0ab806700be0082033c001013e00a4186860d0a4e050c2f68425019e019c47741578002027c014830d0042017c2128c2917d9017e0a1805f046607b20a8c0b30266051a028c05112f504ee09980b3026204ec0a3c7af0c1a30aa0a0ccf51bee07fc73d413d80523d7c0a188ef0206318c73d81d91b4d04ce098811d0166083409985a7027713e44f84133802e149c165822b0bda19ea098c0170002003c08e812b1f9a036a095c01716e5049e007801700020374071828304a9047600b82c10cfd04564f58b6c818b00a40628bb481df182c10880ee821b003c00084f10546038a01bc02900ba050c47780c500ea00da085c8ed11d217d446b40f383b223ba077c0ed0251039e29384850c9d02ce00b80b30cfd0396014824b0316076462140d1801e005c00082a302a500de01b8b62817b00a400785290f5902de014800f0246015a059c2810062003c000828304ee036c07084f304b2121c24581be811f0a7412a405b83d2012447c4055858a0b3412a4053802e09c412a404983d22fa42e7896c808f050c6228e2d03b2362a015c8fb11e223e446a8f4f120a240c0f4828b099a09ba014c02b042200a443b806300b60b9c30582a9041a005c1e98259045615342d0822d0902122429385ed0002028461b83350c5e01162ec88f8805700a443b802b0c22183c27d82e6805700ac0148877001e005c0008527008e057c02280490a22122461b84870f5e1a9c08e86a50a160a8c2ac810f02a6265c5e6843719850126022802b00520f4c43b87f104b21ebc27e804900a610fc21d8c150215014e01483d30fe214a443b80450f5e00c46b1825900b613f400b84ef144e16bc7998049008e00ac0298917123a235c2c88d07202e10dc678405380b613f400b84ef144e01242fc88ed1306056c0898cb9195e32cc1cd83a9093612c2022c047005600a41e98877008a0b9c243810d09de13f402d8ccb002e003c00080dd04ea0954162810b09321d6c1c680d10292022c5888732808b011c0158029008a014c61b80b7028632dc65181630676344a029c02907a621dc12c84fd025600a41e9825900b6005c27e800f000213bc06e827504aa0b140668a27008a00ac2938143018e1d6c0a480970bda2c4402983eb183e2352029c047005600a443b81431996056c05980ad1afa051c43d4045805600a41e9800f002e0004047825909de13f4024805b00a6245406e8a2710fa033400a80e511ae01544068127008a0fa45ee408f805600a461b833b0656044c3ac802b0226011c0a18db502c6396a032c00f002e000429380d901a62b4404f879e80a700a443b84fd0255011e01483d310ee01944508053008e1ebc665808f04b213f400c810e811f00a443b80651142014c02387af199600ac61b832b001a044a023c3d3002e13ec3f880470d4d0196015802907a621dc00b806509fa142c12c808f199630dc05bc32b011711140894065805600a443b806509f6022c665808f8f5e17e402988b68117043c00c8b9880cb00ac01483d310ee005c17382590912042c66587af0bee1a9c459804782860b0c1628064805700a41e98877002e050c489802b12f613ec51887f105ce238c244860f0eba20fc08e850b05860b142eb8047115a019619d8174808f149c0af815b047e1564658402b805221dc48980170a521a0c308802b008e22b403287af00620b9c6b184fd00b625d451388e30b5e056c2c88cb30406377a032c02910ee011c456802b0d06184448983d3002e0194028848904b2016c27e8a27111a0054471881900aa056c0228ba680cb25cc00780170002050c0708ad1080623ec1398277119225e40a386411b81011e015802910ee1a0c308804700a61ebc00c805080a700c4557405192e61a0c3088913002e014449386491d22387c0ff8d1c80a31a0c308800f01a604aa023c3d3001e005c000814301c2100c06e80cd059a13f45878174805700a443b86830c22244c1e9800109de0b9c12c87af0912120441f89670056027c432808b18aa1cac61a402b8d06184400780d5025500a600780c90a4e011c028805300ca004c0478029016e2c2c07382f9017a20644bd894d11920f24356802b01e613bc06c80d7111a219467284d30d1203bc2318043008a1bac0e840f3802620644a6802b0a5203ca05ecb0b0c22004c1878001017a24744ab89471046234c1e28467005604541ff81e6822b003c06480d901ae226443884e501662a5434440bd96161844009830f001e04542fc80bd01ae01bc3f28b3c817b000405e411589c61ab429382f9001e03242948909101a) (ReplayFast.packedGroup 6 0xb62032c02b0062172c0a180011416012460781db187101262e5802b00be005c0a1808703e2011c024896f11f207740ef866b1b35012601585cb010e011c036805f028607c40248065081e1044204840d077e00ac036803100ce01a431c406d801e00041fe84a900720fea034c05f12061abc417802b00ce096403484ed09e21842034c5f1005223dc018800f002e000403484f91686038c43d8905144e02a43664069805223dc47e84db0a520d6c2f8813711f61844057877f0d3e33e41c08d0680cf00a4293848708fa0c3417d8ad71d250196477891b0ba62442023c0310002120c0238259085e082431c40498b96021c01580310052003c00085290a06018c108820d1ebe181416082a7054a036c071805d0b66042402383fb0092148c2df870706422fac4704049805214a42d981430b96021c0f881dd10f623ec027882f0156331a023c00f09060964254842e8057017c0078067008e00ac153820d059608b4115804902460964032846900b5019629385e9188a11a42128a4b02110126108912b0a0e182a015c04700ce017c0078527005603542798259009217a40658049008e00ac2798259001e0354888806700be005c2858065016a109403640658a4e17a40148f5f0f5e180424080f7014204f4057897712f2014647d85cf1cc90126023802b09e60964231800f01aa4444033805f0052005c294814303e214242e589c70832100405a91610f8a12e428587af005e01240288c810e0a33a2028c02f002e022c0ff892712f225ec3218e90809320c448c891b123a241c42b80770fb100ae023806700be003c00b80010a4e050c01581f10bce012412c848100a22b4407040518d3a2af2024c00f024a13fc0768053025500ae023806700be000429385e90056144427f84f901da0ffc3d7812b085e0192015c0470056017c0148067001e005c000814304b2272c02680690a1604cc0498f5f07fe1ebc06980510092332c240808b084636d4079806c80d31be4307402b80be149c2f4804700ce00ac03482590126032e3e2805b084a2b8c56d409388c6149c2f48029002e000428581331ebe0ffc3d786011e9a03dc024807712ee25e44bd886511f625cc2e790a880d313fc27c80ed025900ae023800f01a600ac27f80ed025500ae023805f0a4e17a403382590056183c3e2844b00b615240224033828609fc01986e08057003c0698029002e00040a1850b02663d7c1ff87af00a201246658481084636d401581d900d901260148f5f0a4e17a407b87d10279011e033805f001e005c0008527009203740718a27019a09d455e82550bd20a8c14e860d185600a429485b300ba042c2df8037022a080412581a70bca18a2022c14303e2011c02240498286019c293805f009202d42f381f1027613b412c805b00d2024c2128029002e14a410883510042112c28d84b900ba00741ab803500f9024e014830d0b8501a602f8067009202d4276825900d2149c2f38143088607c402d80930896011c25640938052005c6d28e6500ba024c5e28cd8812700bc0a181f10402011c47740698286149c2f381f100b61834034806d005e399418b8201012620c2036c60d0286149c2f381f1002e00bc06789191236241c48e88ef0b9e190c63c4069828607c400780d7084a032c5f7404980ce00a47af804900d2043c307806d0c1e003c00b8001092e13c406d875d05820422034c00f00020472024c05f00ce0124007800100d2018c108835101b6182c07f82a9051a041412b406980be019c024800f00523d7c0008143021e183c03480db019a125c07787af04b233d46008cdb194612040ec8acf15ad01a6307810f00be019c024800f00523d7c00b8527028603fc03484f1051a1d7416181ed0bd232fc014814302062b5c5e987a3133604fa050c0291ebe050c0a740698c1e04a2024c029002e000429381430bce0fec0f880a10092043c3078069024e03bc3d784b91a16307c68d870714e623e2093c00f01ae050c0f88029002e000429484f102a636941ab870700ba00d42568553137e2f4a024c1430a4e179c0f8800107f600a400780170a52018c108835101b6182c07f84f1055212e412b83570e0e00d402b8f510aa6011402489bf17290286007800101420476031821101b6182c08482a905960832050c017021e183c034810905820542034c60f028607c4007800101b6180424b87ae80cf017c00780170002149c0a1806700d2035408e81270bce0284505822b058604ec087860f02a3332c89887ae827713b46cb4127823a003c033806901aa120405a828d01de096208ec021001e019c03480d501f6017c01480010a4e050c00e81c100fa017408e80b50bce02841198a0a823b005c28d810f0c1e332c3d784f11b4901a608e800f0002038c03484ff055e04bc00b80690002003c08e80e309fe0abc35482590a1614a4014835b00ce03ec07e805f0a4e050c0c7825702f6049c30787c508f6028434a8ad51e960d12093c00f00ce03f4014801700d2000408e80e309fe0abc354818f04ae0964116822b08d20282034c001001e047407181270276182c30684f9041a0964116806882770474033805f00520844095825902663d7c64387af00a2084400b8ccb0116246c483891d0c8639a2099c029000211e43a1412b8422000400780e309f204b2093c00f00ce))) (q (ReplayFast.packedGroup 6 0x166436d84d501ea1bc437a87631e4e00b4015811f014a1e54056402b80523d7c33182170056078a016c029121a242438e89128057080c10080928037017c0a1802b0062011400d8ae1004205d42aa802d21c2019c588825909060ccc1be8344805b050c01580310036011401081750aaa0074014901b15c2012400780010a5212ec2d8802d08fa00e403e825906b613e427b80f901ba05246a78275006a0b740f68f83006e06f461580650c421c9c38f8068805b006c01580310286011401081750aaa00b40148f5f0056006c5708529008a12ec2d88031028600840ba804905460a8414e804f1a9e043c12c862d1a2900b60228021028600ac018801b003a01f40148f5f15c214a425d85b102ea003c00b80010a4e095402989a904ea43cc020805501b20d6c1ff80f906ea00b402389c70c4213fc3a58d4f185606f407586631062022442b4055805214a42d8800f000203740318199021e353c77e8cb28043005c02a401b80360082033c029001e005c294812300d6015a027c045005214a415182a1053e16cc6a780670a01006e015848704b202f4022803100be00a400785290286006c027863b0c7a34f40308e3900da01c416082c505460a7414f8fb50a4616cc30885c709da353c0a481ed01ca2ed2038c0170a4e095402982cd04ea09cc2f78fb505e60102036c02b0062121c12c804f0c7601840228029002e14a402e8071053e289c0ca84f1228d013e015848704b20114014800f002e14a480d854f066e013c091806b80ba01c414f8a27132a0652027c02b0a9e121c12c80bd008a01240188029001e005c2948143009e095416282a305420a7414f8fb50b5a353c07c8067029207b401b81bd1856188403280470e3e12b2033c0bd01f200ac0148039176a18440878075184e30aa027c2cd04ea09cc4f98fb4808b0124015803100be00a400780010a52013c1ad80e3008a0964092812309fe13e4030820d1ebe18ec03580210a9e019a035c02b0092013c02280310002003c071825900c218ec091812501c215540b8801d04ae03fc03e4045800200c42938143090e11f4241823b07fe0bec3168a0b0089019e01485290b5a065c2918d4f185606f448688311236247448388a1122e235c09b8225034a098a027c04f005613cc12c848700ce00ac024804f001e0354279825900d60004241809f090e00c40148017028608ec010862d0c4e2b840f8850b084a353c638406b890e00a4294808f090e019e4e5804d0039013e0158039006200a4294804f041a01ac03684f10c2216b4570806680db01ac01580390062013c106810f009200a400b852904b2121c241806d097201dc1ab86a70b6616b4046871880d700ac01c8031009e005c03582590d52121c241806d011a08ea035c029009e2b4c02e802b0072003c018820d021e000406d8f5f00be149c0a18511017a13c425486110c7218ec08f806b0bde09ec0f68a1d20be00a4291805f002e0ddc53d8ac70136080483d8cac813700a41b5890c80d7003c0158031041a18440148ad31ebe0174291810f0002036c024805f002e10042ef866300d6287c07e842906ee095c53d819d158e024c10088311236247443e89070442134432182788127005c65783b9195101ae0a18037040204fc0ec8c90809f003c01580390002036c014803105820b14027805700ba064401982a5055a18440498511017a12a431c863b0152026c214806b0211026e02f800f002e00042168a1f013502a605e802b0062017c00780170002149c0a185ef03da287482f809b86ee2b1c2e285e2812700a402b802b002e149c2948259090e120c03682fb097217541ab404f805600e40248029002e14a402784f105520ab412c810f090e01dc352808f8fae16c203bc6231991013e015803900523d7c294804f054a065c03b85ac807313b401c407780562b84018861100cf358c010404f858a0b04000800f01b600ac01880290a52050c2d9804f0aa601f407d803503da0d5c29185c51a9e0392027c0290a5216cc1628bb5005214a42d9802b1a9e2b840b485c6809300ac0188029001e00042e580490906011c12c863900ca10ac033821300c2013c07180b509e218441a8820d054a017403e8524809f172c00b804f005600c4024848304b218e40308047001e019c7a380fd042600a469e80bd0802090406b8255144e0b14151805d0a02148c03e84350aa60fb41ae90bd0ee9013e01580310092120c12c85cb0c720184023800f00ce3d1c07e821300ca00a469e80bd002e00040a1804f011e038c513825500ba0b141518076811f00ac024848304b2172c018863900ca011c033804f00c2003c10980291a7a02f40a180b509e218441a8820d054a017403bc52300fa076c2a98b8e80c301940148d3d00c2003a033c09b0fe602ca032c00f00023a8a027c02b0092120c12c85cb006218e400780471e8e03f402780291a7a0194030c12502460834030406591e220bc02f89030056120c12c800f002e0004071887b016a13c447d89050156190c686404f8052003c00b80010a52034c06b8255144e0824151805d049616cc0278bda809301242e5802b0062017c00b80010286282c03681f100ca240c033866b18d501a60a181f1001e005c0698275011e12b2033c1430b9607c402f890311f210143358031002e149c62e82fb090e) (q (ReplayFast.packedGroup 6 0x2e01480212036005419c81870c56146428980170a4e156c2ab8033002600b435285831b6603a45b585e5001500ce0108527002a0ce42ab80292036061c31585190a26005c00e80311a9e17945d686a50d52160c31082c10d9e066c56b40318052061c00a80210c56331c0038029030e0054010862b133900860c380290a5200bc2d88020805f00540a183df07c606dc00e82390da900862df8187002a144c0148017028600841ec83dd003a007c11c8175058a0d4409786a90aa6353c5b58ba303fe0312010c015002e00c4017802107c201e411d86330596045a018c029030e00542838d4f00620f9419380b91eda2daa018c0150a2604bc160801700f229ec08b4021802a149c01783e105f20082017c029030e00541f28553064e1cea016c0290a5200541ee835707c20c340a1807300f2065c6a78b4700162e4c1138bd680170024005402b803a00541ec8143013a1e1a010c0290a520d5c00a83e500e6004c01085ad0b620ab439440218a4e156c0148021052200ac4af8939115215041348bb280570084293855b00520c3400d802b114a21cc18a804b175900ae014830d0056220c102804b1746058c1ae402b862a15045d6804b112500860cb85270ab600a418688df11ce236c44e85410037082c00d8eb1070a3a9200dc389070e3a72005cba3001637ca00cc01500f605c45004015803200a400a8f5f0056006c0078017000214a40a180210932183c01680370a0e00cc12c86a70f02121424480e700620b0415180d10686198c06d835702c2042401a8103005e154c1008b6c8067144485c8032806f005400c801b004212640a34031802a006400d80210932183c02f84850912039c1a1805b014204f470e81ff1d1d00b600a80190036008424c860f0056017c00b80010a4e3d440c480c720f21e5c2f485110912016c6d2808505f61ebc25d802f027a073c74740218056006c01485290182030c12c8021032e392c01684ff055616b40dc8256805b00ac0108e4b032e006c06182590032005402f80290a4e14a401986110b5a07940598095012e17bc01640218036030c12c80bd003200a400a8f5f0056003c0008529006200dc06e84f1095218442d980210226256c47183651119008600c80150036030c12c8031001e000401b80dd09e2184401485290b6602f47af802b0a4602cc01085c51a9e30ac5da820100e900de00d80c304b200c405980bd0182021c00c8029002a3d7c015800f0192005c00080d909fe01841ff84030a46096c01b8c250b9600e4089803b0082011432084c702d619d442b87e31e6a06aa022c029002a3d7c00083ff0ac1010600c805f0162246a01dc0190162247201cc01500be003c064897910ca25ec4b9864102d500de00c8015025900c600d80c304b2030402f800f0a4e025407e80970bde00c406984ff00c213cc612812a806300c4019c00f002e000408684f11ecd00c6293805f0bde005400c801b0c2200b6612812c80330054015801b00be00a400780010a4e14a4117802d029a16cc1088063041a0d4430582a70916126406d8259143e025404b80bd00fa17bc2a984d920be0062016c03300350066015814306ee29ec1de81071171005600a852700620bec00c8001001e006c23f825909f213b407180cd01ba00a429484f7002e289c2d9802105ba02f40a1801f02ea00b41a487cd1f7e05245888377017d00c600d847f04b213b427c8001001e038c06e80cd0e4500b60148015061a006c23f8ba104b1006600d847f04b200ac27684f90002003c07180cd004201f40a480c6802b00c400d8001001e11fc12c84f909da038c01080190626033406e8275191e00a429484f7002e289c2d984350056017c2938723002a0ff42f7855308ba408c1969157005900c61898001001e006c23f825909f213b407180cd01ba09d464780290a5213dc00b8a270b66008416e84350056017c293845106921c8c00a85ef0aa6141419b854f005b353c273402b803600a40078017000200ac23f825909f213b402e8a2701c500ae00d802b0912096400a80b68057006c02f800f0002149c015802d0062122c12c80b30246038c2788037184a151c24c4037805201745538610805b006c016860f0c1600ce117872e805b00a40078033005a048402e402d80660a94156802c806700ac0198211005b1ebc0164033801e005c000850b0d4e13c4071402d80be00b400d8527006625dc01b84570bce259c2e68e64806f25dc29385e900a100ce007802b00523d7c00d80010286101c12c80b3024602dc08f80330eb6038c00984a91732022c3998db4805b00a47af896312f2251448d8039131500ae015802d006d00e618085f7028100ae015801b0052003c00b805d00b20a84091801304b20214098850a806f0084014829f04322b4a016c02b0042033400d805f0052003c00b85270a52018c307802d0b661ebc14f811104aa17a413a8273006e0364091804d06b6096401d84850fb6016c0378b56806f00a4294802b00c6183c01685b30b5a006c2938057002615748a2402d8052005c2858497144e0172015c021019a006c014800f002e122c12c806702462b8402e829f144e2b4c2d1811104aa035c12d827300c6162c007801b091609642548123017a00a47af804300be032400084990c22021c0518639200e100421485cb06fa) (ReplayFast.packedGroup 6 0x14da367c013800500020f9c0048029000a41d2000c00b001a000c00090748007001481b80230006001c6f4400b800a3292004cdcb01be3712001c001000637ea002c14b000a001c0a58005001a00040058cbd01be330a003c3730031000e19f8002800b001401c8025000b000c002802700460d8a002c003004e008c6f340038052004c1b48dc5000600ac00287471845000e01b80290006001c0188e32800f000c0008e44800b00046e540038002000c170824f01220012001c2eb20ee38d4000c001000e463c7b889ee8003161400180070f5200040018033198e33042b4803319820cbc00d8cbc800300346e98ca50406000c1088dcf00123754342800f0002375469581f3048e29e2007c6c502023d7a004c007065e371401180348007000c65d8d690007001c0018311086a0fd4004802f002a0044006800e802b001c7f1831307ea005c00a800d1982434c65e40159b92434c6e2400f998233246658cc50d7e08047d940098006002400740119b9237446528dcd1ba626bc4dc400f87ea2b14007800d18fe332c3d28ccc801f37546528d2b02de374a001c585000200442b18015001e0044001800d004231fa001c011002a005c6108003000e15c4100800d1982332464985690a7229f451d8bee8023373c6528015000e374c10180171ba2007c2b88dc90ad229f40088c22802b00546638001002a00b465e8cc1003a404a00fc01f1ba900de83b8d2e802b00540168f21001a41dc6e240338d72001a00ac083002a1fba017d08f002b113c2248015000d00860108cc11976332c66682470d0a1284328402d800e0e7c0aa844f063d00a61bd80188043162c2b483f6802b143400a401f8ace37346e985fd1ba1001e00387df16d5003e22a830f1ebe0e6c3294007800e102a004c4a306f200240074011810200a2004c09113c1000e006803700120b940018004801300340084003801a0024555802f02c6296c361809100061e742af80208023330c004c00d006e058c65d80090066004404880031612298c1b685888023127406f8091197a00442b4802c8023007c77f400980220024019800d19d6037c67080398122006201bccc5002200cc01b8d9d001a008c65e4037865e3672019c011006500d616480148067009c6ce40318e223302017c00d197500b6048800306da331a014c41f0051003e227800e805701fc0134009802236742b88009131d007e200801e80530bdc4bf401d8e9a1d7c00e400180023d92013c0011e8100960008f48800b00040024021800214b200fcedb05f900668048323142e0c3200bc0170031006e011801a803b008c5104015802a0c3a00dc7931c1a148200cc3f9207e051472e8f5e802f113c2248535083a0bd412c401581320c32009c0010fc1003e12c8c2d1345002e1718001802a00041ec83dd003e0f6c0058017001e004c33f8019036a06ec51e4019802e003c009867f002a00041ec83dd003a007c11c83db001600a4294814304ae05f401b8a3c8027005400083d907ba007400f823902860b041668e4b02ea14ec01d400f802a00041ec83dd003a146400f8239018e021c014830d07b6004c289800f0192005c29481430086016402b81b505561bbc0ba82570b1616b429d8bbf04b603f46d285830c4200d433c86b31ad6204440a88211002206426a813501e21bec3374001802a144c014800f002e0004294814306ae008400c801b07ca0ce4012818f006200fc1a2867f04fa3f3433c8277059603840ba84b90f0e1dbc5154025803600a40108529003216c42d682ad002e392c1688118803700a40108529003216c42d682ad03fa005200cc021002a00a400b8019032e01cc02b82ab04322b9408d4019802a1464007801b0032009401e80fb0056031c1698030804b006c53d8019802a008401483e50662002c46e852906ae004c00c401b8052002c46f802111ce00942948357002600541f0807900e60c345a385b70035009601080290a520d5c009800b002a0ce47c183e500f201cc0cb8ab911b90086014852906ae004c00580150a4e050c1ef83e3036e00bc2dd802d05f2027446e8019807e2ae2009c00b002a050c0128039002600cc1f185bb005a05fc32b4013802a00e419c8019002614ec28c8513077600a429483db07ba2efc010804300b2015c10c858b0b5a160c01a8d6b102220540138818806b005419c853b077600a44a0895f12ea009e38e84650635008600a83db007200640148529006a005401c833907ba00741ed80190a76009400585190a2600a400b85290286239c40485b100760a1c160817b1172009c429875b11aa09940208d4f00421a942a980a71e2a0d72020c00b101204e421e80150a260eec0148d6b1e2e154c10b8ff311ad00ee014801507b614a42d883dd001620244738513002e04bc35485531a9e35aa01cc0150a2600a400b8529028600bc01983d907ba007400f823902ea0b140da80590b6204bc354855303c100de8218196806b065c82181928067009400a8513001e005c000814302fe0d1433f8fcd04ee0b0403780db00e604ba018c143082500b600a83e30052003c0cb824d0242015a010c0290176353a005c0150052061c005807300b1004e00a802920a1002e0148187002a008431585290286406c00583e307b606dc1ab8f83013a00fc01885e5020d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40350 : (runProg 6 (evenMask 217) (s40350,get4 s40350 0) p40350).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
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
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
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
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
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
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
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
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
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
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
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
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6225 := (m.poolC false [9, 58] [15] 0 0 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h54 h57 h66 h68 h69 h75 h83 h85 h89 h110 h115 h118 h121
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s40350 := ⟨⟨⟨⟨⟨⟨(R u65 Z31 65),Z3978,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1375,Z5160,Z1375,Z1375⟩,⟨Z2136,(R Z7186 u75 75),Z2136,Z2136⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7609 u83 83),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u65 Z441 65),Z4212,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 Z1560 96),Z5733,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2279 112),(R (R Z7296 u75 75) u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R (R Z3210 u110 110) u118 118),(R Z7715 u89 89),(R (R Z3210 u110 110) u118 118),(R (R Z3210 u110 110) u118 118)⟩⟩,⟨⟨Z714,Z4458,Z714,Z714⟩,⟨Z1770,Z6557,Z1770,Z1770⟩,⟨Z2453,(R Z7375 u75 75),Z2453,Z2453⟩,Z3464⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z4702,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1980,(R Z7069 u83 83),Z1980,Z1980⟩,⟨(R u54 Z2754 54),(R (R (R Z7501 u21 21) u85 85) u89 89),(R u54 Z2754 54),(R u54 Z2754 54)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z4042,(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨(R u32 Z1425 32),Z5235,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2172,Z7214,Z2172,Z2172⟩,⟨Z3080,(R (R (R Z7633 u21 21) u85 85) u89 89),Z3080,Z3080⟩⟩,⟨⟨(R Z509 u66 66),Z4266,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u96 Z1601 96),(R (R Z6123 u21 21) u85 85),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2315,(R Z7317 u75 75),Z2315,Z2315⟩,⟨Z3255,Z7776,Z3255,Z3255⟩⟩,⟨⟨Z764,Z4518,Z764,Z764⟩,⟨Z1846,(R (R Z6905 u21 21) u85 85),Z1846,Z1846⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R Z7399 u21 21) u85 85),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3557⟩,⟨⟨(R u32 Z1206 32),Z4924,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2017,(R Z7100 u83 83),Z2017,Z2017⟩,⟨Z2821,Z7532,Z2821,Z2821⟩,Z3794⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4102,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1466,Z5272,Z1466,Z1466⟩,⟨Z2210,(R (R Z7231 u21 21) u85 85),Z2210,Z2210⟩,⟨Z3108,(R (R Z7657 u21 21) u85 85),Z3108,Z3108⟩⟩,⟨⟨(R u68 Z605 68),Z4330,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u96 Z1643 96),Z6227,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2346 u110 110),(R (R (R Z7335 u21 21) u75 75) u85 85),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3326⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4574,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1873,(R (R Z6972 u21 21) u85 85),Z1873,Z1873⟩,⟨Z2647,(R (R Z7424 u21 21) u85 85),Z2647,Z2647⟩,Z3618⟩,⟨⟨(R u96 Z1244 96),Z5064,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2038 48),(R Z7122 u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2887 u118 118),Z7566,(R Z2887 u118 118),(R Z2887 u118 118)⟩,Z3848⟩⟩,⟨⟨⟨(R Z374 u4 4),Z4158,(R Z374 u4 4),(R Z374 u4 4)⟩,⟨(R u32 Z1522 32),Z5495,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2241 u75 75),Z7262,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R Z3153 u121 121),(R (R Z7683 u21 21) u85 85),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4394,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6393,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2406 48),(R Z7354 u75 75),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3418⟩,⟨⟨Z991,Z4638,Z991,Z991⟩,⟨Z1929,(R Z7042 u89 89),Z1929,Z1929⟩,⟨(R u54 (R u49 Z2682 49) 54),Z7452,(R u54 (R u49 Z2682 49) 54),(R u54 (R u49 Z2682 49) 54)⟩,Z3670⟩,⟨⟨Z1328,Z5110,Z1328,Z1328⟩,⟨(R u112 Z2074 112),Z7159,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2989,(R (R Z7585 u83 83) u89 89),Z2989,Z2989⟩,Z3871⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3994,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1383,Z5176,Z1383,Z1383⟩,⟨Z2146,(R (R Z7190 u21 21) u85 85),Z2146,Z2146⟩,⟨Z3044,(R Z7615 u83 83),Z3044,Z3044⟩⟩,⟨⟨Z471,Z4226,Z471,Z471⟩,⟨(R u32 Z1573 32),Z5745,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2286 112),(R Z7303 u75 75),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3228,(R Z7721 u89 89),Z3228,Z3228⟩⟩,⟨⟨(R Z723 u110 110),Z4474,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1796,Z6606,Z1796,Z1796⟩,⟨(R u48 Z2463 48),(R Z7380 u75 75),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3491⟩,⟨⟨Z1167,Z4718,Z1167,Z1167⟩,⟨Z1996,(R (R Z7083 u21 21) u85 85),Z1996,Z1996⟩,⟨(R u54 (R Z2759 u50 50) 54),(R (R Z7508 u21 21) u85 85),(R u54 (R Z2759 u50 50) 54),(R u54 (R Z2759 u50 50) 54)⟩,Z3760⟩⟩,⟨⟨⟨Z262,Z4058,Z262,Z262⟩,⟨(R u32 Z1432 32),Z5247,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2182,(R Z7218 u83 83),Z2182,Z2182⟩,⟨Z3087,(R (R (R Z7637 u21 21) u85 85) u89 89),Z3087,Z3087⟩⟩,⟨⟨Z518,Z4282,Z518,Z518⟩,⟨(R u96 Z1605 96),Z6159,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2334,(R (R Z7322 u75 75) u83 83),Z2334,Z2334⟩,⟨Z3261,Z7791,Z3261,Z3261⟩⟩,⟨⟨(R Z772 u75 75),Z4534,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1852,Z6915,Z1852,Z1852⟩,⟨(R u113 Z2517 113),Z7410,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3563⟩,⟨⟨(R u32 Z1215 32),Z4979,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2021,(R (R (R Z7107 u21 21) u85 85) u89 89),Z2021,Z2021⟩,⟨Z2828,Z7539,Z2828,Z2828⟩,Z3816⟩⟩,⟨⟨⟨Z310,Z4118,Z310,Z310⟩,⟨(R Z1488 u21 21),Z5298,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨Z2217,(R (R Z7237 u21 21) u85 85),Z2217,Z2217⟩,⟨Z3121,(R (R Z7663 u21 21) u85 85),Z3121,Z3121⟩⟩,⟨⟨Z618,Z4346,Z618,Z618⟩,⟨(R u96 Z1647 96),(R (R (R Z6245 u21 21) u75 75) u85 85),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2352 48),(R (R (R Z7340 u21 21) u75 75) u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3335⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4590,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R Z6981 u21 21) u85 85),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7428 u21 21) u85 85),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3635⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5068,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2045 48),Z7129,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2892 u118 118),(R (R (R Z7570 u21 21) u83 83) u85 85),(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z3855⟩⟩,⟨⟨⟨(R Z379 u4 4),Z4172,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u32 Z1532 32),Z5541,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2248 48),Z7275,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3158,(R (R Z7687 u21 21) u85 85),Z3158,Z3158⟩⟩,⟨⟨Z677,Z4410,Z677,Z677⟩,⟨Z1723,(R (R (R Z6404 u21 21) u83 83) u85 85),Z1723,Z1723⟩,⟨(R u48 Z2410 48),(R Z7360 u75 75),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3434⟩,⟨⟨(R Z1010 u4 4),Z4654,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u54 Z1934 54),(R (R Z7055 u75 75) u83 83),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u49 Z2693 49),Z7464,(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3684⟩,⟨⟨Z1352,Z5133,Z1352,Z1352⟩,⟨Z2084,(R Z7173 u75 75),Z2084,Z2084⟩,⟨(R Z2994 u121 121),(R Z7590 u83 83),(R Z2994 u121 121),(R Z2994 u121 121)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z4010,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R (R (R Z1410 u75 75) u83 83) u89 89),Z5185,(R (R (R Z1410 u75 75) u83 83) u89 89),(R (R (R Z1410 u75 75) u83 83) u89 89)⟩,⟨Z2156,(R Z7204 u89 89),Z2156,Z2156⟩,⟨(R (R Z3051 u115 115) u121 121),(R Z7620 u83 83),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4236,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1577 32),Z5887,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2304,(R (R Z7307 u75 75) u83 83),Z2304,Z2304⟩,⟨Z3236,(R Z7732 u89 89),Z3236,Z3236⟩⟩,⟨⟨Z737,Z4486,Z737,Z737⟩,⟨(R (R Z1817 u67 67) u115 115),Z6698,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2473 112),(R Z7385 u75 75),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3510⟩,⟨⟨Z1194,Z4757,Z1194,Z1194⟩,⟨Z2006,Z7089,Z2006,Z2006⟩,⟨Z2796,(R Z7513 u89 89),Z2796,Z2796⟩,Z3764⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4074,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1446 96),Z5260,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2187 u110 110),(R Z7223 u83 83),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3094,(R (R (R Z7642 u21 21) u85 85) u89 89),Z3094,Z3094⟩⟩,⟨⟨(R u3 Z529 3),Z4298,(R u3 Z529 3),(R u3 Z529 3)⟩,⟨Z1624,(R Z6183 u83 83),Z1624,Z1624⟩,⟨Z2338,(R (R Z7326 u75 75) u83 83),Z2338,Z2338⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7804,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z777,Z4546,Z777,Z777⟩,⟨(R u68 Z1857 68),(R Z6948 u89 89),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u113 Z2551 113),(R Z7415 u83 83),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3589⟩,⟨⟨(R u32 Z1221 32),Z5055,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2025,(R (R Z7111 u21 21) u85 85),Z2025,Z2025⟩,⟨(R Z2836 u115 115),Z7548,(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z3827⟩⟩,⟨⟨⟨Z336,Z4130,Z336,Z336⟩,⟨Z1508,Z5306,Z1508,Z1508⟩,⟨Z2227,(R Z7242 u89 89),Z2227,Z2227⟩,⟨(R Z3131 u57 57),(R (R Z7669 u21 21) u85 85),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z634,Z4362,Z634,Z634⟩,⟨(R u96 Z1651 96),(R Z6270 u75 75),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2362 48),(R (R Z7345 u75 75) u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3392⟩,⟨⟨Z922,Z4606,Z922,Z922⟩,⟨Z1900,Z7000,Z1900,Z1900⟩,⟨Z2672,(R (R Z7433 u21 21) u85 85),Z2672,Z2672⟩,Z3649⟩,⟨⟨Z1309,Z5072,Z1309,Z1309⟩,⟨(R u112 Z2058 112),Z7141,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2962,(R (R (R Z7575 u21 21) u83 83) u85 85),Z2962,Z2962⟩,Z3861⟩⟩,⟨⟨⟨(R u68 Z385 68),Z4186,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R u96 Z1546 96),Z5634,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2255 48),Z7287,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u54 Z3175 54),(R Z7697 u89 89),(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨Z692,Z4426,Z692,Z692⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z6466 u21 21) u85 85),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2430 112),(R Z7366 u75 75),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3451⟩,⟨⟨(R u68 Z1034 68),Z4670,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨Z1957,(R Z7060 u75 75),Z1957,Z1957⟩,⟨(R u113 Z2724 113),(R Z7491 u83 83),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3703⟩,⟨⟨(R Z1357 u89 89),Z5142,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7177 u75 75) u89 89),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2999,(R Z7598 u83 83),Z2999,Z2999⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z4026,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u32 Z1418 32),Z5211,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2165,Z7208,Z2165,Z2165⟩,⟨Z3056,(R Z7628 u83 83),Z3056,Z3056⟩⟩,⟨⟨Z501,Z4250,Z501,Z501⟩,⟨(R u32 Z1581 32),(R Z6106 u75 75),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2311,(R Z7312 u75 75),Z2311,Z2311⟩,⟨Z3251,Z7753,Z3251,Z3251⟩⟩,⟨⟨Z745,Z4502,Z745,Z745⟩,⟨(R Z1840 u4 4),Z6899,(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R u112 Z2481 112),(R Z7394 u75 75),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3536⟩,⟨⟨(R Z1198 u85 85),Z4854,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2013,(R (R Z7096 u83 83) u89 89),Z2013,Z2013⟩,⟨(R Z2810 u51 51),(R Z7520 u89 89),(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3771⟩⟩,⟨⟨⟨Z293,Z4086,Z293,Z293⟩,⟨(R u96 Z1456 96),Z5264,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2204,(R (R (R Z7227 u21 21) u85 85) u89 89),Z2204,Z2204⟩,⟨Z3101,(R (R Z7649 u21 21) u85 85),Z3101,Z3101⟩⟩,⟨⟨(R Z586 u4 4),Z4314,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u32 Z1631 32),Z6205,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R Z2342 u110 110),(R (R Z7331 u75 75) u83 83),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7837,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4558,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u68 Z1863 68),(R Z6961 u83 83),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u113 Z2558 113),(R Z7420 u83 83),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3614⟩,⟨⟨(R u96 Z1236 96),Z5060,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2029,(R (R Z7116 u21 21) u85 85),Z2029,Z2029⟩,⟨Z2865,Z7553,Z2865,Z2865⟩,Z3831⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4146,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5450,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R Z2237 u75 75),Z7254,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3139,(R (R Z7674 u21 21) u85 85),Z3139,Z3139⟩⟩,⟨⟨Z660,Z4378,Z660,Z660⟩,⟨(R u96 Z1655 96),(R Z6290 u75 75),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2402 48),(R (R Z7350 u75 75) u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3397⟩,⟨⟨(R Z934 u66 66),Z4622,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R Z1922 u69 69),(R Z7037 u75 75),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R Z2676 u115 115),(R Z7442 u89 89),(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3661⟩,⟨⟨Z1315,Z5097,Z1315,Z1315⟩,⟨(R u112 Z2067 112),Z7151,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2983,(R (R Z7579 u83 83) u89 89),Z2983,Z2983⟩,Z3866⟩⟩,⟨⟨⟨(R u68 Z392 68),Z4198,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R u96 Z1556 96),Z5662,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2269 112),Z7291,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R (R Z3205 u110 110) u118 118),(R Z7702 u89 89),(R (R Z3205 u110 110) u118 118),(R (R Z3205 u110 110) u118 118)⟩⟩,⟨⟨Z697,Z4442,Z697,Z697⟩,⟨(R Z1761 u66 66),(R Z6497 u89 89),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u112 Z2434 112),(R Z7370 u75 75),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3456⟩,⟨⟨(R u54 Z1114 54),Z4686,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z7065 u75 75),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u54 Z2744 54),(R Z7497 u83 83),(R u54 Z2744 54),(R u54 Z2744 54)⟩,Z3710⟩,⟨⟨Z1362,Z5146,Z1362,Z1362⟩,⟨(R Z2130 u121 121),(R Z7181 u75 75),(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z3018,(R Z7604 u83 83),Z3018,Z3018⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3982,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1376,Z5163,Z1376,Z1376⟩,⟨Z2141,(R Z7187 u75 75),Z2141,Z2141⟩,⟨Z3031,(R Z7611 u83 83),Z3031,Z3031⟩⟩,⟨⟨(R u65 Z450 65),Z4214,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1561 96),Z5738,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2280 112),(R Z7299 u75 75),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3211,(R Z7716 u89 89),Z3211,Z3211⟩⟩,⟨⟨(R Z719 u110 110),Z4462,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u3 Z1774 3),Z6585,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u48 Z2457 48),(R Z7376 u75 75),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3465⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z4706,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z1989,(R (R Z7070 u21 21) u85 85),Z1989,Z1989⟩,⟨(R u54 (R Z2755 u50 50) 54),(R (R Z7503 u21 21) u85 85),(R u54 (R Z2755 u50 50) 54),(R u54 (R Z2755 u50 50) 54)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z4046,(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,⟨(R u32 Z1426 32),Z5236,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2176,(R (R (R Z7215 u21 21) u83 83) u85 85),Z2176,Z2176⟩,⟨Z3081,(R (R (R Z7634 u21 21) u85 85) u89 89),Z3081,Z3081⟩⟩,⟨⟨(R Z510 u66 66),Z4270,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u96 Z1602 96),(R Z6127 u89 89),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2319,(R Z7318 u75 75),Z2319,Z2319⟩,⟨Z3256,Z7781,Z3256,Z3256⟩⟩,⟨⟨Z765,Z4522,Z765,Z765⟩,⟨(R u68 Z1848 68),(R Z6906 u89 89),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u113 Z2507 113),Z7403,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3559⟩,⟨⟨(R u32 Z1209 32),Z4926,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2018,(R Z7103 u83 83),Z2018,Z2018⟩,⟨Z2822,Z7535,Z2822,Z2822⟩,Z3810⟩⟩,⟨⟨⟨Z300,Z4106,Z300,Z300⟩,⟨Z1476,Z5280,Z1476,Z1476⟩,⟨Z2211,(R (R Z7234 u21 21) u85 85),Z2211,Z2211⟩,⟨Z3109,(R (R Z7659 u21 21) u85 85),Z3109,Z3109⟩⟩,⟨⟨(R u68 Z606 68),Z4334,(R u68 Z606 68),(R u68 Z606 68)⟩,⟨(R u96 Z1644 96),Z6230,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2349 48),(R (R (R Z7336 u21 21) u75 75) u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3328⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4578,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1879,(R (R Z6973 u21 21) u85 85),Z1879,Z1879⟩,⟨Z2648,(R (R Z7425 u21 21) u85 85),Z2648,Z2648⟩,Z3619⟩,⟨⟨(R u96 Z1245 96),Z5065,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2039 48),(R Z7124 u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2888 u118 118),(R (R (R (R Z7567 u21 21) u83 83) u85 85) u89 89),(R Z2888 u118 118),(R Z2888 u118 118)⟩,Z3849⟩⟩,⟨⟨⟨(R Z375 u4 4),Z4162,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨(R u32 Z1523 32),Z5501,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2242,Z7263,Z2242,Z2242⟩,⟨(R Z3154 u121 121),(R (R Z7684 u21 21) u85 85),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4398,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z6401 u21 21) u83 83) u85 85),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2407 48),(R Z7355 u75 75),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3420⟩,⟨⟨Z993,Z4642,Z993,Z993⟩,⟨(R u54 Z1930 54),Z7049,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u54 (R u49 Z2686 49) 54),Z7453,(R u54 (R u49 Z2686 49) 54),(R u54 (R u49 Z2686 49) 54)⟩,Z3680⟩,⟨⟨Z1330,Z5116,Z1330,Z1330⟩,⟨(R u112 Z2076 112),Z7160,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2990,(R (R Z7586 u83 83) u89 89),Z2990,Z2990⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3998,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨Z1385,Z5178,Z1385,Z1385⟩,⟨Z2151,Z7198,Z2151,Z2151⟩,⟨(R (R Z3046 u115 115) u121 121),(R Z7616 u83 83),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨Z472,Z4228,Z472,Z472⟩,⟨(R u32 Z1574 32),Z5746,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2287 112),(R Z7304 u75 75),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3233,(R Z7727 u89 89),Z3233,Z3233⟩⟩,⟨⟨Z724,Z4478,Z724,Z724⟩,⟨(R Z1812 u115 115),Z6641,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2466 48),(R Z7381 u75 75),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3493⟩,⟨⟨(R Z1172 u21 21),Z4722,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z2001,(R Z7084 u89 89),Z2001,Z2001⟩,⟨Z2787,(R (R Z7509 u21 21) u85 85),Z2787,Z2787⟩,Z3761⟩⟩,⟨⟨⟨Z263,Z4062,Z263,Z263⟩,⟨(R u96 Z1440 96),Z5253,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2183 u110 110),(R Z7219 u83 83),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3088,(R (R (R Z7639 u21 21) u85 85) u89 89),Z3088,Z3088⟩⟩,⟨⟨Z519,Z4286,Z519,Z519⟩,⟨(R u96 Z1606 96),Z6162,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2335,(R (R Z7323 u75 75) u83 83),Z2335,Z2335⟩,⟨Z3262,Z7792,Z3262,Z3262⟩⟩,⟨⟨(R Z773 u75 75),Z4536,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u68 Z1853 68),(R Z6925 u75 75),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u113 Z2520 113),(R (R (R Z7411 u21 21) u83 83) u85 85),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3564⟩,⟨⟨(R u32 Z1216 32),Z4985,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2022,(R (R Z7108 u21 21) u85 85),Z2022,Z2022⟩,⟨Z2833,Z7542,Z2833,Z2833⟩,Z3821⟩⟩,⟨⟨⟨Z320,Z4122,Z320,Z320⟩,⟨Z1489,Z5303,Z1489,Z1489⟩,⟨Z2218,(R Z7238 u89 89),Z2218,Z2218⟩,⟨(R Z3126 u57 57),(R (R Z7664 u21 21) u85 85),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z621,Z4350,Z621,Z621⟩,⟨(R u96 Z1648 96),(R (R (R Z6246 u21 21) u75 75) u85 85),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2359 48),(R (R (R Z7341 u21 21) u75 75) u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3337⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4594,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z6989 u89 89),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2665,(R (R Z7430 u21 21) u85 85),Z2665,Z2665⟩,Z3637⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5069,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2047 48),Z7133,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2946,(R (R (R Z7571 u21 21) u83 83) u85 85),Z2946,Z2946⟩,Z3858⟩⟩,⟨⟨⟨(R u68 Z380 68),Z4174,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u32 Z1533 32),Z5583,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2249 48),Z7277,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u54 Z3163 54),(R Z7688 u89 89),(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨Z678,Z4414,Z678,Z678⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z6405 u83 83) u89 89),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2411 48),(R Z7362 u75 75),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3436⟩,⟨⟨(R Z1014 u4 4),Z4658,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u54 Z1943 54),(R (R (R Z7056 u21 21) u75 75) u85 85),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u49 Z2698 49),Z7465,(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3688⟩,⟨⟨Z1353,Z5139,Z1353,Z1353⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7174 u75 75),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R Z2995 u121 121),(R Z7594 u83 83),(R Z2995 u121 121),(R Z2995 u121 121)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),Z4014,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R (R (R Z1412 u75 75) u83 83) u89 89),Z5186,(R (R (R Z1412 u75 75) u83 83) u89 89),(R (R (R Z1412 u75 75) u83 83) u89 89)⟩,⟨Z2159,Z7205,Z2159,Z2159⟩,⟨Z3052,(R Z7621 u83 83),Z3052,Z3052⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4238,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1578 32),Z5951,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2305,(R (R (R Z7308 u21 21) u75 75) u85 85),Z2305,Z2305⟩,⟨Z3248,Z7734,Z3248,Z3248⟩⟩,⟨⟨Z738,Z4490,Z738,Z738⟩,⟨Z1818,Z6710,Z1818,Z1818⟩,⟨(R u112 Z2474 112),(R Z7386 u75 75),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3512⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z4763,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2007,Z7091,Z2007,Z2007⟩,⟨Z2797,(R Z7515 u89 89),Z2797,Z2797⟩,Z3765⟩⟩,⟨⟨⟨Z287,Z4078,Z287,Z287⟩,⟨(R u96 Z1450 96),Z5261,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2188 u110 110),(R Z7224 u83 83),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3098,(R (R Z7644 u21 21) u85 85),Z3098,Z3098⟩⟩,⟨⟨Z531,Z4302,Z531,Z531⟩,⟨(R u32 Z1627 32),(R Z6190 u89 89),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2339,(R (R Z7328 u75 75) u83 83),Z2339,Z2339⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7806,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4550,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1858,Z6956,Z1858,Z1858⟩,⟨(R u113 Z2552 113),(R Z7416 u83 83),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3591⟩,⟨⟨(R u96 Z1229 96),Z5057,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2026,(R (R Z7112 u21 21) u85 85),Z2026,Z2026⟩,⟨(R Z2839 u115 115),Z7549,(R Z2839 u115 115),(R Z2839 u115 115)⟩,Z3828⟩⟩,⟨⟨⟨Z346,Z4134,Z346,Z346⟩,⟨(R (R Z1513 u85 85) u89 89),Z5368,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2229,(R Z7245 u89 89),Z2229,Z2229⟩,⟨Z3133,(R (R Z7670 u21 21) u85 85),Z3133,Z3133⟩⟩,⟨⟨Z647,Z4366,Z647,Z647⟩,⟨(R u96 Z1652 96),(R Z6272 u75 75),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2363 48),(R (R Z7346 u75 75) u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3393⟩,⟨⟨Z927,Z4610,Z927,Z927⟩,⟨Z1911,Z7025,Z1911,Z1911⟩,⟨Z2673,(R Z7435 u89 89),Z2673,Z2673⟩,Z3654⟩,⟨⟨Z1312,Z5077,Z1312,Z1312⟩,⟨(R u112 Z2061 112),Z7143,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2965,(R (R (R Z7576 u21 21) u83 83) u85 85),Z2965,Z2965⟩,Z3862⟩⟩,⟨⟨⟨(R u68 Z386 68),Z4190,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R u96 Z1547 96),Z5636,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2259 48),Z7288,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u54 Z3176 54),(R Z7698 u89 89),(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨Z693,Z4430,Z693,Z693⟩,⟨Z1749,(R (R Z6470 u21 21) u85 85),Z1749,Z1749⟩,⟨(R u112 Z2431 112),(R Z7367 u75 75),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3452⟩,⟨⟨(R u68 Z1035 68),Z4674,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z1963,(R Z7061 u75 75),Z1963,Z1963⟩,⟨(R u54 Z2736 54),(R Z7493 u83 83),(R u54 Z2736 54),(R u54 Z2736 54)⟩,Z3704⟩,⟨⟨(R Z1358 u89 89),Z5143,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2110,(R Z7178 u75 75),Z2110,Z2110⟩,⟨Z3005,(R Z7601 u83 83),Z3005,Z3005⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z4030,(R u68 (R (R Z188 u66 66) u67 67) 68),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨(R u32 Z1419 32),Z5217,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2166,Z7211,Z2166,Z2166⟩,⟨Z3075,(R Z7629 u83 83),Z3075,Z3075⟩⟩,⟨⟨Z504,Z4254,Z504,Z504⟩,⟨(R u32 Z1582 32),Z6115,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2312,(R Z7313 u75 75),Z2312,Z2312⟩,⟨Z3252,Z7769,Z3252,Z3252⟩⟩,⟨⟨Z747,Z4506,Z747,Z747⟩,⟨(R Z1843 u4 4),(R Z6901 u75 75),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u112 Z2483 112),(R Z7395 u75 75),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3540⟩,⟨⟨(R (R Z1200 u83 83) u85 85),Z4904,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2014,(R Z7097 u83 83),Z2014,Z2014⟩,⟨Z2815,(R Z7521 u89 89),Z2815,Z2815⟩,Z3773⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4090,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1457 96),Z5265,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2205,(R (R Z7228 u21 21) u85 85),Z2205,Z2205⟩,⟨Z3103,(R (R Z7652 u21 21) u85 85),Z3103,Z3103⟩⟩,⟨⟨Z588,Z4318,Z588,Z588⟩,⟨(R u32 Z1633 32),Z6218,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R Z2343 u110 110),(R (R (R (R Z7332 u21 21) u75 75) u85 85) u89 89),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7838,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4562,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u68 Z1864 68),(R Z6963 u83 83),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2628,(R Z7421 u83 83),Z2628,Z2628⟩,Z3615⟩,⟨⟨(R u96 Z1238 96),Z5061,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2030,(R (R Z7117 u21 21) u85 85),Z2030,Z2030⟩,⟨Z2872,Z7555,Z2872,Z2872⟩,Z3832⟩⟩,⟨⟨⟨(R Z351 u67 67),Z4148,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1519,Z5459,Z1519,Z1519⟩,⟨(R Z2238 u75 75),Z7255,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3141,(R (R Z7676 u21 21) u85 85),Z3141,Z3141⟩⟩,⟨⟨(R Z665 u69 69),Z4382,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1656 96),(R (R Z6302 u21 21) u85 85),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2403 48),(R (R Z7351 u75 75) u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3399⟩,⟨⟨Z941,Z4626,Z941,Z941⟩,⟨(R Z1923 u69 69),Z7039,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R Z2677 u115 115),(R Z7443 u89 89),(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3665⟩,⟨⟨Z1316,Z5100,Z1316,Z1316⟩,⟨(R u112 Z2070 112),Z7154,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2984,(R (R Z7580 u83 83) u89 89),Z2984,Z2984⟩,Z3868⟩⟩,⟨⟨⟨(R u68 Z398 68),Z4202,(R u68 Z398 68),(R u68 Z398 68)⟩,⟨(R u96 Z1557 96),Z5712,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2273 112),(R Z7293 u75 75),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3206 u118 118),(R Z7703 u89 89),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z702,Z4446,Z702,Z702⟩,⟨(R Z1762 u66 66),(R Z6499 u89 89),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u112 Z2435 112),(R Z7371 u75 75),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3458⟩,⟨⟨(R Z1142 u85 85),Z4690,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z7066 u75 75),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u54 Z2748 54),(R Z7498 u83 83),(R u54 Z2748 54),(R u54 Z2748 54)⟩,Z3716⟩,⟨⟨Z1369,Z5147,Z1369,Z1369⟩,⟨(R Z2133 u121 121),(R Z7182 u75 75),(R Z2133 u121 121),(R Z2133 u121 121)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7605 u83 83),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3986,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1378,Z5167,Z1378,Z1378⟩,⟨Z2144,Z7188,Z2144,Z2144⟩,⟨Z3032,(R Z7612 u83 83),Z3032,Z3032⟩⟩,⟨⟨(R (R Z455 u75 75) u89 89),Z4218,(R (R Z455 u75 75) u89 89),(R (R Z455 u75 75) u89 89)⟩,⟨Z1570,Z5743,Z1570,Z1570⟩,⟨(R u112 Z2281 112),(R Z7300 u75 75),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3222,(R Z7719 u89 89),Z3222,Z3222⟩⟩,⟨⟨(R Z720 u110 110),Z4466,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u3 Z1783 3),Z6598,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u48 Z2458 48),(R Z7377 u75 75),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3467⟩,⟨⟨(R Z1147 u118 118),Z4710,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1990,Z7078,Z1990,Z1990⟩,⟨(R u54 (R Z2756 u50 50) 54),(R (R Z7504 u21 21) u85 85),(R u54 (R Z2756 u50 50) 54),(R u54 (R Z2756 u50 50) 54)⟩,Z3758⟩⟩,⟨⟨⟨Z247,Z4050,Z247,Z247⟩,⟨(R u32 Z1430 32),Z5241,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2177,(R (R Z7216 u83 83) u89 89),Z2177,Z2177⟩,⟨Z3082,(R (R (R Z7635 u21 21) u85 85) u89 89),Z3082,Z3082⟩⟩,⟨⟨(R Z511 u66 66),Z4274,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u96 Z1603 96),Z6154,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2332,(R (R (R (R Z7320 u21 21) u75 75) u83 83) u85 85),Z2332,Z2332⟩,⟨Z3258,Z7783,Z3258,Z3258⟩⟩,⟨⟨Z766,Z4526,Z766,Z766⟩,⟨Z1850,Z6913,Z1850,Z1850⟩,⟨(R u113 Z2509 113),Z7404,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3560⟩,⟨⟨(R u32 Z1210 32),Z4932,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2019,(R Z7104 u83 83),Z2019,Z2019⟩,⟨Z2823,Z7536,Z2823,Z2823⟩,Z3811⟩⟩,⟨⟨⟨Z308,Z4110,Z308,Z308⟩,⟨Z1482,Z5287,Z1482,Z1482⟩,⟨Z2212,(R (R Z7235 u21 21) u85 85),Z2212,Z2212⟩,⟨Z3113,(R (R Z7660 u21 21) u85 85),Z3113,Z3113⟩⟩,⟨⟨(R u68 Z611 68),Z4338,(R u68 Z611 68),(R u68 Z611 68)⟩,⟨(R u96 Z1645 96),(R Z6238 u75 75),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2350 48),(R (R (R Z7337 u21 21) u75 75) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3331⟩,⟨⟨Z883,Z4582,Z883,Z883⟩,⟨(R Z1892 u33 33),(R (R Z6974 u21 21) u85 85),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7426 u21 21) u85 85),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3620⟩,⟨⟨(R u96 Z1247 96),Z5066,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2041 48),(R Z7125 u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2890 u118 118),(R (R (R Z7568 u21 21) u83 83) u85 85),(R Z2890 u118 118),(R Z2890 u118 118)⟩,Z3852⟩⟩,⟨⟨⟨Z377,Z4166,Z377,Z377⟩,⟨(R u32 Z1530 32),Z5537,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2243 48),Z7268,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3156 u121 121),(R (R Z7685 u21 21) u85 85),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z671,Z4402,Z671,Z671⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z6402 u21 21) u83 83) u85 85),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2408 48),(R Z7356 u75 75),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3432⟩,⟨⟨Z1002,Z4646,Z1002,Z1002⟩,⟨Z1931,Z7050,Z1931,Z1931⟩,⟨(R u54 (R u49 Z2687 49) 54),Z7454,(R u54 (R u49 Z2687 49) 54),(R u54 (R u49 Z2687 49) 54)⟩,Z3682⟩,⟨⟨Z1333,Z5122,Z1333,Z1333⟩,⟨Z2079,Z7167,Z2079,Z2079⟩,⟨Z2991,(R (R Z7587 u83 83) u89 89),Z2991,Z2991⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z4002,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨(R (R (R Z1407 u75 75) u83 83) u89 89),Z5183,(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R (R Z1407 u75 75) u83 83) u89 89)⟩,⟨Z2152,(R Z7202 u83 83),Z2152,Z2152⟩,⟨(R (R Z3047 u115 115) u121 121),(R Z7617 u83 83),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z475,Z4230,Z475,Z475⟩,⟨(R u32 Z1575 32),Z5800,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2292,(R Z7305 u75 75),Z2292,Z2292⟩,⟨Z3234,(R Z7728 u89 89),Z3234,Z3234⟩⟩,⟨⟨Z735,Z4482,Z735,Z735⟩,⟨(R (R Z1814 u67 67) u115 115),Z6665,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2467 48),(R Z7382 u75 75),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3495⟩,⟨⟨Z1173,Z4726,Z1173,Z1173⟩,⟨Z2002,Z7087,Z2002,Z2002⟩,⟨Z2791,(R (R Z7510 u21 21) u85 85),Z2791,Z2791⟩,Z3762⟩⟩,⟨⟨⟨Z267,Z4066,Z267,Z267⟩,⟨(R u96 Z1444 96),Z5258,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2184 u110 110),(R Z7220 u83 83),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨Z3092,(R (R (R Z7640 u21 21) u85 85) u89 89),Z3092,Z3092⟩⟩,⟨⟨(R u3 Z520 3),Z4290,(R u3 Z520 3),(R u3 Z520 3)⟩,⟨(R u96 Z1607 96),Z6166,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2336,(R (R Z7324 u75 75) u83 83),Z2336,Z2336⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7794,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z774,Z4538,Z774,Z774⟩,⟨(R u68 Z1854 68),(R Z6930 u75 75),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R (R (R u113 Z2521 113) u115 115) u121 121),(R (R Z7412 u83 83) u89 89),(R (R (R u113 Z2521 113) u115 115) u121 121),(R (R (R u113 Z2521 113) u115 115) u121 121)⟩,Z3566⟩,⟨⟨(R u32 Z1218 32),Z4996,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2023,(R (R Z7109 u21 21) u85 85),Z2023,Z2023⟩,⟨(R Z2834 u115 115),Z7543,(R Z2834 u115 115),(R Z2834 u115 115)⟩,Z3823⟩⟩,⟨⟨⟨Z334,Z4124,Z334,Z334⟩,⟨(R Z1490 u21 21),Z5304,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2223,(R Z7239 u89 89),Z2223,Z2223⟩,⟨(R Z3127 u57 57),(R (R Z7665 u21 21) u85 85),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z622,Z4354,Z622,Z622⟩,⟨(R u96 Z1649 96),(R (R (R Z6248 u21 21) u75 75) u85 85),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2360 48),(R (R (R Z7342 u21 21) u75 75) u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3339⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4598,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z6990 u89 89),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2668,(R (R Z7431 u21 21) u85 85),Z2668,Z2668⟩,Z3639⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5070,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2048 48),Z7138,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2958,(R (R (R Z7572 u21 21) u83 83) u85 85),Z2958,Z2958⟩,Z3859⟩⟩,⟨⟨⟨Z382,Z4178,Z382,Z382⟩,⟨(R u32 Z1534 32),Z5592,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2253 48),Z7280,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3165,(R Z7694 u89 89),Z3165,Z3165⟩⟩,⟨⟨Z679,Z4418,Z679,Z679⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6414 u83 83),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2428 112),(R Z7363 u75 75),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3437⟩,⟨⟨(R Z1015 u4 4),Z4662,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1951,(R (R Z7057 u75 75) u89 89),Z1951,Z1951⟩,⟨(R u113 Z2718 113),(R (R (R Z7489 u21 21) u83 83) u85 85),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3697⟩,⟨⟨(R Z1354 u89 89),Z5140,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7175 u75 75) u83 83),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z2996 u121 121),(R Z7595 u83 83),(R Z2996 u121 121),(R Z2996 u121 121)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z4018,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z1413,Z5197,Z1413,Z1413⟩,⟨Z2162,Z7206,Z2162,Z2162⟩,⟨Z3054,(R Z7622 u83 83),Z3054,Z3054⟩⟩,⟨⟨Z497,Z4242,Z497,Z497⟩,⟨(R u32 Z1579 32),(R Z6039 u75 75),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2308,(R (R Z7309 u75 75) u89 89),Z2308,Z2308⟩,⟨Z3249,Z7741,Z3249,Z3249⟩⟩,⟨⟨Z739,Z4494,Z739,Z739⟩,⟨Z1821,(R (R Z6889 u21 21) u85 85),Z1821,Z1821⟩,⟨(R u112 Z2475 112),(R Z7392 u75 75),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3514⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z4773,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2009,Z7092,Z2009,Z2009⟩,⟨Z2807,(R Z7516 u89 89),Z2807,Z2807⟩,Z3767⟩⟩,⟨⟨⟨Z288,Z4080,Z288,Z288⟩,⟨(R u96 Z1451 96),Z5262,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2189,(R Z7225 u83 83),Z2189,Z2189⟩,⟨Z3099,(R (R Z7645 u21 21) u85 85),Z3099,Z3099⟩⟩,⟨⟨(R u3 Z532 3),Z4306,(R u3 Z532 3),(R u3 Z532 3)⟩,⟨(R u32 Z1628 32),Z6193,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2340,(R (R Z7329 u75 75) u83 83),Z2340,Z2340⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7828,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4554,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u68 Z1859 68),Z6957,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u113 Z2556 113),(R Z7417 u83 83),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3595⟩,⟨⟨(R u96 Z1232 96),Z5058,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2027,(R (R Z7114 u21 21) u85 85),Z2027,Z2027⟩,⟨Z2840,Z7550,Z2840,Z2840⟩,Z3829⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4138,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5432,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2232,(R Z7246 u89 89),Z2232,Z2232⟩,⟨Z3134,(R (R Z7671 u21 21) u85 85),Z3134,Z3134⟩⟩,⟨⟨Z648,Z4370,Z648,Z648⟩,⟨(R u96 Z1653 96),(R Z6278 u75 75),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2364 48),(R (R Z7347 u75 75) u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3394⟩,⟨⟨(R Z932 u66 66),Z4614,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R Z1919 u69 69),Z7032,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2674,(R Z7437 u89 89),Z2674,Z2674⟩,Z3656⟩,⟨⟨Z1313,Z5083,Z1313,Z1313⟩,⟨(R u112 Z2064 112),Z7146,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R (R Z7577 u21 21) u83 83) u85 85),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3863⟩⟩,⟨⟨⟨Z389,Z4194,Z389,Z389⟩,⟨(R u96 Z1548 96),Z5647,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2260 48),Z7289,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3181,(R Z7699 u89 89),Z3181,Z3181⟩⟩,⟨⟨Z694,Z4434,Z694,Z694⟩,⟨Z1759,(R (R Z6478 u21 21) u85 85),Z1759,Z1759⟩,⟨(R u112 Z2432 112),(R Z7368 u75 75),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3454⟩,⟨⟨(R Z1037 u83 83),Z4678,(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z7062 u75 75),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u54 Z2742 54),(R Z7494 u83 83),(R u54 Z2742 54),(R u54 Z2742 54)⟩,Z3706⟩,⟨⟨Z1359,Z5144,Z1359,Z1359⟩,⟨Z2113,(R Z7179 u75 75),Z2113,Z2113⟩,⟨Z3006,(R Z7602 u83 83),Z3006,Z3006⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z4034,(R u68 (R (R Z189 u66 66) u67 67) 68),(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨(R u32 Z1420 32),Z5224,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2170,Z7212,Z2170,Z2170⟩,⟨Z3077,(R Z7630 u83 83),Z3077,Z3077⟩⟩,⟨⟨(R Z506 u66 66),Z4258,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u96 Z1599 96),(R Z6118 u83 83),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2313,(R Z7314 u75 75),Z2313,Z2313⟩,⟨Z3253,Z7770,Z3253,Z3253⟩⟩,⟨⟨Z748,Z4510,Z748,Z748⟩,⟨(R Z1844 u4 4),Z6903,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u112 Z2485 112),(R Z7397 u75 75),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3553⟩,⟨⟨Z1201,Z4910,Z1201,Z1201⟩,⟨Z2015,(R Z7098 u83 83),Z2015,Z2015⟩,⟨Z2816,Z7524,Z2816,Z2816⟩,Z3774⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4094,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1458 96),Z5266,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2208,(R (R Z7229 u21 21) u85 85),Z2208,Z2208⟩,⟨Z3104,(R (R Z7653 u21 21) u85 85),Z3104,Z3104⟩⟩,⟨⟨(R Z590 u4 4),Z4322,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u32 Z1636 32),Z6221,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R Z2344 u110 110),(R (R (R Z7333 u21 21) u75 75) u85 85),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3318⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4566,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1865,(R Z6969 u83 83),Z1865,Z1865⟩,⟨Z2645,(R Z7422 u83 83),Z2645,Z2645⟩,Z3616⟩,⟨⟨(R u96 Z1241 96),Z5062,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2032 48),(R Z7119 u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2876,Z7561,Z2876,Z2876⟩,Z3842⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4150,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1520 32),Z5490,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2239 u75 75),Z7256,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3147,(R (R Z7677 u21 21) u85 85),Z3147,Z3147⟩⟩,⟨⟨(R Z666 u69 69),Z4386,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1658 96),Z6318,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2404 48),(R (R Z7352 u75 75) u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3412⟩,⟨⟨(R u3 Z953 3),Z4630,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨Z1924,(R Z7040 u83 83),Z1924,Z1924⟩,⟨(R Z2678 u115 115),Z7445,(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3666⟩,⟨⟨Z1317,Z5103,Z1317,Z1317⟩,⟨(R u112 Z2071 112),Z7156,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2985,(R (R Z7581 u83 83) u89 89),Z2985,Z2985⟩,Z3869⟩⟩,⟨⟨⟨Z403,Z4206,Z403,Z403⟩,⟨(R u96 Z1558 96),Z5720,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2274 112),(R (R Z7294 u75 75) u83 83),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3207 u110 110),(R Z7706 u89 89),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z703,Z4450,Z703,Z703⟩,⟨(R Z1763 u66 66),(R Z6525 u89 89),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u112 Z2436 112),(R Z7373 u75 75),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3460⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z4694,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z7067 u75 75),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u54 Z2749 54),(R Z7499 u83 83),(R u54 Z2749 54),(R u54 Z2749 54)⟩,Z3719⟩,⟨⟨Z1371,Z5152,Z1371,Z1371⟩,⟨(R Z2134 u121 121),(R Z7184 u75 75),(R Z2134 u121 121),(R Z2134 u121 121)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7606 u83 83),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z3990,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨Z1380,Z5173,Z1380,Z1380⟩,⟨Z2145,(R Z7189 u83 83),Z2145,Z2145⟩,⟨Z3035,(R Z7614 u83 83),Z3035,Z3035⟩⟩,⟨⟨Z459,Z4222,Z459,Z459⟩,⟨Z1572,Z5744,Z1572,Z1572⟩,⟨(R u112 Z2285 112),(R Z7301 u75 75),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3223,(R Z7720 u89 89),Z3223,Z3223⟩⟩,⟨⟨(R Z721 u110 110),Z4470,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6602,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2461 48),(R Z7379 u75 75),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3488⟩,⟨⟨Z1148,Z4714,Z1148,Z1148⟩,⟨Z1993,(R Z7082 u83 83),Z1993,Z1993⟩,⟨(R u54 (R Z2757 u50 50) 54),(R (R Z7506 u21 21) u85 85),(R u54 (R Z2757 u50 50) 54),(R u54 (R Z2757 u50 50) 54)⟩,Z3759⟩⟩,⟨⟨⟨Z261,Z4054,Z261,Z261⟩,⟨(R u32 Z1431 32),Z5242,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2178,(R Z7217 u83 83),Z2178,Z2178⟩,⟨Z3086,(R (R (R Z7636 u21 21) u85 85) u89 89),Z3086,Z3086⟩⟩,⟨⟨(R u3 Z517 3),Z4278,(R u3 Z517 3),(R u3 Z517 3)⟩,⟨(R u96 Z1604 96),Z6158,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2333,(R (R (R Z7321 u75 75) u83 83) u89 89),Z2333,Z2333⟩,⟨Z3260,Z7785,Z3260,Z3260⟩⟩,⟨⟨(R Z771 u75 75),Z4530,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u68 Z1851 68),Z6914,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u113 Z2510 113),Z7407,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3561⟩,⟨⟨(R u32 Z1212 32),Z4962,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2020,(R Z7105 u83 83),Z2020,Z2020⟩,⟨Z2827,Z7537,Z2827,Z2827⟩,Z3813⟩⟩,⟨⟨⟨Z309,Z4114,Z309,Z309⟩,⟨Z1485,Z5293,Z1485,Z1485⟩,⟨Z2214,(R (R Z7236 u21 21) u85 85),Z2214,Z2214⟩,⟨Z3115,(R (R Z7661 u21 21) u85 85),Z3115,Z3115⟩⟩,⟨⟨(R Z614 u75 75),Z4342,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1646 96),(R (R Z6242 u75 75) u83 83),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2351 48),(R (R (R Z7339 u21 21) u75 75) u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3333⟩,⟨⟨Z894,Z4586,Z894,Z894⟩,⟨(R (R Z1893 u5 5) u33 33),(R (R Z6978 u21 21) u85 85),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7427 u21 21) u85 85),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3632⟩,⟨⟨Z1255,Z5067,Z1255,Z1255⟩,⟨(R u48 Z2044 48),(R Z7126 u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2891,(R (R (R Z7569 u21 21) u83 83) u85 85),Z2891,Z2891⟩,Z3854⟩⟩,⟨⟨⟨(R Z378 u4 4),Z4170,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u32 Z1531 32),Z5540,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2247 48),Z7274,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3157 u121 121),(R (R Z7686 u21 21) u85 85),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z676,Z4406,Z676,Z676⟩,⟨Z1712,(R (R (R Z6403 u21 21) u83 83) u85 85),Z1712,Z1712⟩,⟨(R u48 Z2409 48),(R Z7359 u75 75),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3433⟩,⟨⟨Z1004,Z4650,Z1004,Z1004⟩,⟨Z1933,(R Z7054 u75 75),Z1933,Z1933⟩,⟨(R u49 Z2692 49),Z7460,(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3683⟩,⟨⟨Z1349,Z5127,Z1349,Z1349⟩,⟨Z2083,Z7168,Z2083,Z2083⟩,⟨(R Z2993 u121 121),(R Z7589 u83 83),(R Z2993 u121 121),(R Z2993 u121 121)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z4006,(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨(R (R Z1408 u83 83) u89 89),Z5184,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2155,(R (R Z7203 u21 21) u85 85),Z2155,Z2155⟩,⟨(R (R Z3049 u115 115) u121 121),(R Z7619 u83 83),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨Z478,Z4234,Z478,Z478⟩,⟨(R u32 Z1576 32),Z5883,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2295,(R Z7306 u75 75),Z2295,Z2295⟩,⟨Z3235,(R Z7730 u89 89),Z3235,Z3235⟩⟩,⟨⟨Z736,Z4484,Z736,Z736⟩,⟨(R (R Z1815 u67 67) u115 115),Z6670,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2471 48),(R Z7384 u75 75),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3496⟩,⟨⟨Z1184,Z4751,Z1184,Z1184⟩,⟨Z2004,Z7088,Z2004,Z2004⟩,⟨Z2795,(R (R Z7511 u21 21) u85 85),Z2795,Z2795⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z4070,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u96 Z1445 96),Z5259,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2185 u110 110),(R Z7221 u83 83),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3093,(R (R (R Z7641 u21 21) u85 85) u89 89),Z3093,Z3093⟩⟩,⟨⟨Z522,Z4294,Z522,Z522⟩,⟨(R u96 Z1608 96),Z6178,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2337,(R (R Z7325 u75 75) u83 83),Z2337,Z2337⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7799,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z775 u75 75),Z4542,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1856,(R (R Z6934 u21 21) u85 85),Z1856,Z1856⟩,⟨(R u113 Z2550 113),(R Z7413 u83 83),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3572⟩,⟨⟨(R u32 Z1219 32),Z5007,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2024,(R (R Z7110 u21 21) u85 85),Z2024,Z2024⟩,⟨(R Z2835 u115 115),Z7545,(R Z2835 u115 115),(R Z2835 u115 115)⟩,Z3826⟩⟩,⟨⟨⟨Z335,Z4126,Z335,Z335⟩,⟨Z1502,Z5305,Z1502,Z1502⟩,⟨Z2226,(R Z7241 u89 89),Z2226,Z2226⟩,⟨(R Z3130 u57 57),(R (R Z7666 u21 21) u85 85),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z628,Z4358,Z628,Z628⟩,⟨(R u96 Z1650 96),(R Z6258 u75 75),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2361 48),(R (R Z7344 u75 75) u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3380⟩,⟨⟨Z920,Z4602,Z920,Z920⟩,⟨Z1899,Z6999,Z1899,Z1899⟩,⟨Z2671,(R (R Z7432 u21 21) u85 85),Z2671,Z2671⟩,Z3641⟩,⟨⟨Z1307,Z5071,Z1307,Z1307⟩,⟨(R u48 Z2050 48),Z7139,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2959,(R (R (R Z7574 u21 21) u83 83) u85 85),Z2959,Z2959⟩,Z3860⟩⟩,⟨⟨⟨Z383,Z4182,Z383,Z383⟩,⟨(R u32 Z1535 32),Z5603,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2254 48),Z7281,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u54 Z3166 54),(R Z7695 u89 89),(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨Z680,Z4422,Z680,Z680⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6446 u83 83),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2429 112),(R Z7364 u75 75),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3439⟩,⟨⟨(R u68 Z1031 68),Z4666,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1954,(R Z7059 u75 75),Z1954,Z1954⟩,⟨(R u113 Z2719 113),(R (R Z7490 u83 83) u89 89),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3701⟩,⟨⟨(R Z1355 u89 89),Z5141,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z7176 u21 21) u75 75) u85 85),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R Z2997 u121 121),(R Z7597 u83 83),(R Z2997 u121 121),(R Z2997 u121 121)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z4022,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u32 Z1414 32),Z5203,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2164,Z7207,Z2164,Z2164⟩,⟨Z3055,(R Z7627 u83 83),Z3055,Z3055⟩⟩,⟨⟨Z498,Z4246,Z498,Z498⟩,⟨(R u32 Z1580 32),(R Z6059 u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2310,(R Z7311 u75 75),Z2310,Z2310⟩,⟨Z3250,Z7747,Z3250,Z3250⟩⟩,⟨⟨Z740,Z4498,Z740,Z740⟩,⟨Z1832,Z6897,Z1832,Z1832⟩,⟨(R u112 Z2476 112),(R Z7393 u75 75),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3515⟩,⟨⟨(R (R Z1197 u83 83) u85 85),Z4779,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z2010,(R (R (R Z7095 u21 21) u83 83) u85 85),Z2010,Z2010⟩,⟨(R Z2808 u51 51),(R Z7518 u89 89),(R Z2808 u51 51),(R Z2808 u51 51)⟩,Z3769⟩⟩,⟨⟨⟨Z289,Z4082,Z289,Z289⟩,⟨(R u96 Z1452 96),Z5263,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2203,(R Z7226 u83 83),Z2203,Z2203⟩,⟨Z3100,(R (R Z7648 u21 21) u85 85),Z3100,Z3100⟩⟩,⟨⟨Z565,Z4310,Z565,Z565⟩,⟨(R u32 Z1629 32),Z6202,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2341,(R (R Z7330 u75 75) u83 83),Z2341,Z2341⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7830,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4556,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u68 Z1860 68),(R (R (R Z6959 u21 21) u83 83) u85 85),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u113 Z2557 113),(R Z7419 u83 83),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3613⟩,⟨⟨(R u96 Z1235 96),Z5059,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2028,(R (R Z7115 u21 21) u85 85),Z2028,Z2028⟩,⟨(R u54 Z2841 54),Z7551,(R u54 Z2841 54),(R u54 Z2841 54)⟩,Z3830⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4142,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5436,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2236,Z7253,Z2236,Z2236⟩,⟨Z3135,(R (R Z7672 u21 21) u85 85),Z3135,Z3135⟩⟩,⟨⟨Z654,Z4374,Z654,Z654⟩,⟨(R u96 Z1654 96),(R Z6282 u75 75),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2401,(R (R Z7349 u75 75) u89 89),Z2401,Z2401⟩,Z3395⟩,⟨⟨(R Z933 u66 66),Z4618,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R Z1920 u69 69),Z7034,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R Z2675 u115 115),(R Z7441 u89 89),(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3660⟩,⟨⟨Z1314,Z5091,Z1314,Z1314⟩,⟨(R u112 Z2065 112),Z7148,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7578 u83 83) u89 89),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3864⟩⟩,⟨⟨⟨(R u68 Z391 68),Z4196,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R u96 Z1549 96),Z5658,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2261 48),Z7290,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3191,(R Z7701 u89 89),Z3191,Z3191⟩⟩,⟨⟨Z695,Z4438,Z695,Z695⟩,⟨(R Z1760 u66 66),(R (R Z6490 u21 21) u85 85),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u112 Z2433 112),(R Z7369 u75 75),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3455⟩,⟨⟨Z1095,Z4682,Z1095,Z1095⟩,⟨(R Z1972 u110 110),(R Z7064 u75 75),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u54 Z2743 54),(R Z7495 u83 83),(R u54 Z2743 54),(R u54 Z2743 54)⟩,Z3708⟩,⟨⟨Z1360,Z5145,Z1360,Z1360⟩,⟨Z2122,(R Z7180 u75 75),Z2122,Z2122⟩,⟨Z3009,(R Z7603 u83 83),Z3009,Z3009⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z4038,(R u68 (R (R Z190 u66 66) u67 67) 68),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨(R u32 Z1424 32),Z5230,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2171,Z7213,Z2171,Z2171⟩,⟨Z3078,(R Z7632 u83 83),Z3078,Z3078⟩⟩,⟨⟨(R Z507 u66 66),Z4262,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u96 Z1600 96),(R (R Z6122 u21 21) u85 85),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2314,(R Z7316 u75 75),Z2314,Z2314⟩,⟨Z3254,Z7775,Z3254,Z3254⟩⟩,⟨⟨Z749,Z4514,Z749,Z749⟩,⟨Z1845,(R Z6904 u83 83),Z1845,Z1845⟩,⟨(R u112 (R Z2487 u110 110) 112),(R Z7398 u83 83),(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩,Z3555⟩,⟨⟨(R u32 Z1203 32),Z4916,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2016,(R Z7099 u83 83),Z2016,Z2016⟩,⟨Z2817,Z7528,Z2817,Z2817⟩,Z3793⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4098,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1463,Z5267,Z1463,Z1463⟩,⟨Z2209,(R (R Z7230 u21 21) u85 85),Z2209,Z2209⟩,⟨Z3105,(R (R Z7656 u21 21) u85 85),Z3105,Z3105⟩⟩,⟨⟨(R Z591 u4 4),Z4326,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u32 Z1642 32),Z6225,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R Z2345 u110 110),(R (R (R Z7334 u21 21) u75 75) u85 85),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3322⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4570,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1871,(R (R (R Z6971 u21 21) u85 85) u89 89),Z1871,Z1871⟩,⟨Z2646,(R (R (R Z7423 u21 21) u85 85) u89 89),Z2646,Z2646⟩,Z3617⟩,⟨⟨(R u96 Z1242 96),Z5063,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2035 48),(R Z7120 u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2885,Z7562,Z2885,Z2885⟩,Z3847⟩⟩,⟨⟨⟨Z353,Z4154,Z353,Z353⟩,⟨(R u32 Z1521 32),Z5492,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2240 u75 75),Z7261,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R Z3152 u121 121),(R (R Z7682 u21 21) u85 85),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4390,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6351 u83 83),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2405 48),(R Z7353 u75 75),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3417⟩,⟨⟨Z989,Z4634,Z989,Z989⟩,⟨Z1925,(R (R Z7041 u21 21) u85 85),Z1925,Z1925⟩,⟨Z2681,Z7446,Z2681,Z2681⟩,Z3668⟩,⟨⟨Z1327,Z5104,Z1327,Z1327⟩,⟨(R u112 Z2073 112),Z7157,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2988,(R (R Z7584 u83 83) u89 89),Z2988,Z2988⟩,Z3870⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4210,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u96 Z1559 96),Z5727,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2275 112),(R (R (R Z7295 u21 21) u75 75) u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R (R Z3208 u110 110) u118 118),(R Z7708 u89 89),(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩⟩,⟨⟨Z705,Z4454,Z705,Z705⟩,⟨Z1765,Z6541,Z1765,Z1765⟩,⟨(R u112 Z2437 112),(R Z7374 u75 75),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3463⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z4698,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z1977,Z7068,Z1977,Z1977⟩,⟨(R u54 Z2750 54),(R Z7500 u83 83),(R u54 Z2750 54),(R u54 Z2750 54)⟩,Z3724⟩,⟨⟨Z1374,Z5158,Z1374,Z1374⟩,⟨(R Z2135 u121 121),(R Z7185 u75 75),(R Z2135 u121 121),(R Z2135 u121 121)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7608 u83 83),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z3974⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40350 ok40350)

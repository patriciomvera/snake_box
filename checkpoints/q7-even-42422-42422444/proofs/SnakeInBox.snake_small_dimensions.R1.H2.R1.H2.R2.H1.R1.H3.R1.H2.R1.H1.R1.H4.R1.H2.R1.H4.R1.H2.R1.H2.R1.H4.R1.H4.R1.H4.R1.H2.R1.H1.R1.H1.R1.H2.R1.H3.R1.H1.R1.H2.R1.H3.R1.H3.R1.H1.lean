import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s43918 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211529) (lf 9224281855247157641254) (lf 90117)) (node (lf 1035927981531652230) (lf 981886979388424227) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912455598217) (lf 7896134305132256542774) (lf 114912455598217) (lf 114912455598217)) (node (lf 1826977) (lf 7748272096877392019464) (lf 1826977) (lf 1826977))) (node (node (lf 42334217805837) (lf 3391797) (lf 9224416987425234813010) (lf 42334217805837)) (node (lf 11745419407) (lf 9371765723749927010320) (lf 11745419407) (lf 11745419407)) (node (lf 13893197967) (lf 137449759055994) (lf 13893197967) (lf 13893197967)) (node (lf 68726792478797) (lf 90169349013516) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 12147957907) (lf 3309929) (lf 12147957907) (lf 12147957907)) (node (lf 8120639513) (lf 8043591149838238384156) (lf 8120639513) (lf 8120639513)) (node (lf 1761367) (lf 78073983500302) (lf 1761367) (lf 1761367)) (node (lf 9298276040563618513076) (lf 137448483930126) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10537361549) (lf 963849490866135056) (lf 10537361549) (lf 10537361549)) (node (lf 17114325167) (lf 8043708244528061857822) (lf 17114325167) (lf 17114325167)) (node (lf 122610245001371) (lf 16375513121) (lf 122610245001371) (lf 122610245001371)) (node (lf 1144052860663513306) (lf 9076743924857162055706) (lf 1144052860663513306) (lf 1144052860663513306)))) (node (node (node (lf 11208351879) (lf 3457297) (lf 127556503011396) (lf 11208351879)) (node (lf 97318121824393) (lf 1135019264605519907) (lf 97318121824393) (lf 97318121824393)) (node (lf 58829979623499) (lf 8043699252721969889338) (lf 58829979623499) (lf 58829979623499)) (node (lf 1990887) (lf 7748371176069194350600) (lf 1990887) (lf 1990887))) (node (node (lf 43431850270731) (lf 3342661) (lf 43431850270731) (lf 43431850270731)) (node (lf 7583703057) (lf 6198817661073102192664) (lf 7583703057) (lf 7583703057)) (node (lf 14027448465) (lf 1157552656710696968) (lf 14027448465) (lf 14027448465)) (node (lf 17114652847) (lf 127552744914956) (lf 17114652847) (lf 17114652847))) (node (node (lf 5838921753) (lf 3277173) (lf 5838921753) (lf 5838921753)) (node (lf 12685107355) (lf 9371864809538799108124) (lf 12685107355) (lf 12685107355)) (node (lf 135254427492562) (lf 1157552657918656538) (lf 135254427492562) (lf 135254427492562)) (node (lf 136905775308983) (lf 9002956941965119864846) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 86441664369572614550798350) (lf 878297595318222876) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1548465) (lf 8043618178033072422952) (lf 1548465) (lf 1548465)) (node (lf 6241820749) (lf 1157559257807093828) (lf 6241820749) (lf 6241820749)) (node (lf 139105067245789) (lf 9002758795676143108132) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 92918464454791) (lf 3293467) (lf 15570141288) (lf 92918464454791)) (node (lf 8560118009301034123400) (lf 1144034160575987747) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 119860593516738) (lf 9298239987019668127816) (lf 119860593516738) (lf 119860593516738)) (node (lf 16577781927) (lf 9127690248) (lf 16577781927) (lf 16577781927))) (node (node (lf 113810124972175) (lf 3457357) (lf 113810124972175) (lf 113810124972175)) (node (lf 1387172460931514421) (lf 9371765728147973521432) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 8929206034056162730178) (lf 1157532865769537548) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16175145169) (lf 7748326143371455447054) (lf 16175145169) (lf 16175145169))) (node (node (lf 50029859676187) (lf 3219847) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094009373) (lf 7895981169550786134046) (lf 4094009373) (lf 4094009373)) (node (lf 16711885015) (lf 1157560355171254308) (lf 16711885015) (lf 16711885015)) (node (lf 113643749955258445950943288) (lf 8560027925209495666714) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1319057) (lf 954849988058570782) (lf 1319057) (lf 1319057)) (node (lf 46734143692805) (lf 7896026213243641315372) (lf 46734143692805) (lf 46734143692805)) (node (lf 1826911) (lf 1108000967859552338) (lf 1826911) (lf 1826911)) (node (lf 17114783967) (lf 9076707901557701165092) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 5033271307) (lf 3326245) (lf 1044942872938086468) (lf 5033271307)) (node (lf 12684992677) (lf 7895909104260166680592) (lf 12684992677) (lf 12684992677)) (node (lf 114912724033677) (lf 9372081013107238862932) (lf 114912724033677) (lf 114912724033677)) (node (lf 136905372803273) (lf 1125974681821478920) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 79724190736521) (lf 3318163) (lf 79724190736521) (lf 79724190736521)) (node (lf 135802505322663) (lf 7600770212876601507868) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311307530437) (lf 1157516373229092878) (lf 119311307530437) (lf 119311307530437)) (node (lf 1675407239156768820) (lf 91268994875406) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 120407194820755) (lf 3539327) (lf 120407194820755) (lf 120407194820755)) (node (lf 4228341791) (lf 7600896314765679738910) (lf 4228341791) (lf 4228341791)) (node (lf 67626341195803) (lf 1125991177113255974) (lf 67626341195803) (lf 67626341195803)) (node (lf 68727731871803) (lf 115459056353306) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 125356406571173) (lf 927837185984806947) (lf 125356406571173) (lf 125356406571173)) (node (lf 179226167328840) (lf 9371864819434403758126) (lf 179226167328840) (lf 179226167328840)) (node (lf 14967038111) (lf 6051162634893771505672) (lf 14967038111) (lf 14967038111)) (node (lf 3219847) (lf 115459861659686) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204359) (lf 3195149) (lf 9224317884044176670758) (lf 1204359)) (node (lf 22542605918217) (lf 918844280247222307) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035209) (lf 8855401025763917086774) (lf 128107132035209) (lf 128107132035209)) (node (lf 1810593) (lf 6051225685288554807304) (lf 1810593) (lf 1810593))) (node (node (lf 95118293082253) (lf 3375425) (lf 9224480037820018114642) (lf 95118293082253)) (node (lf 1433743) (lf 9371864802941729341456) (lf 1433743) (lf 1433743)) (node (lf 5436465225) (lf 1157503178686709768) (lf 5436465225) (lf 5436465225)) (node (lf 68727060930605) (lf 91268860657676) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14295670931) (lf 3244397) (lf 14295670931) (lf 14295670931)) (node (lf 16711622839) (lf 9371765730346996776988) (lf 16711622839) (lf 16711622839)) (node (lf 6376054867) (lf 1157560353694859278) (lf 6376054867) (lf 6376054867)) (node (lf 9298276040562678857908) (lf 882783599538503694) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 121508719730843) (lf 1135014318145765392) (lf 121508719730843) (lf 121508719730843)) (node (lf 516153) (lf 8855419026968287068190) (lf 516153) (lf 516153)) (node (lf 138003407855771) (lf 16510099574) (lf 138003407855771) (lf 138003407855771)) (node (lf 1144052310303523002) (lf 9076843004048964386842) (lf 1144052310303523002) (lf 1144052310303523002)))) (node (node (node (lf 40133315338245) (lf 3277079) (lf 137452107808836) (lf 40133315338245)) (node (lf 128104447402121) (lf 981897974504865827) (lf 128104447402121) (lf 128104447402121)) (node (lf 50033081278475) (lf 8855419042361449857082) (lf 50033081278475) (lf 50033081278475)) (node (lf 16443580645) (lf 91268592222216) (lf 16443580645) (lf 16443580645))) (node (node (lf 25840603750411) (lf 3260743) (lf 25840603750411) (lf 25840603750411)) (node (lf 16174686383) (lf 7526983234382605828120) (lf 16174686383) (lf 16174686383)) (node (lf 16174948553) (lf 1107974028146950152) (lf 16174948553) (lf 16174948553)) (node (lf 139654084739246) (lf 137448349712396) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 1252047979033116696) (lf 3277175) (lf 1252047979033116696) (lf 1252047979033116696)) (node (lf 16845889723) (lf 8855419025868775440412) (lf 16845889723) (lf 16845889723)) (node (lf 5973401685) (lf 747687708901818404) (lf 5973401685) (lf 5973401685)) (node (lf 140204310192311) (lf 9076842997451894620174) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 999887088878043278) (lf 954848888546943004) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 1515681) (lf 9371846801737359360040) (lf 1515681) (lf 1515681)) (node (lf 6241755165) (lf 945866983227408458) (lf 6241755165) (lf 6241755165)) (node (lf 1153060609204125884) (lf 115459727441956) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 110512261111943) (lf 3440925) (lf 16375513196) (lf 110512261111943)) (node (lf 12483674284) (lf 1144046259834699888) (lf 12483674284) (lf 12483674284)) (node (lf 42336231399437) (lf 7896134317226884448332) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129453998121) (lf 7453367386077380771848) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 113811198697607) (lf 3457359) (lf 113811198697607) (lf 113811198697607)) (node (lf 16443187381) (lf 9371864807339775852568) (lf 16443187381) (lf 16443187381)) (node (lf 8929206034056095482002) (lf 1044923633632083980) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846332147) (lf 9076491716680959082510) (lf 16846332147) (lf 16846332147))) (node (node (lf 32437673615371) (lf 3391869) (lf 32437673615371) (lf 32437673615371)) (node (lf 12685107373) (lf 8043564129339985739806) (lf 12685107373) (lf 12685107373)) (node (lf 14564368537) (lf 11141128230) (lf 14564368537) (lf 14564368537)) (node (lf 136905775554793) (lf 9224110711864247484442) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 29140078370853) (lf 981891931754414110) (lf 29140078370853) (lf 29140078370853)) (node (lf 1459208065542299652) (lf 9150512896649229615148) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 6376087583) (lf 1157559260223012968) (lf 6376087583) (lf 6376087583)) (node (lf 2105473) (lf 9002956954059747770404) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1155085) (lf 3309863) (lf 8560235117180634153034) (lf 1155085)) (node (lf 846773498580074636) (lf 6862900443329807499280) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 990906280989769868) (lf 9298276023513268551766) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 9150666052579048063176) (lf 78074720927756) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 114908697059465) (lf 3473761) (lf 114908697059465) (lf 114908697059465)) (node (lf 135252279746726) (lf 8855148809891132719132) (lf 135252279746726) (lf 135252279746726)) (node (lf 14832804051) (lf 17248141326) (lf 14832804051) (lf 14832804051)) (node (lf 139104664576213) (lf 8560036925811680657422) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 981871590655615122) (lf 112163272884259) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8523341879) (lf 8855274911780210950174) (lf 8523341879) (lf 8523341879)) (node (lf 67626072629275) (lf 13557309514) (lf 67626072629275) (lf 67626072629275)) (node (lf 13946306041455445884986) (lf 135250265948186) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 1324087979945549858) (lf 927840484519739427) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 21878194254) (lf 8043618184630142189620) (lf 21878194254) (lf 21878194254)) (node (lf 9371950412022486253726) (lf 7453115184498247565320) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3285391) (lf 135251071254566) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 872488965) (lf 3162383) (lf 9224416963235979001894) (lf 872488965)) (node (lf 57727112224777) (lf 1117002666804314147) (lf 57727112224777) (lf 57727112224777)) (node (lf 1044949476249731208) (lf 9150566945342316298294) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 2105553) (lf 7748326140072920563720) (lf 2105553) (lf 2105553))) (node (node (lf 94568470151309) (lf 3506497) (lf 9076897090125446414440) (lf 94568470151309)) (node (lf 3288719401) (lf 9372026932528314974224) (lf 3288719401) (lf 3288719401)) (node (lf 7583965261) (lf 1157516372826439688) (lf 7583965261) (lf 7583965261)) (node (lf 13429788193594314407980) (lf 8560036924712169029644) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 14295670941) (lf 3285391) (lf 14295670941) (lf 14295670941)) (node (lf 12416524441) (lf 8043618171436002656284) (lf 12416524441) (lf 12416524441)) (node (lf 7986733143) (lf 1157516374034399258) (lf 7986733143) (lf 7986733143)) (node (lf 66528440148023) (lf 7748542316153569624078) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1302559) (lf 927825091356811288) (lf 1302559) (lf 1302559)) (node (lf 466993) (lf 9372026940224896368670) (lf 466993) (lf 466993)) (node (lf 9224371956933029675162) (lf 17249026170) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727732084797) (lf 1125984577426128922) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 22541666230281) (lf 3408153) (lf 134153975529546) (lf 22541666230281)) (node (lf 128105521160357) (lf 981901273039798307) (lf 128105521160357) (lf 128105521160357)) (node (lf 12175256455500821782538) (lf 9150666026733141884986) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16443547813) (lf 747672312182259720) (lf 16443547813) (lf 16443547813))) (node (node (lf 9961448981879765196810) (lf 3539273) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 11879653521) (lf 7379454317788934766616) (lf 11879653521) (lf 11879653521)) (node (lf 50033618231379) (lf 725164211797442572) (lf 50033618231379) (lf 50033618231379)) (node (lf 1974385) (lf 9224281840953506480140) (lf 1974385) (lf 1974385))) (node (node (lf 12416393353) (lf 3408249) (lf 12416393353) (lf 12416393353)) (node (lf 1548349) (lf 9372026939125384740892) (lf 1548349) (lf 1548349)) (node (lf 5973385289) (lf 882795697723179044) (lf 5973385289) (lf 5973385289)) (node (lf 9372063017957968232630) (lf 9076897040647423164430) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1318945) (lf 878294296917508126) (lf 1318945) (lf 1318945)) (node (lf 2105505) (lf 9150512894450206359592) (lf 2105505) (lf 2105505)) (node (lf 16980353243) (lf 1098989370558283850) (lf 16980353243) (lf 16980353243)) (node (lf 14093889002893577470014) (lf 135250937036836) (lf 14093889002893577470014) (lf 14093889002893577470014)))) (node (node (node (lf 110512261243017) (lf 3359007) (lf 137455329034356) (lf 110512261243017)) (node (lf 1417261) (lf 5756068777307456864272) (lf 1417261) (lf 1417261)) (node (lf 59928551661581) (lf 9372062994310682837068) (lf 59928551661581) (lf 59928551661581)) (node (lf 1621361843598065704) (lf 8560199052099731406856) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 927837190414786694) (lf 3277139) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1098981675520925860) (lf 9372080980121890029592) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 51132995625029) (lf 1157559254048997388) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315731) (lf 7231862345302922264590) (lf 16846315731) (lf 16846315731))) (node (node (lf 10404224882845128286218) (lf 3506557) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 12685058205) (lf 7379517371482252951582) (lf 12685058205) (lf 12685058205)) (node (lf 9150562459341049888920) (lf 1157536166049300518) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 9445854497302812360920) (lf 7748380193164053757978) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10773132748219717271556) (lf 981891932425502760) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 125907840344261) (lf 9372062976718496792620) (lf 125907840344261) (lf 125907840344261)) (node (lf 6375989279) (lf 141303619682412) (lf 6375989279) (lf 6375989279)) (node (lf 1056881) (lf 9076843009546522525732) (lf 1056881) (lf 1056881)))) (node (node (node (lf 42334217674763) (lf 3506473) (lf 9003056054142271029322) (lf 42334217674763)) (node (lf 1360121175547961358) (lf 8043492064049366286352) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 5302214671) (lf 9298276037806919712880) (lf 5302214671) (lf 5302214671)) (node (lf 9150666052579047833768) (lf 8559928838321111941132) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 6493974569610265067656) (lf 3162467) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 3825655861) (lf 6862945485923151052828) (lf 3825655861) (lf 3825655861)) (node (lf 134704738771141) (lf 909815644944941070) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104933028021) (lf 9224119712466432475150) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1286173) (lf 711647908310794256) (lf 1286173) (lf 1286173)) (node (lf 12819325111) (lf 7600959365160463040542) (lf 12819325111) (lf 12819325111)) (node (lf 138003542139091) (lf 14094180434) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204713140467) (lf 882790196608270362) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 127005338443943) (lf 927841584031383587) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047028805) (lf 7896044233139708969014) (lf 7047028805) (lf 7047028805)) (node (lf 761937) (lf 9002641686692668473352) (lf 761937) (lf 761937)) (node (lf 3350935) (lf 882796793678037030) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 4630618117) (lf 3326223) (lf 9076897053841562697766) (lf 4630618117)) (node (lf 97318121824421) (lf 963882476215304227) (lf 97318121824421) (lf 97318121824421)) (node (lf 1663051) (lf 9372062982216054931510) (lf 1663051) (lf 1663051)) (node (lf 23757406242) (lf 6125057697579801018376) (lf 23757406242) (lf 23757406242))) (node (node (lf 918828892453732493) (lf 3195205) (lf 9224480056511715786868) (lf 918828892453732493)) (node (lf 3288702993) (lf 6862891440528599253016) (lf 3288702993) (lf 3288702993)) (node (lf 7583965201) (lf 909815644542287880) (lf 7583965201) (lf 7583965201)) (node (lf 17114734799) (lf 9224119711366920847372) (lf 17114734799) (lf 17114734799))) (node (node (lf 116560313417874) (lf 3482023) (lf 116560313417874) (lf 116560313417874)) (node (lf 1531963) (lf 9371783744745506291740) (lf 1531963) (lf 1531963)) (node (lf 135804653068499) (lf 909815645750247450) (lf 135804653068499) (lf 135804653068499)) (node (lf 1684412239320891446) (lf 9076707889463073259534) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 52228882915343) (lf 711654505380560924) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564849) (lf 8855256902879259574312) (lf 1564849) (lf 1564849)) (node (lf 6241869909) (lf 1157552660737228868) (lf 6241869909) (lf 6241869909)) (node (lf 114852675792889672658419772) (lf 7231871364596804927524) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 9740061028098951421956) (lf 3522841) (lf 14093746258) (lf 9740061028098951421956)) (node (lf 6789194545579406164104) (lf 1080981565829988387) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 120410416455883) (lf 9371864833728054919240) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577798375) (lf 107761266884616) (lf 16577798375) (lf 16577798375))) (node (node (lf 87420906365063) (lf 3260747) (lf 87420906365063) (lf 87420906365063)) (node (lf 64325255864357) (lf 7527046284777389129752) (lf 64325255864357) (lf 64325255864357)) (node (lf 185823505596499) (lf 1157516373094875148) (lf 185823505596499) (lf 185823505596499)) (node (lf 13577380161132188991536) (lf 6051225688587089690638) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 972878685320454280) (lf 3506553) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8389107771) (lf 7895963155152276619294) (lf 8389107771) (lf 8389107771)) (node (lf 5973286937) (lf 1157552658589745188) (lf 5973286937) (lf 5973286937)) (node (lf 2039929) (lf 90170288537626) (lf 2039929) (lf 2039929))) (node (node (lf 270353) (lf 878304192522305566) (lf 270353) (lf 270353)) (node (lf 1728707) (lf 9372026945722454507560) (lf 1728707) (lf 1728707)) (node (lf 14832803997) (lf 1126010968322555978) (lf 14832803997) (lf 14832803997)) (node (lf 17114816759) (lf 9076680879959936892964) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 900812294652502150) (lf 3195173) (lf 9224281871739832057924) (lf 900812294652502150)) (node (lf 11068316686594672459788) (lf 7895891089861657165840) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 114912724082829) (lf 9372081009808703979598) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905372803301) (lf 9224317867551502254088) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9346855575561) (lf 3424597) (lf 9346855575561) (lf 9346855575561)) (node (lf 4228309031) (lf 6641539521041959993372) (lf 4228309031) (lf 4228309031)) (node (lf 64327672045637) (lf 1157515273717448718) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727597867061) (lf 738668411462385678) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 102815008792731) (lf 3408255) (lf 102815008792731) (lf 102815008792731)) (node (lf 16980091037) (lf 9150404802561591132190) (lf 16980091037) (lf 16980091037)) (node (lf 67626206978075) (lf 91270270517286) (lf 67626206978075) (lf 67626206978075)) (node (lf 2056315) (lf 9076545766473557393434) (lf 2056315) (lf 2056315))) (node (node (lf 125906229502117) (lf 981891932693938220) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026932878649893058) (lf 9297996778346138517550) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 17114587355) (lf 141304022384748) (lf 17114587355) (lf 17114587355)) (node (lf 2105585) (lf 9076897052742051069988) (lf 2105585) (lf 2105585)))) (node (node (node (lf 24740957921293) (lf 3522861) (lf 9076897073632771997770) (lf 24740957921293)) (node (lf 1450159) (lf 7379517363785671557136) (lf 1450159) (lf 1450159)) (node (lf 114912858300559) (lf 88520216551438) (lf 114912858300559) (lf 114912858300559)) (node (lf 8255266891) (lf 7231817308207136849932) (lf 8255266891) (lf 8255266891))) (node (node (lf 1269907) (lf 3309923) (lf 1269907) (lf 1269907)) (node (lf 3825639449) (lf 8043555121041219354652) (lf 3825639449) (lf 3825639449)) (node (lf 14832804037) (lf 1044923633766301710) (lf 14832804037) (lf 14832804037)) (node (lf 139104664461493) (lf 127552879132686) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10478164982626875817996) (lf 819734300642795536) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12819292335) (lf 8043699237328807100446) (lf 12819292335) (lf 12819292335)) (node (lf 122610245066955) (lf 15570313320) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204578857179) (lf 9002920919765170602010) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 819750800968704134) (lf 981891933365026870) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 7047028745) (lf 9150485880549023481910) (lf 7047028745) (lf 7047028745)) (node (lf 1827037) (lf 6051171642093026263048) (lf 1827037) (lf 1827037)) (node (lf 3514795) (lf 8560199068592405823526) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 286725) (lf 3293449) (lf 8560235097389424853030) (lf 286725)) (node (lf 1384489) (lf 981891933633462330) (lf 1384489) (lf 1384489)) (node (lf 128107668906181) (lf 9150512902146787754038) (lf 128107668906181) (lf 128107668906181)) (node (lf 1810649) (lf 8559928836122088685576) (lf 1810649) (lf 1810649))) (node (node (lf 81000833945388945089052676) (lf 3424565) (lf 1126015363751706706) (lf 81000833945388945089052676)) (node (lf 1433767) (lf 8043618164838932889616) (lf 1433767) (lf 1433767)) (node (lf 999913480378728590) (lf 725156514947497992) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 68726792478765) (lf 7231862344203410636812) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 14295441555) (lf 3342697) (lf 14295441555) (lf 14295441555)) (node (lf 12416639157) (lf 6863008536317934354460) (lf 12416639157) (lf 12416639157)) (node (lf 5973401683) (lf 1098966829294845966) (lf 5973401683) (lf 5973401683)) (node (lf 9298276040563618382004) (lf 7453367389375915655182) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 12684861595) (lf 1080943082922598416) (lf 12684861595) (lf 12684861595)) (node (lf 17114325151) (lf 8043735266125826129950) (lf 17114325151) (lf 17114325151)) (node (lf 138003676356763) (lf 16375881844) (lf 138003676356763) (lf 138003676356763)) (node (lf 1144052860663513274) (lf 9224317877447106904090) (lf 1144052860663513274) (lf 1144052860663513274)))) (node (node (node (lf 91268995678343) (lf 3490065) (lf 13154222148) (lf 91268995678343)) (node (lf 128104984289447) (lf 1144026463994478627) (lf 128104984289447) (lf 128104984289447)) (node (lf 50032947060747) (lf 8043708259921224646714) (lf 50032947060747) (lf 50032947060747)) (node (lf 1892547) (lf 8560027915313891016712) (lf 1892547) (lf 1892547))) (node (node (lf 25840603766799) (lf 3162439) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879702701) (lf 6715326495137909162008) (lf 11879702701) (lf 11879702701)) (node (lf 14027432137) (lf 88519813726216) (lf 14027432137) (lf 14027432137)) (node (lf 15503843503) (lf 9396125708) (lf 15503843503) (lf 15503843503))) (node (node (lf 5838921759) (lf 3309941) (lf 5838921759) (lf 5838921759)) (node (lf 16845873339) (lf 8043708243428550230044) (lf 16845873339) (lf 16845873339)) (node (lf 135254830153943) (lf 88521021685786) (lf 135254830153943) (lf 135254830153943)) (node (lf 140204310421719) (lf 9076743918260092289038) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 105014032031887) (lf 878301993364799516) (lf 105014032031887) (lf 105014032031887)) (node (lf 1548449) (lf 8855274917277769089064) (lf 1548449) (lf 1548449)) (node (lf 8389369941) (lf 1107993271278157892) (lf 8389369941) (lf 8389369941)) (node (lf 1153060609606975676) (lf 9076545771971115532324) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 110510650499207) (lf 3326235) (lf 134155988795496) (lf 110510650499207)) (node (lf 8560118009301034107016) (lf 1135039055815114787) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1679437) (lf 9372026963314640552008) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 134149546344456) (lf 1908841) (lf 1908841))) (node (node (lf 113811198713999) (lf 3539277) (lf 113811198713999) (lf 113811198713999)) (node (lf 11363716799950966136868) (lf 8043618169236979400728) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 8043744303020015894674) (lf 909815644810723340) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16175145137) (lf 8559982882616152113166) (lf 16175145137) (lf 16175145137))) (node (node (lf 32437539397643) (lf 3244411) (lf 32437539397643) (lf 32437539397643)) (node (lf 8389107757) (lf 8043555122140730982430) (lf 8389107757) (lf 8389107757)) (node (lf 14564384921) (lf 1125990077601628196) (lf 14564384921) (lf 14564384921)) (node (lf 113643749955258445950812216) (lf 738675008532152346) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 303139) (lf 963857187447529502) (lf 303139) (lf 303139)) (node (lf 46734412128261) (lf 9371765739143089799212) (lf 46734412128261) (lf 46734412128261)) (node (lf 6376087639) (lf 1157560358258262098) (lf 6376087639) (lf 6376087639)) (node (lf 17114783935) (lf 9224281854147646013476) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 1812062219) (lf 3162407) (lf 9224416979728653418564) (lf 1812062219)) (node (lf 11611185293) (lf 8043483056850111528976) (lf 11611185293) (lf 11611185293)) (node (lf 990906280989769924) (lf 9298140915524447191126) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 136905372803241) (lf 5682236762817187397644) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 97316511015053) (lf 3375457) (lf 97316511015053) (lf 97316511015053)) (node (lf 104465954168998) (lf 7822131141761518780444) (lf 104465954168998) (lf 104465954168998)) (node (lf 14564368595) (lf 9529729038) (lf 14564368595) (lf 14564368595)) (node (lf 1675405039931916340) (lf 7231871352502177021966) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 120409073901723) (lf 107212047671312) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341883) (lf 7822257243650597011486) (lf 8523341883) (lf 8523341883)) (node (lf 67626072694859) (lf 13154656324) (lf 67626072694859) (lf 67626072694859)) (node (lf 69827243630683) (lf 127553684439066) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 1368103) (lf 963865983540641827) (lf 1368103) (lf 1368103)) (node (lf 179226167328840) (lf 9372026949020989390894) (lf 179226167328840) (lf 179226167328840)) (node (lf 17114587343) (lf 6124949611188743929864) (lf 17114587343) (lf 17114587343)) (node (lf 3227907) (lf 127554489745446) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1597575) (lf 3244301) (lf 1044926380263669798) (lf 1597575)) (node (lf 57727112241189) (lf 927851479636181027) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668906121) (lf 9150548930943806783542) (lf 128107668906121) (lf 128107668906121)) (node (lf 1777873) (lf 6125012661583527231496) (lf 1777873) (lf 1777873))) (node (node (lf 112710479126669) (lf 3408193) (lf 1099005860212736104) (lf 112710479126669)) (node (lf 105015105872015) (lf 7896134284241535614992) (lf 105015105872015) (lf 105015105872015)) (node (lf 7583965263) (lf 725164211529007112) (lf 7583965263) (lf 7583965263)) (node (lf 62129722466349) (lf 7231871351402665394188) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12147990681) (lf 3260781) (lf 12147990681) (lf 12147990681)) (node (lf 12416622761) (lf 7379535384781250838556) (lf 12416622761) (lf 12416622761)) (node (lf 7986667603) (lf 1125988427059118094) (lf 7986667603) (lf 7986667603)) (node (lf 2023543) (lf 9002893891570336563214) (lf 2023543) (lf 2023543))) (node (node (lf 12684861581) (lf 1143993478645309456) (lf 12684861581) (lf 12684861581)) (node (lf 516145) (lf 9150566932148176764958) (lf 516145) (lf 516145)) (node (lf 138003407790235) (lf 17248993398) (lf 138003407790235) (lf 138003407790235)) (node (lf 2072701) (lf 9224416956638909235226) (lf 2072701) (lf 2072701)))) (node (node (node (lf 22541666164741) (lf 3293463) (lf 115462277578826) (lf 22541666164741)) (node (lf 97318121808009) (lf 1080977167783411747) (lf 97318121808009) (lf 97318121808009)) (node (lf 58829174300683) (lf 9150566947541339553850) (lf 58829174300683) (lf 58829174300683)) (node (lf 15638241477) (lf 7231871349203642138632) (lf 15638241477) (lf 15638241477))) (node (node (lf 43432789794827) (lf 3293511) (lf 43432789794827) (lf 43432789794827)) (node (lf 11879686313) (lf 7600770210677578252312) (lf 11879686313) (lf 11879686313)) (node (lf 14027399313) (lf 1125988426656464904) (lf 14027399313) (lf 14027399313)) (node (lf 131956832059566) (lf 7453367388276404027404) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 152837888065566) (lf 3309943) (lf 152837888065566) (lf 152837888065566)) (node (lf 138001528610971) (lf 9150566931048665137180) (lf 138001528610971) (lf 138001528610971)) (node (lf 5973401673) (lf 11006148641) (lf 5973401673) (lf 5973401673)) (node (lf 135805189939383) (lf 1098956382189486094) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 999903581619609754) (lf 981891931620196380) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 2105529) (lf 9371864816135868874792) (lf 2105529) (lf 2105529)) (node (lf 8389369885) (lf 1044946175029739594) (lf 8389369885) (lf 8389369885)) (node (lf 2089087) (lf 127554355527716) (lf 2089087) (lf 2089087)))) (node (node (node (lf 92919001391241) (lf 3473693) (lf 16509747308) (lf 92919001391241)) (node (lf 1425580) (lf 1135043453861691427) (lf 1425580) (lf 1425580)) (node (lf 59928551710733) (lf 9371900864724097204300) (lf 59928551710733) (lf 59928551710733)) (node (lf 66527500509225) (lf 7748515291257270468616) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 113811198828687) (lf 3162451) (lf 113811198828687) (lf 113811198828687)) (node (lf 12685058213) (lf 7896134288639582126104) (lf 12685058213) (lf 12685058213)) (node (lf 1744981) (lf 1157552656979132428) (lf 1744981) (lf 1744981)) (node (lf 16443662547) (lf 9224065669270903930894) (lf 16443662547) (lf 16443662547))) (node (node (lf 50029859659787) (lf 3416479) (lf 50029859659787) (lf 50029859659787)) (node (lf 12685107357) (lf 6862999530218191224862) (lf 12685107357) (lf 12685107357)) (node (lf 16711885001) (lf 17248337958) (lf 16711885001) (lf 16711885001)) (node (lf 136905775456473) (lf 91269800181786) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 29139809902597) (lf 918826688060915747) (lf 29139809902597) (lf 29139809902597)) (node (lf 1459212463588810756) (lf 7896161321232462676012) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 8523604055) (lf 1157560359734657128) (lf 8523604055) (lf 8523604055)) (node (lf 1056895) (lf 9076743930354720194596) (lf 1056895) (lf 1056895)))) (node (node (node (lf 15944059559947) (lf 3326247) (lf 945866979670638666) (lf 15944059559947)) (node (lf 1433647) (lf 7526983229984559317008) (lf 1433647) (lf 1433647)) (node (lf 990904631520952460) (lf 9372081014206750490710) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9150666052579048063144) (lf 7231763265011608305676) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 97316510998665) (lf 3490145) (lf 97316510998665) (lf 97316510998665)) (node (lf 1107989974287311014) (lf 9150296715071022415900) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 134704470319301) (lf 882794047180668942) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664576181) (lf 747675610717143054) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 981886983952629915) (lf 113262784528419) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4228243487) (lf 9150422816960100646942) (lf 4228243487) (lf 4228243487)) (node (lf 104575551798932480008470554) (lf 13557047370) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 13946306041455445753914) (lf 137449289236506) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 1324087980348203042) (lf 981891933230809140) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1646665) (lf 9371864822732938641460) (lf 1646665) (lf 1646665)) (node (lf 778329) (lf 7748263089678137262088) (lf 778329) (lf 778329)) (node (lf 3293443) (lf 137450094542886) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 2483101701) (lf 3211535) (lf 1098969576329019430) (lf 2483101701)) (node (lf 89462576903014139050622984) (lf 1135017065582231587) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1044953874296242312) (lf 9150666024534118629430) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1712289) (lf 8559982879317617229832) (lf 1712289) (lf 1712289))) (node (node (lf 112160656195725) (lf 3522881) (lf 9224471042715391262824) (lf 112160656195725)) (node (lf 3288719377) (lf 9372080975723843518480) (lf 3288719377) (lf 3288719377)) (node (lf 5436448785) (lf 10805641224) (lf 5436448785) (lf 5436448785)) (node (lf 13429734148749316948012) (lf 747674511205515276) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 98966516727954) (lf 3408241) (lf 98966516727954) (lf 98966516727954)) (node (lf 16711622825) (lf 8855274910680699322396) (lf 16711622825) (lf 16711622825)) (node (lf 778327) (lf 10805788698) (lf 778327) (lf 778327)) (node (lf 69826975031351) (lf 8560199055398266290190) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 2080595983) (lf 963877532842246168) (lf 2080595983) (lf 2080595983)) (node (lf 96718788214909369626001440) (lf 9372080983420424912926) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 9224371956933029609626) (lf 909834881834975265) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727732019293) (lf 9224470999834437779482) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 40133852274697) (lf 3424537) (lf 135253487173706) (lf 40133852274697)) (node (lf 128104447385737) (lf 1117009263874179107) (lf 128104447385737) (lf 128104447385737)) (node (lf 12175328513094859710474) (lf 9372026955618059157562) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 15369543845) (lf 9002758780282980319240) (lf 15369543845) (lf 15369543845))) (node (node (lf 9961593097067841052682) (lf 3162443) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 16174686377) (lf 7527028270378879615000) (lf 16174686377) (lf 16174686377)) (node (lf 1522266157846528083) (lf 738678858970333196) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 62129722695761) (lf 1098955282677858316) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14563877001) (lf 3424633) (lf 14563877001) (lf 14563877001)) (node (lf 4094124085) (lf 9372080982320913285148) (lf 4094124085) (lf 4094124085)) (node (lf 8120901717) (lf 909817295487451172) (lf 8120901717) (lf 8120901717)) (node (lf 9150697582724241866934) (lf 9224470993237368012814) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 270367) (lf 783713199668355102) (lf 270367) (lf 270367)) (node (lf 9445588753034933305504) (lf 9298086847040151207976) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832853149) (lf 1157559258209747018) (lf 14832853149) (lf 14832853149)) (node (lf 115457138711704186634616894) (lf 137449960325156) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 756688309946753158) (lf 3490079) (lf 137455463252086) (lf 756688309946753158)) (node (lf 59926672416805) (lf 5829855753602429288464) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827939109294114947084) (lf 9372081008709192351820) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789404873) (lf 9076707886164538376200) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 927837191354318991) (lf 3293523) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1499191) (lf 6198817663272125448220) (lf 1499191) (lf 1499191)) (node (lf 64327672045651) (lf 1107974028415385612) (lf 64327672045651) (lf 64327672045651)) (node (lf 1126035163149394130) (lf 7453223274187839537166) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 10404368998033204142090) (lf 3539325) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 16980091061) (lf 7600878300367170224158) (lf 16980091061) (lf 16980091061)) (node (lf 1794139) (lf 945847192018108454) (lf 1794139) (lf 1794139)) (node (lf 9445854497302812229816) (lf 8560036932408750424090) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10773132750418740527108) (lf 918828887084204067) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125908377247941) (lf 9372080991117006307372) (lf 125908377247941) (lf 125908377247941)) (node (lf 8523603999) (lf 135250735710316) (lf 8523603999) (lf 8523603999)) (node (lf 2105599) (lf 9224416962136467374116) (lf 2105599) (lf 2105599)))) (node (node (node (lf 15944059559941) (lf 3522857) (lf 9076843030437243453514) (lf 15944059559941)) (node (lf 11142112670088899641358) (lf 7895963147455695224848) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 6375989263) (lf 9372063014101892137072) (lf 6375989263) (lf 6375989263)) (node (lf 9150666052578913616040) (lf 639588120148426764) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 7674638256168252850316) (lf 3195235) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3825655849) (lf 8043537106642709839900) (lf 3825655849) (lf 3825655849)) (node (lf 14564368581) (lf 909805198712061966) (lf 14564368581) (lf 14564368581)) (node (lf 136905641205941) (lf 107761669537806) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 33537051025421) (lf 756683904920084496) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819325103) (lf 7896107270340352737310) (lf 12819325103) (lf 12819325103)) (node (lf 121510733439131) (lf 14093918290) (lf 121510733439131) (lf 121510733439131)) (node (lf 140204713140411) (lf 9076680874462378754074) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 127005875314855) (lf 954863182198259747) (lf 127005875314855) (lf 127005875314855)) (node (lf 4899512329) (lf 8043618185729653817398) (lf 4899512329) (lf 4899512329)) (node (lf 729169) (lf 9076428662987640897544) (lf 729169) (lf 729169)) (node (lf 3416479) (lf 9076680881059448520742) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 4630814725) (lf 3375377) (lf 9224480013630762303526) (lf 4630814725)) (node (lf 101716168335525) (lf 981896882039767116) (lf 101716168335525) (lf 101716168335525)) (node (lf 50033081294923) (lf 9372080996614564446262) (lf 50033081294923) (lf 50033081294923)) (node (lf 1892581) (lf 90169080578056) (lf 1892581) (lf 1892581))) (node (node (lf 1171471) (lf 3227973) (lf 1171471) (lf 1171471)) (node (lf 7583703085) (lf 7526974227183351070744) (lf 7583703085) (lf 7583703085)) (node (lf 14027448525) (lf 909801900177178632) (lf 14027448525) (lf 14027448525)) (node (lf 17114734767) (lf 107761535320076) (lf 17114734767) (lf 17114734767))) (node (node (lf 116560313417880) (lf 3506545) (lf 116560313417880) (lf 116560313417880)) (node (lf 67624059232283) (lf 8043681221830785957916) (lf 67624059232283) (lf 67624059232283)) (node (lf 1108007568621101266) (lf 945844442769276954) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1684415537855774774) (lf 9224281842053018107918) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 4228112399) (lf 878288799225069596) (lf 4228112399) (lf 4228112399)) (node (lf 1564833) (lf 9150404808059149271080) (lf 1564833) (lf 1564833)) (node (lf 6241869901) (lf 107762944933956) (lf 6241869901) (lf 6241869901)) (node (lf 114852675792889672658288700) (lf 7453232293481722200100) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 9740205152083120300036) (lf 3195163) (lf 134154512400466) (lf 9740205152083120300036)) (node (lf 8560118009301034123428) (lf 1144031961552699427) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 981897982156300482) (lf 8855365006862502707272) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 15638257831) (lf 111059801817096) (lf 15638257831) (lf 15638257831))) (node (node (lf 96216999387271) (lf 3293515) (lf 96216999387271) (lf 96216999387271)) (node (lf 64325524299813) (lf 7379517368183718068248) (lf 64325524299813) (lf 64325524299813)) (node (lf 120410953392339) (lf 10805673996) (lf 120410953392339) (lf 120410953392339)) (node (lf 13577380161132188794928) (lf 6125012664882062114830) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 1269787) (lf 3539321) (lf 1269787) (lf 1269787)) (node (lf 4094074925) (lf 8043537107742221467678) (lf 4094074925) (lf 4094074925)) (node (lf 8120901657) (lf 90170758889508) (lf 8120901657) (lf 8120901657)) (node (lf 66528440393833) (lf 7231862351899992031258) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1319071) (lf 900806791724818462) (lf 1319071) (lf 1319071)) (node (lf 1613893) (lf 9298275998224501112872) (lf 1613893) (lf 1613893)) (node (lf 16980353229) (lf 1157552661676752978) (lf 16980353229) (lf 16980353229)) (node (lf 17114816735) (lf 7748542328248197529636) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 900812294652559497) (lf 3227941) (lf 945863681135755332) (lf 900812294652559497)) (node (lf 11068532865974057410572) (lf 5829873768000938803216) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 121509793849541) (lf 8855401042256591503444) (lf 121509793849541) (lf 121509793849541)) (node (lf 132506789388489) (lf 1044909887589253128) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 82209907429036952849072140) (lf 3539285) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 7986470967) (lf 6862900449926877265948) (lf 7986470967) (lf 7986470967)) (node (lf 12544200349672429731908) (lf 747675606019481614) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 66528305913909) (lf 9002749776382260445198) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 120407060603027) (lf 3441023) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564735) (lf 9371765731446508404766) (lf 1564735) (lf 1564735)) (node (lf 52232909905995) (lf 1157559255793827878) (lf 52232909905995) (lf 52232909905995)) (node (lf 69827377979499) (lf 9224119719063502241818) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 98967590600869) (lf 1080958476085461027) (lf 98967590600869) (lf 98967590600869)) (node (lf 1026937276696404162) (lf 9371783754641110941742) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 14967070879) (lf 1126035157578367094) (lf 14967070879) (lf 14967070879)) (node (lf 3162371) (lf 9224471005331995918372) (lf 3162371) (lf 3162371)))) (node (node (node (lf 42333143965709) (lf 3359023) (lf 9224480033421971603530) (lf 42333143965709)) (node (lf 11879702695) (lf 7600878292670588829712) (lf 11879702695) (lf 11879702695)) (node (lf 14027448463) (lf 141301337702433) (lf 14027448463) (lf 14027448463)) (node (lf 68727060930667) (lf 693631315676971020) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1728659) (lf 3342691) (lf 1728659) (lf 1728659)) (node (lf 8120639541) (lf 6862972507520915324956) (lf 8120639541) (lf 8120639541)) (node (lf 16443482325) (lf 1157552657113350158) (lf 16443482325) (lf 16443482325)) (node (lf 139104664330421) (lf 9530343438) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10478164998020239958042) (lf 900799095143424016) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12819292319) (lf 9150503881753393463326) (lf 12819292319) (lf 12819292319)) (node (lf 138003676356819) (lf 17248878696) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204578857147) (lf 9076707896060143026202) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 1035927981531660455) (lf 1080963973643681827) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 57729259970569) (lf 9371846809433940754486) (lf 57729259970569) (lf 57729259970569)) (node (lf 1827033) (lf 6124958618387998687240) (lf 1827033) (lf 1827033)) (node (lf 3547567) (lf 909818391442309158) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 286731) (lf 3326217) (lf 945847188461338662) (lf 286731)) (node (lf 26940786663461) (lf 1135009369000722467) (lf 26940786663461) (lf 26940786663461)) (node (lf 119310502109321) (lf 9371900852629469298742) (lf 119310502109321) (lf 119310502109321)) (node (lf 1810641) (lf 639585921125171208) (lf 1810641) (lf 1810641))) (node (node (lf 81000834017446539126980612) (lf 3359035) (lf 9076897078030818508882) (lf 81000834017446539126980612)) (node (lf 12819226767) (lf 7896107262643771342864) (lf 12819226767) (lf 12819226767)) (node (lf 1712209) (lf 1157502079175065608) (lf 1712209) (lf 1712209)) (node (lf 59930564993069) (lf 7453223273088327909388) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 12147990675) (lf 3178861) (lf 12147990675) (lf 12147990675)) (node (lf 12416639145) (lf 7896026204447548293148) (lf 12416639145) (lf 12416639145)) (node (lf 7986683991) (lf 1157559254183215118) (lf 7986683991) (lf 7986683991)) (node (lf 9150688575524852891828) (lf 7748515294555805351950) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 103914386186381) (lf 1116971880478433296) (lf 103914386186381) (lf 103914386186381)) (node (lf 9371806279240076607646) (lf 8043744273325080887326) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 138003407855819) (lf 16375619700) (lf 138003407855819) (lf 138003407855819)) (node (lf 1144052860663316666) (lf 1044919783193903130) (lf 1144052860663316666) (lf 1144052860663316666)))) (node (node (node (lf 1122313) (lf 3522833) (lf 134153572876356) (lf 1122313)) (node (lf 101716168335497) (lf 1144026468625399884) (lf 101716168335497) (lf 101716168335497)) (node (lf 58829040082955) (lf 8043735281518988918842) (lf 58829040082955) (lf 58829040082955)) (node (lf 1990851) (lf 9076536749378697986056) (lf 1990851) (lf 1990851))) (node (node (lf 43432789811215) (lf 3211591) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879702697) (lf 6862900447727854010392) (lf 11879702697) (lf 11879702697)) (node (lf 16174948557) (lf 141296371859464) (lf 16174948557) (lf 16174948557)) (node (lf 17114456239) (lf 134149814779916) (lf 17114456239) (lf 17114456239))) (node (node (lf 152837887868952) (lf 3211639) (lf 152837887868952) (lf 152837887868952)) (node (lf 138001394393243) (lf 8043735265026314502172) (lf 138001394393243) (lf 138001394393243)) (node (lf 135254830145746) (lf 1157559254988521498) (lf 135254830145746) (lf 135254830145746)) (node (lf 140204310421687) (lf 9224317870850037137422) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 122606218076303) (lf 878304192388087836) (lf 122606218076303) (lf 122606218076303)) (node (lf 2105533) (lf 9150422822457658785832) (lf 2105533) (lf 2105533)) (node (lf 6241820701) (lf 1157560357318737988) (lf 6241820701) (lf 6241820701)) (node (lf 9445872513900345000124) (lf 107763145932836) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 92919001325703) (lf 3375389) (lf 135255500439656) (lf 92919001325703)) (node (lf 12550791341) (lf 1135039060579942512) (lf 12550791341) (lf 12550791341)) (node (lf 59928820162635) (lf 9372062992111659581512) (lf 59928820162635) (lf 59928820162635)) (node (lf 66528037642313) (lf 135249057988616) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 96217938911367) (lf 3359055) (lf 96217938911367) (lf 96217938911367)) (node (lf 12416622757) (lf 7896107267041817853976) (lf 12416622757) (lf 12416622757)) (node (lf 8929188018558074372242) (lf 945844441829752844) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1153054011328954544) (lf 693632415188598798) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 50029725442059) (lf 3277179) (lf 50029725442059) (lf 50029725442059)) (node (lf 8389107741) (lf 6862972508620426952734) (lf 8389107741) (lf 8389107741)) (node (lf 14564368585) (lf 11140382753) (lf 14564368585) (lf 14564368585)) (node (lf 113643749955258445145505848) (lf 9002749782979330211866) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 319523) (lf 963877533244899358) (lf 319523) (lf 319523)) (node (lf 1459212463857270853) (lf 8043618180232095678508) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6376087631) (lf 127554154233960) (lf 6376087631) (lf 6376087631)) (node (lf 140204310257855) (lf 8560235096289913225252) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 5033287691) (lf 3211559) (lf 1107993268392394820) (lf 5033287691)) (node (lf 12684992653) (lf 6346391609265000529936) (lf 12684992653) (lf 12684992653)) (node (lf 8117504253868195217548) (lf 9150666042126304673878) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132506789159081) (lf 6051171644292049518604) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 114908697059469) (lf 3408225) (lf 114908697059469) (lf 114908697059469)) (node (lf 1107989974287311014) (lf 7895918118056491204636) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 121510330785989) (lf 10805690382) (lf 121510330785989) (lf 121510330785989)) (node (lf 1675407238955171892) (lf 7453232281387094294542) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 120409073868947) (lf 107212852977692) (lf 120409073868947) (lf 120409073868947)) (node (lf 4228309039) (lf 7896044219945569435678) (lf 4228309039) (lf 4228309039)) (node (lf 50033349713947) (lf 17248583748) (lf 50033349713947) (lf 50033349713947)) (node (lf 69827243499579) (lf 10335649818) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 30239724216359) (lf 981880382318559267) (lf 30239724216359) (lf 30239724216359)) (node (lf 21878128712) (lf 9372080992216517935150) (lf 21878128712) (lf 21878128712)) (node (lf 14966972575) (lf 76974940848136) (lf 14966972575) (lf 14966972575)) (node (lf 3252619) (lf 11140956198) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597587) (lf 3293453) (lf 9003056034351061729318) (lf 1597587)) (node (lf 57728185999399) (lf 954873077803057187) (lf 57728185999399) (lf 57728185999399)) (node (lf 1044953874766045380) (lf 9298122883533751631926) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 2105561) (lf 84671522357256) (lf 2105561) (lf 2105561))) (node (node (lf 112711552868493) (lf 3440961) (lf 1108013059601694824) (lf 112711552868493)) (node (lf 11745419407) (lf 8043744265628499492880) (lf 11745419407) (lf 11745419407)) (node (lf 5436465169) (lf 738678858701897736) (lf 5436465169) (lf 5436465169)) (node (lf 68726792233005) (lf 7453232280287582666764) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14295474329) (lf 3309933) (lf 14295474329) (lf 14295474329)) (node (lf 12416622745) (lf 7600896313666168111132) (lf 12416622745) (lf 12416622745)) (node (lf 712787) (lf 738678859909857306) (lf 712787) (lf 712787)) (node (lf 69827109511255) (lf 9076680867865308987406) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 14832345229) (lf 783709901133471768) (lf 14832345229) (lf 14832345229)) (node (lf 1056831) (lf 9298140884738121613342) (lf 1056831) (lf 1056831)) (node (lf 9224371956933029675210) (lf 16778215457) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727732084845) (lf 1098962979259252762) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 40133852209157) (lf 3326231) (lf 127556905664586) (lf 40133852209157)) (node (lf 128104984289445) (lf 1117005965339246627) (lf 128104984289445) (lf 128104984289445)) (node (lf 58829979607051) (lf 9298140900131284402234) (lf 58829979607051) (lf 58829979607051)) (node (lf 15638241445) (lf 7453232278088559411208) (lf 15638241445) (lf 15638241445))) (node (node (lf 43433863536651) (lf 3342663) (lf 43433863536651) (lf 43433863536651)) (node (lf 11879686289) (lf 7895918115857467949080) (lf 11879686289) (lf 11879686289)) (node (lf 16174948497) (lf 725157614727577612) (lf 16174948497) (lf 16174948497)) (node (lf 139654084542638) (lf 7748515293456293724172) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 1253401) (lf 3342711) (lf 1253401) (lf 1253401)) (node (lf 16845856923) (lf 9298140883638609985564) (lf 16845856923) (lf 16845856923)) (node (lf 8120901719) (lf 11007172644) (lf 8120901719) (lf 8120901719)) (node (lf 9372063017957968363734) (lf 1107963581578444814) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 8191210140627843104910) (lf 1080949679992365084) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1450145) (lf 7896134297435675148328) (lf 1450145) (lf 1450145)) (node (lf 14832853205) (lf 111061479817290) (lf 14832853205) (lf 14832853205)) (node (lf 69827243728959) (lf 11006738468) (lf 69827243728959) (lf 69827243728959)))) (node (node (node (lf 110511187435657) (lf 3490077) (lf 16778215532) (lf 110511187435657)) (node (lf 1523884) (lf 1144052852273938467) (lf 1523884) (lf 1523884)) (node (lf 44535388872717) (lf 9371909871923351961676) (lf 44535388872717) (lf 44535388872717)) (node (lf 1621361844068098120) (lf 9076680864566774104072) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 783713206245908614) (lf 3195219) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 16443220149) (lf 9372026936926361485336) (lf 16443220149) (lf 16443220149)) (node (lf 48933972369477) (lf 141296640294924) (lf 48933972369477) (lf 48933972369477)) (node (lf 16846348531) (lf 6125057700878335901710) (lf 16846348531) (lf 16846348531))) (node (node (lf 50031738740763) (lf 3441021) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980091067) (lf 8043591150937750011934) (lf 16980091067) (lf 16980091067)) (node (lf 14564270233) (lf 882796797234806822) (lf 14564270233) (lf 14564270233)) (node (lf 136905775456441) (lf 7231871359099246788634) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10773132750418941878306) (lf 927833887449874467) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1459212463857246212) (lf 9150548925446248644652) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 6376054815) (lf 1126027460996972648) (lf 6376054815) (lf 6376054815)) (node (lf 1056893) (lf 9224317882944665042980) (lf 1056893) (lf 1056893)))) (node (node (node (lf 42332338626571) (lf 3424553) (lf 9002956974950468698186) (lf 42332338626571)) (node (lf 11142112670088899641358) (lf 7600770206279531741200) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 990906280989720716) (lf 9372026973210245202010) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 8855486620552901755048) (lf 7453124193896525578252) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 114908697043081) (lf 3514795) (lf 114908697043081) (lf 114908697043081)) (node (lf 135252682399910) (lf 9297870667660967264284) (lf 135252682399910) (lf 135252682399910)) (node (lf 14295916741) (lf 1157532865903755278) (lf 14295916741) (lf 14295916741)) (node (lf 134706483601589) (lf 9002758783581515202574) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 981886983818403986) (lf 684626310546522128) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8523341871) (lf 9297996769550045495326) (lf 8523341871) (lf 8523341871)) (node (lf 104576584825608357357895706) (lf 17248632906) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 13946297033705294348346) (lf 7748515301152875118618) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 100617059377319) (lf 900819985864507427) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436416069) (lf 9372026952319524274228) (lf 5436416069) (lf 5436416069)) (node (lf 778321) (lf 8559919828922833928200) (lf 778321) (lf 778321)) (node (lf 3318163) (lf 7453367402570055188518) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 4630585349) (lf 3244303) (lf 1107976775717978150) (lf 4630585349)) (node (lf 89464347826477860678582280) (lf 1144024264971190307) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1044953874766045320) (lf 9372026953419035902006) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 9445732885817342951584) (lf 693629116653715464) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 112161729937549) (lf 3547567) (lf 9224480049914646020200) (lf 112161729937549)) (node (lf 7583703087) (lf 5829873772398985314328) (lf 7583703087) (lf 7583703087)) (node (lf 7583965257) (lf 1157532865501102088) (lf 7583965257) (lf 7583965257)) (node (lf 13429788191944845393964) (lf 9002758782482003574796) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 116558702772370) (lf 3441009) (lf 116558702772370) (lf 116558702772370)) (node (lf 16711622809) (lf 9150422815860589019164) (lf 16711622809) (lf 16711622809)) (node (lf 974935) (lf 17248239642) (lf 974935) (lf 974935)) (node (lf 1684415537923154006) (lf 909805197302775822) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 4228112411) (lf 981891931351760920) (lf 4228112411) (lf 4228112411)) (node (lf 1564861) (lf 7379517376979811090472) (lf 1564861) (lf 1564861)) (node (lf 9224362949183415074970) (lf 909834885526011972) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 68727329366109) (lf 9224480007033692536858) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 40134926016521) (lf 3473689) (lf 137452510462026) (lf 40134926016521)) (node (lf 128104984289417) (lf 1135023662652096547) (lf 128104984289417) (lf 128104984289417)) (node (lf 12175328519691929477130) (lf 9372080998813587701818) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 1099005867796758692) (lf 9076545756577952743432) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 9961593105863934074890) (lf 3195211) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 16174686353) (lf 7895963151853741735960) (lf 16174686353) (lf 16174686353)) (node (lf 185823237144659) (lf 1157515273583230988) (lf 185823237144659) (lf 185823237144659)) (node (lf 62129722695729) (lf 1125976880844734476) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14564139161) (lf 3449251) (lf 14564139161) (lf 14564139161)) (node (lf 4094124077) (lf 6862945487022662680606) (lf 4094124077) (lf 4094124077)) (node (lf 5973385241) (lf 945846092506480676) (lf 5973385241) (lf 5973385241)) (node (lf 9372063017957162926262) (lf 9224480000436622770190) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 270365) (lf 878300893987373086) (lf 270365) (lf 270365)) (node (lf 1614019) (lf 9298140890235679752232) (lf 1614019) (lf 1614019)) (node (lf 14832804045) (lf 1107996569813041226) (lf 14832804045) (lf 14832804045)) (node (lf 14093889002893577273406) (lf 7453367401470543560740) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 900803498022609030) (lf 3522847) (lf 7748542345840383574084) (lf 900803498022609030)) (node (lf 59927477723173) (lf 6715299469142098378768) (lf 59927477723173) (lf 59927477723173)) (node (lf 100344827939109294114897932) (lf 9150666037728258162766) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136904835915945) (lf 9224281838754483224584) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 927837191354310790) (lf 3342675) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 3825655847) (lf 6346391615862070296604) (lf 3825655847) (lf 3825655847)) (node (lf 64327135158341) (lf 725164211931660302) (lf 64327135158341) (lf 64327135158341)) (node (lf 2007157) (lf 7748371179367729233934) (lf 2007157) (lf 2007157))) (node (node (lf 10404369013426366930954) (lf 3359103) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12684992669) (lf 7896026205547059920926) (lf 12684992669) (lf 12684992669)) (node (lf 51133398278171) (lf 1044926383820439590) (lf 51133398278171) (lf 51133398278171)) (node (lf 9445854497302006923448) (lf 747682207786909722) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 99517413531813) (lf 927836086473162787) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412670172896167502018) (lf 7896026214343152943150) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14967070935) (lf 141303753916524) (lf 14967070935) (lf 14967070935)) (node (lf 2105597) (lf 1107975676206350372) (lf 2105597) (lf 2105597)))) (node (node (node (lf 24740152582149) (lf 3391789) (lf 9224416983027188301898) (lf 24740152582149)) (node (lf 11879702695) (lf 9297915697060171284496) (lf 11879702695) (lf 11879702695)) (node (lf 12322848423588720623630) (lf 9372081028500401651824) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 8255283307) (lf 6125012663782550487052) (lf 8255283307) (lf 8255283307))) (node (node (lf 7674638256168252850312) (lf 3228003) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3825655833) (lf 9371702679952213475356) (lf 3825655833) (lf 3825655833)) (node (lf 16443449557) (lf 1157536164438687758) (lf 16443449557) (lf 16443449557)) (node (lf 136905641074869) (lf 111060204470286) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 51129237069837) (lf 774698303698001936) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819325087) (lf 8043681222930297585694) (lf 12819325087) (lf 12819325087)) (node (lf 138003542139083) (lf 17248698450) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067229371) (lf 9224254827052323602458) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 127004935774343) (lf 963877534855512118) (lf 127004935774343) (lf 127004935774343)) (node (lf 7047094345) (lf 7896107283534492270646) (lf 7047094345) (lf 7047094345)) (node (lf 1056857) (lf 9224002615577585745928) (lf 1056857) (lf 1056857)) (node (lf 3449251) (lf 9224254833649393369126) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 9597689991) (lf 3408145) (lf 111063828348996) (lf 9597689991)) (node (lf 92919941079177) (lf 1080976068271767587) (lf 92919941079177) (lf 92919941079177)) (node (lf 58829174317131) (lf 8043681238323460374586) (lf 58829174317131) (lf 58829174317131)) (node (lf 1990885) (lf 7231862342004387381256) (lf 1990885) (lf 1990885))) (node (node (lf 17043571204107) (lf 3260741) (lf 17043571204107) (lf 17043571204107)) (node (lf 3288670225) (lf 7895909108658213191704) (lf 3288670225) (lf 3288670225)) (node (lf 14027448521) (lf 945844441561317384) (lf 14027448521) (lf 14027448521)) (node (lf 16174932143) (lf 111060070252556) (lf 16174932143) (lf 16174932143))) (node (node (lf 3691241497) (lf 3539313) (lf 3691241497) (lf 3691241497)) (node (lf 67624193450011) (lf 9371846795140289593372) (lf 67624193450011) (lf 67624193450011)) (node (lf 122060287959250) (lf 1157540563290570778) (lf 122060287959250) (lf 122060287959250)) (node (lf 140204444672215) (lf 8560235084195285319694) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 6375596047) (lf 878294296783290396) (lf 6375596047) (lf 6375596047)) (node (lf 2105535) (lf 9371765736944066543656) (lf 2105535) (lf 2105535)) (node (lf 8389369947) (lf 107760797450308) (lf 8389369947) (lf 8389369947)) (node (lf 114852675792889672121417788) (lf 7748380198661611896868) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 9740205152083657170948) (lf 3244315) (lf 135254024044626) (lf 9740205152083657170948)) (node (lf 8560081976655523119240) (lf 1135026961187029027) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 113263389532354) (lf 9150512912042392404040) (lf 113263389532354) (lf 113263389532354)) (node (lf 2023655) (lf 115457848393736) (lf 2023655) (lf 2023655))) (node (node (lf 113809185431687) (lf 3342667) (lf 113809185431687) (lf 113809185431687)) (node (lf 1387141674337476644) (lf 7600878297068635340824) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 120410819158163) (lf 17248124940) (lf 120410819158163) (lf 120410819158163)) (node (lf 13577380161131920359472) (lf 84671925010446) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 17044376608779) (lf 3162491) (lf 17044376608779) (lf 17044376608779)) (node (lf 4094074909) (lf 6862963501421172195358) (lf 4094074909) (lf 4094074909)) (node (lf 14564384981) (lf 1157559255659610148) (lf 14564384981) (lf 14564384981)) (node (lf 66528440393817) (lf 7453223280784909303834) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1319069) (lf 918821190502735902) (lf 1319069) (lf 1319069)) (node (lf 46734412161093) (lf 9372062974519473537064) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832738461) (lf 141301337915474) (lf 14832738461) (lf 14832738461)) (node (lf 17114816703) (lf 909817291930681380) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 1006739467) (lf 3260709) (lf 9076743947946906239044) (lf 1006739467)) (node (lf 11879686309) (lf 6715317483540607893520) (lf 11879686309) (lf 11879686309)) (node (lf 112713566560397) (lf 9371909876321398472788) (lf 112713566560397) (lf 112713566560397)) (node (lf 136904835899561) (lf 9224416946743304585224) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 82209907429036952849072136) (lf 3359067) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 7986405415) (lf 7379409283991684235292) (lf 7986405415) (lf 7986405415)) (node (lf 12544308438262711230546) (lf 747686058359308302) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 68727329169461) (lf 9076536752677232869390) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 120409073885339) (lf 3473791) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228341815) (lf 7379535385880762466334) (lf 4228341815) (lf 4228341815)) (node (lf 52232909905947) (lf 1107976778603741222) (lf 52232909905947) (lf 52232909905947)) (node (lf 69827377979483) (lf 107762474844186) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 125355869667493) (lf 1135001672419213347) (lf 125355869667493) (lf 125355869667493)) (node (lf 1026937276964839618) (lf 7600959373956556062766) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 14967038159) (lf 5239505895649074839560) (lf 14967038159) (lf 14967038159)) (node (lf 3187075) (lf 107763280150566) (lf 3187075) (lf 3187075)))) (node (node (node (lf 42334217707533) (lf 3457327) (lf 1044950569519480914) (lf 42334217707533)) (node (lf 11879702671) (lf 7896026197850478526480) (lf 11879702671) (lf 11879702671)) (node (lf 14966972619) (lf 141302814277665) (lf 14966972619) (lf 14966972619)) (node (lf 62129722712141) (lf 9224065668171392303116) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 14161240211) (lf 3178857) (lf 14161240211) (lf 14161240211)) (node (lf 3825541145) (lf 8043564128240474112028) (lf 3825541145) (lf 3825541145)) (node (lf 16443416773) (lf 78072573599758) (lf 16443416773) (lf 16443416773)) (node (lf 134705544077493) (lf 134149948997646) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 85837127663781805736280076) (lf 918813493921341456) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 17114325175) (lf 9371864810638310735902) (lf 17114325175) (lf 17114325175)) (node (lf 122610245066907) (lf 1319020) (lf 122610245066907) (lf 122610245066907)) (node (lf 140204578660539) (lf 8560235090792355086362) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1035923583082487942) (lf 1135007169977434147) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 99135754527527676485861384) (lf 7896125297933001785398) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1827025) (lf 78074452492296) (lf 1827025) (lf 1827025)) (node (lf 3383707) (lf 9002920926362240368678) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 141839281766404) (lf 3178765) (lf 9076743931454231822374) (lf 141839281766404)) (node (lf 31338833174565) (lf 1144016568389681187) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595131529) (lf 8043744286519220420662) (lf 128106595131529) (lf 128106595131529)) (node (lf 2105565) (lf 9224011622776840503304) (lf 2105565) (lf 2105565))) (node (node (lf 81000834017453136196747268) (lf 3350935) (lf 9224471030620763357266) (lf 81000834017453136196747268)) (node (lf 1564847) (lf 9150485859658302554128) (lf 1564847) (lf 1564847)) (node (lf 5436465229) (lf 725157614459142152) (lf 5436465229) (lf 5436465229)) (node (lf 68727060930637) (lf 7748371178268217606156) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14295474323) (lf 3195245) (lf 14295474323) (lf 14295474323)) (node (lf 12416639129) (lf 8043600157037493141532) (lf 12416639129) (lf 12416639129)) (node (lf 729175) (lf 1107974028549603342) (lf 729175) (lf 729175)) (node (lf 9298262528114529304756) (lf 8560172033800502018062) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 121506572230797) (lf 1134986279256350736) (lf 121506572230797) (lf 121506572230797)) (node (lf 516157) (lf 9298122870339612098590) (lf 516157) (lf 516157)) (node (lf 120410684874907) (lf 17248977012) (lf 120410684874907) (lf 120410684874907)) (node (lf 1135045111048782010) (lf 9003056027753991962650) (lf 1135045111048782010) (lf 1135045111048782010)))) (node (node (node (lf 13745036271621) (lf 3211543) (lf 135253084520516) (lf 13745036271621)) (node (lf 128105521160359) (lf 963883575726948387) (lf 128105521160359) (lf 128105521160359)) (node (lf 58829979639883) (lf 8043744288718243676218) (lf 58829979639883) (lf 58829979639883)) (node (lf 133056343867586) (lf 9224110701968642834440) (lf 133056343867586) (lf 133056343867586))) (node (node (lf 43433863553039) (lf 3227975) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879702673) (lf 7379409281792660979736) (lf 11879702673) (lf 11879702673)) (node (lf 14027432081) (lf 1157559253780561928) (lf 14027432081) (lf 14027432081)) (node (lf 139654084739278) (lf 135249326424076) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 152837888065560) (lf 3252619) (lf 152837888065560) (lf 152837888065560)) (node (lf 12819325083) (lf 8043744272225569259548) (lf 12819325083) (lf 12819325083)) (node (lf 1777753) (lf 1107974029354909722) (lf 1777753) (lf 1777753)) (node (lf 135805995245751) (lf 1044913186124136462) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 855771900802187406) (lf 918820090991108124) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1515697) (lf 7600959370658021179432) (lf 1515697) (lf 1515697)) (node (lf 8389369933) (lf 1126007669787672644) (lf 8389369933) (lf 8389369933)) (node (lf 1153060609606779068) (lf 111061680865316) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 110511187370119) (lf 3391773) (lf 137454523727976) (lf 110511187370119)) (node (lf 12483674284) (lf 1144046255204073507) (lf 12483674284) (lf 12483674284)) (node (lf 59928551710789) (lf 9372081006510169096264) (lf 59928551710789) (lf 59928551710789)) (node (lf 66528037642281) (lf 137448081276936) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 113810124955783) (lf 3440975) (lf 113810124955783) (lf 113810124955783)) (node (lf 134702591025317) (lf 9371846792941266337816) (lf 134702591025317) (lf 134702591025317)) (node (lf 8929206032956583854226) (lf 1157540562351046668) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577896691) (lf 9002704740385986658318) (lf 16577896691) (lf 16577896691))) (node (node (lf 50031738724379) (lf 3309947) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107381) (lf 7379481342685233922078) (lf 12685107381) (lf 12685107381)) (node (lf 16711885013) (lf 11141390374) (lf 16711885013) (lf 16711885013)) (node (lf 113643749955257345633878072) (lf 9076536759274302636058) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1351717) (lf 981871586225446942) (lf 1351717) (lf 1351717)) (node (lf 11953868503918762827780) (lf 9371864818334892130348) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 8523604059) (lf 141302814310504) (lf 8523604059) (lf 8523604059)) (node (lf 9445881521099733975230) (lf 945846088949710884) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 5033385995) (lf 3260711) (lf 1126007667170312260) (lf 5033385995)) (node (lf 103915460010125) (lf 6715326490739862650896) (lf 103915460010125) (lf 103915460010125)) (node (lf 936861435992506508) (lf 9372026971011221946454) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 136904835670185) (lf 6124958620587021942796) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 97316511015049) (lf 3440993) (lf 97316511015049) (lf 97316511015049)) (node (lf 135252682408119) (lf 8043492070646436053020) (lf 135252682408119) (lf 135252682408119)) (node (lf 134705007206611) (lf 9530515470) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905641320629) (lf 7748380186566983991310) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 837756402579759250) (lf 107212987195422) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4228309023) (lf 8043618172535514284062) (lf 4228309023) (lf 4228309023)) (node (lf 67626072694811) (lf 13556596769) (lf 67626072694811) (lf 67626072694811)) (node (lf 13946306041455445885018) (lf 134150754304026) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 1324083581899038754) (lf 981891932828155950) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 21878194248) (lf 9371765743541136310324) (lf 21878194248) (lf 21878194248)) (node (lf 17114587295) (lf 7231754255613330292744) (lf 17114587295) (lf 17114587295)) (node (lf 3260675) (lf 134151559610406) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 13020315782) (lf 3326221) (lf 9076843010646034153510) (lf 13020315782)) (node (lf 57727112241161) (lf 981894683016511560) (lf 57727112241161) (lf 57727112241161)) (node (lf 972891882211803272) (lf 9371909859828724056118) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1777825) (lf 7231817306008113594376) (lf 1777825) (lf 1777825))) (node (node (lf 112711552966797) (lf 3473729) (lf 1126027458379612264) (lf 112711552966797)) (node (lf 3288719405) (lf 9298122862643030704144) (lf 3288719405) (lf 3288719405)) (node (lf 5436448841) (lf 747686057956655112) (lf 5436448841) (lf 5436448841)) (node (lf 13429788193594314408012) (lf 7748380185467472363532) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 14295670937) (lf 3342701) (lf 14295670937) (lf 14295670937)) (node (lf 16711622837) (lf 7822257242551085383708) (lf 16711622837) (lf 16711622837)) (node (lf 7986667603) (lf 747686059164614682) (lf 7986667603) (lf 7986667603)) (node (lf 69827109511223) (lf 9224254820455253835790) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 8117414157133615939724) (lf 918817891967852568) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 499761) (lf 9371927861033094037534) (lf 499761) (lf 499761)) (node (lf 8191345281055680184474) (lf 16778535034) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727732084829) (lf 1107970178648211482) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 40134925950981) (lf 3375385) (lf 13556875338) (lf 40134925950981)) (node (lf 101716168319113) (lf 1135020364117164067) (lf 101716168319113) (lf 101716168319113)) (node (lf 12175328519692063703115) (lf 9371927876426256826426) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 16443547845) (lf 7748380183268449107976) (lf 16443547845) (lf 16443547845))) (node (node (lf 43433863667727) (lf 3457353) (lf 43433863667727) (lf 43433863667727)) (node (lf 16174686381) (lf 8043492068447412797464) (lf 16174686381) (lf 16174686381)) (node (lf 1728595) (lf 1157503178955145228) (lf 1728595) (lf 1728595)) (node (lf 139653413453998) (lf 9224254819355742208012) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 10330573028833030774792) (lf 3375481) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1126004373065261210) (lf 9371927859933582409756) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973401625) (lf 11006910500) (lf 5973401625) (lf 5973401625)) (node (lf 9372063017957968363702) (lf 1125977980356362254) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 999903581619609742) (lf 1134992876326117404) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 2105521) (lf 8855364989270316662824) (lf 2105521) (lf 2105521)) (node (lf 14832853197) (lf 141300801044554) (lf 14832853197) (lf 14832853197)) (node (lf 14093889002893577470046) (lf 134151425392676) (lf 14093889002893577470046) (lf 14093889002893577470046)))) (node (node (node (lf 110512261177481) (lf 3522845) (lf 135256305746036) (lf 110512261177481)) (node (lf 1523886) (lf 1144052856904466556) (lf 1523886) (lf 1523886)) (node (lf 59929625468997) (lf 9372026965513663807564) (lf 59929625468997) (lf 59929625468997)) (node (lf 1621357445551554600) (lf 9224254817156718952456) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 927828394321764486) (lf 3227987) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 16443154597) (lf 9372062965723380514840) (lf 16443154597) (lf 16443154597)) (node (lf 64327403610195) (lf 1098966829160628236) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577880275) (lf 90169483231246) (lf 16577880275) (lf 16577880275))) (node (node (lf 50031738707979) (lf 3473789) (lf 50031738707979) (lf 50031738707979)) (node (lf 12685058221) (lf 6863008537417445982238) (lf 12685058221) (lf 12685058221)) (node (lf 16711884953) (lf 909818394999078950) (lf 16711884953) (lf 16711884953)) (node (lf 136905775325369) (lf 7453232287984164061210) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10773096719422698307588) (lf 954855485616750627) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 117111747322053) (lf 9372026947921477763116) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523604047) (lf 134151224066156) (lf 8523604047) (lf 8523604047)) (node (lf 1056889) (lf 9003056033251550101540) (lf 1056889) (lf 1056889)))) (node (node (node (lf 42333143932939) (lf 3457321) (lf 9076743951245441122378) (lf 42333143932939)) (node (lf 1360121175547961382) (lf 7895918111459421437968) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 1695823) (lf 9372081016405773746266) (lf 1695823) (lf 1695823)) (node (lf 9150634525732254580904) (lf 7748272099076415275020) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 114910844559497) (lf 3539297) (lf 114910844559497) (lf 114910844559497)) (node (lf 1515577) (lf 9371657643955939688476) (lf 1515577) (lf 1515577)) (node (lf 16443416787) (lf 909805195020738574) (lf 16443416787) (lf 16443416787)) (node (lf 139104933028053) (lf 9076545759876487626766) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 981886983952621714) (lf 702640709056036880) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8523341855) (lf 9371783745845017919518) (lf 8523341855) (lf 8523341855)) (node (lf 121510733439179) (lf 14093533217) (lf 121510733439179) (lf 121510733439179)) (node (lf 13946306040904549089338) (lf 8560172040397571784730) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 96218610196615) (lf 918834384642424867) (lf 96218610196615) (lf 96218610196615)) (node (lf 5973286981) (lf 9372080995515052818484) (lf 5973286981) (lf 5973286981)) (node (lf 761945) (lf 630578721870413832) (lf 761945) (lf 761945)) (node (lf 3326211) (lf 7748515307749944885286) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 2483134469) (lf 3293455) (lf 1125991174495895590) (lf 2483134469)) (node (lf 89464347826477860678565896) (lf 927853678659469347) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8560262142083443753096) (lf 9298276005921082507318) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 876579) (lf 9076491713382424199176) (lf 876579) (lf 876579))) (node (node (lf 112161730035853) (lf 3178821) (lf 1126035154961088620) (lf 112161730035853)) (node (lf 3288703017) (lf 6715317487938654404632) (lf 3288703017) (lf 3288703017)) (node (lf 5436416017) (lf 909801896485855240) (lf 5436416017) (lf 5436416017)) (node (lf 17114734823) (lf 9076545758776975998988) (lf 17114734823) (lf 17114734823))) (node (node (lf 116560313385106) (lf 3457393) (lf 116560313385106) (lf 116560313385106)) (node (lf 9150418326558640242840) (lf 9297996768450533867548) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 135804250415315) (lf 882794047985975322) (lf 135804250415315) (lf 135804250415315)) (node (lf 1684415537923153974) (lf 9002920913168100835342) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 6375596059) (lf 1134990677302861848) (lf 6375596059) (lf 6375596059)) (node (lf 1564857) (lf 7896026211044618059816) (lf 1564857) (lf 1564857)) (node (lf 9224371956382669815962) (lf 1044942876494856260) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329366077) (lf 91270471270436) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 40134926082057) (lf 3490073) (lf 127557442535506) (lf 40134926082057)) (node (lf 128105521160329) (lf 1144030862041055267) (lf 128105521160329) (lf 128105521160329)) (node (lf 12175328519692063694858) (lf 7600977402648716738632) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1908967) (lf 9224119709167897591816) (lf 1908967) (lf 1908967))) (node (node (lf 9961593105864873598986) (lf 3244363) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1482805) (lf 9371702677753190219800) (lf 1482805) (lf 1482805)) (node (lf 185823505580115) (lf 747686058225090572) (lf 185823505580115) (lf 185823505580115)) (node (lf 13577380161132188991568) (lf 9224470992137856385036) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 119309428007049) (lf 3473785) (lf 119309428007049) (lf 119309428007049)) (node (lf 4094124061) (lf 7379454321087469649950) (lf 4094124061) (lf 4094124061)) (node (lf 8120901705) (lf 1044925284308811812) (lf 8120901705) (lf 8120901705)) (node (lf 9372058511608756486326) (lf 6125057707475405668378) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 270361) (lf 837756396002107422) (lf 270361) (lf 270361)) (node (lf 1663171) (lf 9298239969427482083368) (lf 1663171) (lf 1663171)) (node (lf 16980353237) (lf 1157560357721391178) (lf 16980353237) (lf 16980353237)) (node (lf 14093889002893308837950) (lf 7748515306650433257508) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 900812294115631238) (lf 3178789) (lf 909834884116725828) (lf 900812294115631238)) (node (lf 59926403915789) (lf 7526956208386795044880) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724082885) (lf 9372026966613175435342) (lf 114912724082885) (lf 114912724082885)) (node (lf 128108608430249) (lf 8560235080896750436360) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1187857) (lf 3391829) (lf 1187857) (lf 1187857)) (node (lf 7986421815) (lf 6420178592157042720796) (lf 7986421815) (lf 7986421815)) (node (lf 64327403610181) (lf 738678859104550926) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727597867093) (lf 8560027918612425900046) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10404369013426501148682) (lf 3383707) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 16980091053) (lf 8043600158137004769310) (lf 16980091053) (lf 16980091053)) (node (lf 51133398212635) (lf 1157552658723962918) (lf 51133398212635) (lf 51133398212635)) (node (lf 9445854496202495295672) (lf 9002758790178584969242) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 125905692598437) (lf 981879282806915107) (lf 125905692598437) (lf 125905692598437)) (node (lf 954875284611965122) (lf 8043618181331607306286) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14967070927) (lf 137449758998636) (lf 14967070927) (lf 14967070927)) (node (lf 2105593) (lf 1125990074984267812) (lf 2105593) (lf 2105593)))) (node (node (node (lf 42332338626565) (lf 3440941) (lf 1107996566927278154) (lf 42332338626565)) (node (lf 11879702671) (lf 7895990169053459496976) (lf 11879702671) (lf 11879702671)) (node (lf 14027448523) (lf 9372081032898448162936) (lf 14027448523) (lf 14027448523)) (node (lf 7315742795) (lf 84671790792716) (lf 7315742795) (lf 7315742795))) (node (node (lf 7674638256168252833928) (lf 3260771) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8120639543) (lf 7895981168451274506268) (lf 8120639543) (lf 8120639543)) (node (lf 134705007206597) (lf 945844441963970574) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664461525) (lf 115458251046926) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10478020867438799962124) (lf 783705503086960656) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 17114325179) (lf 9150485867354883948574) (lf 17114325179) (lf 17114325179)) (node (lf 138003542139035) (lf 15570575464) (lf 138003542139035) (lf 138003542139035)) (node (lf 139105067032763) (lf 8560199061995336056858) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 100617059360903) (lf 981884780365135907) (lf 100617059360903) (lf 100617059360903)) (node (lf 7047159881) (lf 8855337975369133785142) (lf 7047159881) (lf 7047159881)) (node (lf 106390194915959185433296928) (lf 5682236760618164142088) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3482023) (lf 7748542329347709157414) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 11208302727) (lf 3440913) (lf 115461874925636) (lf 11208302727)) (node (lf 128104447402149) (lf 1117004865827602467) (lf 128104447402149) (lf 128104447402149)) (node (lf 43435877294091) (lf 8855337977568157040698) (lf 43435877294091) (lf 43435877294091)) (node (lf 1876163) (lf 7453223270889304653832) (lf 1876163) (lf 1876163))) (node (node (lf 25839664226315) (lf 3293509) (lf 25839664226315) (lf 25839664226315)) (node (lf 7583703081) (lf 8043483061248158040088) (lf 7583703081) (lf 7583703081)) (node (lf 16174948559) (lf 1157540562082611208) (lf 16174948559) (lf 16174948559)) (node (lf 17114652879) (lf 115458116829196) (lf 17114652879) (lf 17114652879))) (node (node (lf 5838725145) (lf 3178869) (lf 5838725145) (lf 5838725145)) (node (lf 1414197357364871227) (lf 8043699236229295472668) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 1108007568621101266) (lf 1044923634571608090) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 140204444672183) (lf 945833994321805326) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 6375858207) (lf 774704900767768604) (lf 6375858207) (lf 6375858207)) (node (lf 1548473) (lf 7379535391378320605224) (lf 1548473) (lf 1548473)) (node (lf 6241869853) (lf 141300398391364) (lf 6241869853) (lf 6241869853)) (node (lf 114852675792886373586534460) (lf 747687705345048612) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 84122371432583) (lf 3277083) (lf 137453047332946) (lf 84122371432583)) (node (lf 8560118005452542083208) (lf 1135026965952036954) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 119860459299010) (lf 9371909869724328706120) (lf 119860459299010) (lf 119860459299010)) (node (lf 1892519) (lf 127552476479496) (lf 1892519) (lf 1892519))) (node (node (lf 96217938927759) (lf 3391821) (lf 96217938927759) (lf 96217938927759)) (node (lf 11363716799950966136868) (lf 7896026202248525037592) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 120410953375891) (lf 882794047046451212) (lf 120410953375891) (lf 120410953375891)) (node (lf 111225898279994892218925104) (lf 7231817309306648477710) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 32437673631771) (lf 3187075) (lf 32437673631771) (lf 32437673631771)) (node (lf 8389107765) (lf 7527046288075924013086) (lf 8389107765) (lf 8389107765)) (node (lf 14564384969) (lf 1107975679092113444) (lf 14564384969) (lf 14564384969)) (node (lf 66528440393785) (lf 7748371185964799000602) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1319065) (lf 927828389891694622) (lf 1319065) (lf 1319065)) (node (lf 42336097181701) (lf 9372080988917983051816) (lf 42336097181701) (lf 42336097181701)) (node (lf 16980353181) (lf 1157559258746617938) (lf 16980353181) (lf 16980353181)) (node (lf 140204578693311) (lf 9002920925262728740900) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 1812045835) (lf 3309861) (lf 9224317900536851087428) (lf 1812045835)) (node (lf 11879686285) (lf 6862891436130552741904) (lf 11879686285) (lf 11879686285)) (node (lf 121509793849485) (lf 9372026969911710318676) (lf 121509793849485) (lf 121509793849485)) (node (lf 128108474212521) (lf 1098953083654602760) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 82209907429036952849055752) (lf 3539291) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 135802102669479) (lf 7526983236581629083676) (lf 135802102669479) (lf 135802102669479)) (node (lf 12544308438262711230532) (lf 747675612126429198) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1675407239156768852) (lf 9224110705267177717774) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 102815008776339) (lf 3506559) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228341807) (lf 7527109338470707314718) (lf 4228341807) (lf 4228341807)) (node (lf 52232909840411) (lf 1157560355305472038) (lf 52232909840411) (lf 52232909840411)) (node (lf 69827377979451) (lf 111061009776666) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 125356406538405) (lf 1144008871808172067) (lf 125356406538405) (lf 125356406538405)) (node (lf 5839118409) (lf 9150485876150976970798) (lf 5839118409) (lf 5839118409)) (node (lf 17114587351) (lf 5682227753418909384712) (lf 17114587351) (lf 17114587351)) (node (lf 3195139) (lf 111061815083046) (lf 3195139) (lf 3195139)))) (node (node (node (lf 42333143932933) (lf 3506479) (lf 9003056058540317540434) (lf 42333143932933)) (node (lf 12819226791) (lf 9150404794865009737744) (lf 12819226791) (lf 12819226791)) (node (lf 122609439694991) (lf 141303619682337) (lf 122609439694991) (lf 122609439694991)) (node (lf 62129722712109) (lf 6125057699778824273932) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 10537345171) (lf 3211625) (lf 10537345171) (lf 10537345171)) (node (lf 8120639529) (lf 6862999529118679597084) (lf 8120639529) (lf 8120639529)) (node (lf 9003002018649834406084) (lf 88520216379406) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9298276040563618513108) (lf 135249460641806) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10478164998020239958028) (lf 927820693310300176) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12819226783) (lf 7896134291938117009438) (lf 12819226783) (lf 12819226783)) (node (lf 138003676356811) (lf 2105452) (lf 138003676356811) (lf 138003676356811)) (node (lf 138005018534075) (lf 945840591391571994) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 1035927981128999046) (lf 1144021519950659638) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 128107132035269) (lf 9371864823832450269238) (lf 128107132035269) (lf 128107132035269)) (node (lf 2105567) (lf 7231763262812585050120) (lf 2105567) (lf 2105567)) (node (lf 3178761) (lf 9076707902657212792870) (lf 3178761) (lf 3178761)))))))
set_option maxRecDepth 524288 in
private def p43918 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e0a3ffc93f0ffd07ae86a81eaa3731f543e987810b1201d2435c86b21eb43d41f351b781fa003a8dac7d30bc618528d9c2ab03aa08e28d8c7cf0a5a170c2fb51af8a5a1f3c17b83650e220e4c3a2917d11194556251915490eb21d40bf51ad8fa61aa28d5c39d0bfe06b28d4c107001d469e31583dca34b0d5412651798bee45e426f51a38bee1ecc4aa88e2a32f06f48cb51a1877214728cbc5b3232d467e44082c2a33b18cc0ef519b8c5a077a8ccc2450121465e2eb8614a3170ed424e85d7231e462c30a84390a8a0f72362c7d909521b12660c1ef047132fe65f8cc1076546562ff86010765464e1e785b508c946463ec86c4a31f16b42d783dca31b222c1c9518b893a120a8c4c43909052f7607c816696e31a941254b4796e2029c0528b4696e32dc40518bdca30f0ed41ed5171a2e20e4a8c2c0f9022544de89b872c8e631cc43108734a3071b3439651818ff623ba8bfc1ed05c545f63fa893290eb17dc423894b11c9136e2cc84da84b30e4c12c888b129621d226dc5c309b545ee0de85bd011e063a26dc529096217dc26d917991ca45de4a588d691d71fe447585f6a2eb17ec24151738c7a1aa28b8c88912ab255c4aa48279282209a8b7cfcd0aca3f0a8b6c94b110145ae36a82d0a2d3055c467883d924e20f28b3c62b07b5459627e82d0a2c7075413451618cce1d5a65accb519660eca8afc371049d45760df913b0c1a0eca8adc17f058621248acc9351105455e3668626a2ab0f3c20751538d92189a8a8c1d5229f0d3c168514d8c76189a8a5c34f05560eca8a4c1bb034d451e2dd87a8a28b0b1410d81dea283044c8a08118a22f0ed488b467f8cfe209a8a1c63f0c4d45062a4913aa27f18fc0fd513d837e153409c513b837e04e289cc1bb06ea069a409c813128222d289bc6230c82448a89ac67f10c944ce3f288cea26302dc89488a6a25f0d1488f512d8c7a189a895c3b7224544a64938814a24f0edc22051258f7218f439b51238046003a890c0fb001d22164ab88848f6f1f2c3db511f8f9a16ac1c9817f111644764a58846a2371f4435e8393122e246444751198f9a1f44348511789da131a88ac00102ae20fc3f488b9086d444e4678943924e250a888c2630121443e3188626a21b255c4624905927e2412885c2cf03c1442686a81e6a20f23cc30c51058c7a1cca881c867105324444144be18fb21f543e98be517c61a1c5f04ba38c220ec41d7808d01e52e7e3ec87d7174a2e7c3228ba2a1a31b3c8685101986e0f9287fc8e111551f8e3f18006a1fb007406750fb90ae218a87cc19102ad1fb600387eb8fda1faa3f8c7f110d543de43583e921eb1fc4456407583c601d4366863d21a120ee3f088a507d101d63ec87d50fa601d430d861d0d4e1aa43c0878308de09ac2a983190512345467480630326055c05b883b21e725044094d418406082c0ee8d40916f11c445b4da58a1a0fa2632c1c50fb21f5c334866b07d6080c1f281e7186f22ac4708868982718dc3344bcd87d60fc41ec8da497931f643eb86490c96304a03ac7d50fa6362c68a80750d921e042a98bc9186e35b40338bcc986f11bc2a98585197a35d25e4c7d50fa601d436487810aa61f5c37f8d8b038a1f6430685ff0d4e1ab431b826b051235ec6748bc90b0a35d428d850b097223343f08865114a079c1f386490c9631925e4cd7f1af6184430686070bfe163c6b684eb08e23594206846307e2111c61b40759b1634540e287d90fae1f543e98d8700ea35d41dc86d10f021e0c2a985851ada019c31386371af61cec5e686ad048a0a246748d7f08e243145e4868b18a92f366b6846f179a22d43f088a521cb14541f44bcd886e19dc6bf40759b0e362c3ea87d3179a31a43c0862500e931a62a990e4979b12bc6c587d90fae1f543e9860d0bfe1a9c35686210c6e1e0c28d8d7b048a142c39d8c65179a31a4876c6891afd43962378cbd8a16316e1f48bcb89722bde452867f9282233203acd15038a1f643ea87d30f0a1e0431086a70d5211bc1358245051233a46bf80630cfe01d48728d6d116f19dc85347e5924e22da03acd1500c611bc2578d8b0c1a181c2ff83b1074a10fc22e818f197a146c28583e9114a229c3f087e50fbe233440a8007097202dc05a814100ea2bda33fcd870fb212bc6c5860d0c0e17fc27f8d6509aa43b430c851b0a16316c33f8bcaa1e3017c877c3cd0fbb225c3ee87db8fb6001a876c8f70fd22344875c50f096943a613181e0a1cf006c0e950e59ada159468a50e383562d6a430c7f110c143861db845d07b9437e85888caa15f001c85781d291a7238446950dd80fa333286cd0d90c31436e30c84b721b323dc86bc91111a1435630c8865128223ca869c20b03d143463eb87d307560e74171872ea19f186c3ec87d7219b1844306840f0ce5432e0228138a19323dc30c50c781f6431a42bc93f10ad201e49f8806a18f13b408c50c58cee42da851d0a3116d430e3eb87d509de1bfa860c435000e22dc85fc9270fc542f602180f4a177038400e80d0a14f429c21b48bb91c222ea85cc447086942de21a90a7a14e22da85ad0a9116942ce45990b1927e225a857c857127e1f6a856c01d001d42ae47990a992822292853c7e511eb23d430c50a58a3a1cb2851c92711e942864a08864a13f1f643e9909d85061aa284dc1c503d5) (q (ReplayFast.packedGroup 6 0x475c602810f021a2f9c584833f05f61d1c0be893104d21fcc0e3919e980b1ae43e987d718321f546028c1aa3af2d6c35c87d30fb230543eb8c190faa306c5e186891ba2301636c8c0496b71ae43e987d9182a1f5c60c845517f6191424a87d518361f2436a8b5b0c5219a4310870123ae2f0c14d868906861afc48987f312921e7c2d581111611475e5ad86290fae1f543ec84550cd21884380863b0ce61b5435c87d3075e0eac1d291b303aa009413491d723ef01a43e987d9182a1f5c60c845517f6191429b84950f920c043a389330fea05f40db881f1612022454082a101bd05f603487d30fb230543eb8c1908aa2fec32285370faa306c3e491dd02fa1a1c540808d17fd2d6e36a86b90fa61f6460a87d7183211545fd86450a6e1f5460d86110c0e371c344868717862ffc5ad846d00d202340478a81161205f418082fb158230160878be696b713f435cc7d30fb230543eb8c1908aa2fec32287d5183627fc60286d70d720f6c8b3862f1b911ae63ea87d318361f5c60c8c050dae1f6460a845517f61914308860707561ae45ff846d00d247dc8f78dd10d122f0c046808f15022c245ad82ff05f62e748a88be6a3f3011489d51f78c0e18443e987d518361f6460a845517f61ae45ff846d00d21f5c60c864513fe0ebc1d58dc70d122f0c046808f15022c245ad82ff06020bec5ce8ac117ce0754121804523e3040400751ef8fb21f5c3ea86290dfe230631086688d731a1c1de8d9e88ab1f4c3eb8c190fb230543ea8c1b13fe184430686b9004a47bc5ff868708aa301436b8dd1081e22fe31783dc88ab1f4c3ec8c1523de2ffc24887d518361a1c2d386b9004a1f5c60c87c90c2218348f883bb082a190c46091f715020a8435f89130fe622fc22a807b1612044427e8be70db237428fbc7d30fb21ae401291e78c220ec41d780f5017602f435648c18c221ae4012860d082a190c8f883bb0fa61f6460a91ef17fe12443ea8c1b0d0e169c3eb8c1913fe1f248f3806908aa22fc46087f30fee244c4a786bf071e1e7c36c8be723e7042400751e78fa647bc5ff86b9004a18441d883af01ee479c54051f18d720094308860d081d47be35c80250c2218348f7840e82fb1f543e98c1b068a16ac3ec8c1509320a840dc87d718321f241d8817c96b71f543e98c1b068a16ac3ec8c1509320a840dc87d718321f241d886d70a6605f63a3893112661fcc3fa8847103e239c0be80db0bee04ec0cc809b23562d6a8f7c7d30faa306c8f787d718321f241dd83cf180a1b5c29985a323e2190c3a389310fe6235c26f51f18d7200948f2c6110c1a10528e2c28304011ae63e987d718321f6460a87d51836184430683af07561ae43218647173a4714652841704861a24343863317862ffc0ea83cf17ce1c2436c8ca6a38b1f4c3ec8c150fae306435c8647173a1f5460d87c923ca0144024804f15822a040db8499238a2ffc34391e700d2037c41187f912361aea8f3c7d30fb230543ea8c1b0d0e27fc666807b23ed47163e987d9182a1f5c60c86b90c8e2e740278a8100a22b0402491e723ca27fc308860723e211b41e783d123e647145e1807923ef2c248fad1c7001d47163e987d9182a1f5c60c8647173a1f541d783a504d247140ea8708a3e71f543e98c1b0fae306460286d70fb230541d783a5199a3344344870922c62f0a8f8c7d30fb2305424c87d7183214ec0db806923c7037c8f0c81f21c71fd4419812e833f1f543e98c1b0f9217fc1d8839d0b560d142fb817d0726067c09d90e28d731f4c3ec8c150faa306c30886070d721a243438bc317fe47bc8f091e308da01a4046808f15022c240dc82a10b560d14607881d0fe6211c0bf51ef8fa61f5c60c860d07560c048f3913b158147863e987d71832301429987d518361b5c3ec8c150d721a1c5ff868917861f241d783a50e8e24cc3fa881f23c232848ea8ca7150218a415087090dfe303c310826903aa19aa8f0c7d30fae306460285330faa306c36b87c90e8e24dc3fb886f12661fd440f87d9182a1ae43438bff0d122f0c3088607075e0e948f28c0f08da09a41e88407038e372410b870903aa2e72607c069011a2a040dc91e08d731f4c3eb8c190fb230543ea8c1b0f9232948f286b9122a1fd449991e7181e301436b85330e8d303e3e987d7183232948f38dc7080e1f6460a91e50d7224543fa886d1b3e0fac2658c0f0a5a14ec5608051173a085c00d91ed87ce47ae1e591e9a162228a8f3c2ff06022e740288ac0981f32943e987d9182a479435c89150fea24cc3eb8c190f92303c3a246b98fa61f6460a87c90d71479614f82a1173a013c5404c0f8e161f4c30685ff0a46145460751e38fa61f6460a87d518360f3c5ff8687194a101c6e351e18932037a8efc33f0f3d47761a285ab0e8e1e7c8edc93123b3252c4a451d7821e2b028eac61107620ebc04680f6a3a713748bb8930a3a31b2c86151cf90be227e470889ea38b1f543e98c1b0fae306460286d70fb230543228bfb0c8e2e7402491c490731fec41c51cd859e1c028e5c5ab02fd472630c8897127e23c28e2d1c50fa627fc00751c581f647128e3c60707620e9407c818ea38b36fc3e9860d0bfe14742868c0ea3870e941ce8075065d46e636891b8a383019421951bf800e234448887e6a37b18f435351bb8fb21f543e986a70c42) (ReplayFast.packedGroup 6 0x1f5c3ea91ef0cd204444684beb8fb21f5c308860d075e0eac11c840f0c7619a245fc4fd117d2eae197824e95931f4c51287d718a20bfc18082fb17562b245f58c0f23e122be30883b1075e0eac02088af0471303e3eb87d318a218341d5830123f22b22602c7d3057e0eac1d282d117d61f5c62887d518a61b646c34bff87560e948b24bfb880e0f625f3c7d90fae18ec114866a978f0afc3e987d518a61f6462783af074a09a48768bc695130a040fe48258ff620924ffc2e302f902663eb87d318a21f6462780991756191c6bd409997ce1f5c3e98c510fb2313c04c82bf075e0eac121823b003e2a2461c864518fa125429b83a504d2289400780690faa314c3e485ff07620e744ff81010212041402a8c4b164206ac07085a5068a21d45be819d19f527fe15f83a5075e026413480690756090c01289ff0fae1f4c62887d9189e08ec00f8a89187219146e48c7d0a6e289400787d518a61f245f58455067e0bec3a38931020e1fcc590884723952f9e15f87d3075e0eac121823b003e28945604a89874a0ebc15f82690fa601a401287d718a21f64627804f00a22a2456481b90542126406f853b11170c048f04099857e1f4c51287d718a21f5462987d9189e0ebc1d58bc70d12371c322864718722eac5ce8243009e2a2404c8b21012a47d215fc7d30fae31443ea8c530fb2313c4458bab0c8e0afc5e381dd0d1218b46e343e187c22f0e8558618857f098c15f4b5b8fb21f5c3ea8dc71ba219a4468c6210e01222e15f87d30fae31443ea8c5311161b6436b8beb18960754088809691170afc03481c70fae1f4c62887d518a6222c54488d11642025c2d5834503aa2fac17d81b522b52a0649a884891a30afc3e987d518a61f6462780891501222e3e987d518a61f64627888b03aa2f1c34482cf1ba1222e3e98beb0fae1f4c62882fb0faa314c19f87d9189e126415081b9057e01a40e387c90bfe0ec41ce82c311021fcc40e888b01b60e4c04d819b035e2df215fc1c70fae1f4c62887d9189e0afc322864718722eac3f48a8911a206e45ad81d517d61f5c3e98c5105f61f54629833f0fb2313c3238bab0c8a30e416188810fe620c45e1802500a22b245e8c53b025d2f0e32191e4973b1844306804908292d6e46887d30fb2313c3ea8c5315032f1c3448dd111ef18c488548d18fa61f5c62887d9189e0afc3228c390c8e2eac3f48a890faa314c36c86d717d6312c0ea8bc701322a023f4c61107620ebc02780f6857f1f5c3e98c510faa314c3ec8c4f057e2fac46888f703aa1fa45e38b210d12374408886d7189523de6bd87e10fa618b43eb87d518a61f64335862111ee1f543e98d7f1a961e346c88783065a01d247bcd8711a31f4c15f82cf17d51fa63e982bf17d635ec3ea8c530fb2313c30883b1075e07541198bc701ee026454447e18c5a1f643eb863b043e19aa15fcd7f0fae1f4c3ea8c53056e35ec3168a230fb2313c1d5839d0cf60afc38086210d8e1b2c335821f05ca05f430c82b70faa1f5c22a87d318a223dc3f488d10fc1219628d8c4c8fc3132c6c58b5b1ae90afe3e987d9189e1f54629867b0fae314417d833f0db20adc6bd862d038e288c3e482bf11021fcc49887470a6e30e430c81df0cae23cc3f088a510ca1f5c3e98c510faa314c36c8c7f067e35ec3168a230fb2313c30883b1075e19ac33482030466087c1f580f71ab62a240f381e9054246bc1f34b5b8e2212d2478c8f10c312c2630c90a308652b0607c800e9503044459049ff8fae1f4c62887d518a61b6436b8beb189604440878b21159206d42d5834502fe14ec180812f122b211c4a5883091631fdc48b48af804203d2384c53b23b902660b882510d1201e404c8ccc8d7f1f643eb866b00a219a2339c7d90fae1f543e98c7718e62f44343808d18a119c6339861b0ce11ae664a83f119411ade48c88ae88ab1c2430e8702833f0ebc1d590ad048105f63ec87d70faa1f4c3e48c1b182a306422a8bfb092a14dc322817d158206dc18086b717860a6c34486bf122a1fd4419812f033e01a43e9817d158211545fd861107620ebc012803301ee2a020cfc7d30fb2305422a8bfb092a1f5c60c86450faa306c35b8bc30d121f2414d86bf122e1fdc474888f12261fcc4238b5b1ba21b645f3817d15820c040db86b90a6e04440cf8b088d6f1f4c0be8ac10d721f6460a87d7183211545fd86450faa306c4ff861107620ebc1d583a5233e1b645f388b117fe1a1c6e38c0504d2042408886b7001e024c012803701ea2e7401091b2980b1f643eb81d903aa19ca35bc7d30fb230543ea8c1b0d0e1f5c60c845517f619140be8ac1060214dc24a87c90d6e06dc871891491631f4c3eb8c1902fa2b0418081b708aa2fec29b87d9182a125460288b100d2023c0468b0915020a84607881d10421fcc3fb8847111e23a40cf48b1980a1f4c3eb8c190faa306c8cf86d917ce05f456083010fb2305422a8bfb0c8a14dc24a86110c0e0ebc1d2846d04d20eec0e381d507fa2e74458829f042e1fec439519f8fa61f5c60c817d15820c045ad87d9182a11545fd86450a6e12543ea8c1b0f9218443038dd10e8e1a1c49b8bff0fee22bc60283fd23ee0eec2364c058fa605f4560845517f6009401991d5150105f635c87d30fb230543eb8c1908aa2fec32285370faa306c3e483af074a))) (q (ReplayFast.packedGroup 6 0x18342ff83b107560e7489d8a81803a06ba339c60d0bfe03ec28e41f587560e94168410581321f5c3e9860d0bfe067445f8ac7179a2ea430d861d0c52041400780fb214a303a082cac7179a1f543eb8455059e22fc0fa8025033a02643e985ff07620ebc1d2839d057e0944007826901f204140808069012606ac3398c19036630e43438be115a22ccc6308535060204bc2d48833150205e261cc7d90faa1f4c63a8c5f16622b342d38533068a0c0461ac12f122a05fa5f0c1b301320afc3ea87d30d0e2b445998c610a6a0c04097813f105e30d43fe91c3048a21ec5f0829506d609ba60cc7d90faa1f4c5c98687172124964a0892497532ea46bf4c0f9b3e1f4c308860d0bfe146c6028c5d081a0ef46074ba98faa2b1c3eb86ff0d961b245e688bf175202625e6c7d70faa187c31286fe958f02643ec87d50fa62b1c5248a4f0d0e35fa567c21d0e811f9e3f38006958f22fc0fa80990fb21f5c3ea86110c1a2b1c2068629159e1b1c31c870105ee19ac167804f179a0afc6bf4bcd875e0e945adc09304d12b3e31488bf03ea2f9c27780990c1a17fc1d5839d0a360b940be8d8b159e35fa563c4ef117e07d40ce80990fae1f5430685ff07560e748f98ac70c621d043808233043a1b1c172851b181e35fc0be8acf179a372a567c7d90fae1f4c5674ac78132067445f91f309de1f5c3e9860d0bfe2b1c30d861d0c522d6c15f8d9f1b8e0fc48528c0e96b713bc0ce88bf03ea02648f98ac70c52187430d87d70faa1f4c30685ff075e0eac1ce800f0206147402c872d0476303c1738201048a1e0c5ad8d65088e0fc46e34ac7917e1b5404c87d70faa1c0436386c9181e2b1c5d4cb5b088e35925adc6070bfe067400780f90b2210fc6b64ac79b3e0fc45ad48bf876a22fa0fac09916fa2ea460a860d0c22103c5638b7d0fae1f541d783ab03ea090c167863108aa1c0427786c7181d30561f986b8981f17fc306851b0fa62b1c61f8c059b7a142c6ea4ba996fa1834308840f013232546cc83f9158e367a5bec60d0c22103c3ec87d70faa18a4338866917d618848e64ac78fb21f543e98c470d0e310a15fc7d90faa1f4c15f8ac718e92c7638091f30dfd2b2600780f90b2107d6308860d082e1f643eb87d303ea371c6398c43156f192c5dc47418c62077a0fac6110c1a105c3eb87d31b8e367c65283fb021a31120cec00b117e1d0458e819d021622bc04c87d9075e0eac55b824103ea07bc8d64ab78c22183420b87d3144a2adc3438ac91b8e04363238ba882171f5c3ea810d02161152590c03519412c7600588bf033a1d04308860d081e234257ac7d50fa61f5c63b87d918ea18443068417188e19140198ca0915f1f543e987d718ee1f6463a86110c1a103c4688ac9188d1d0604c87d70fa618342ff83ab073a007c57a861b0c3a0b8c0be872f115e362c2918740915f35fc3ec87d70fa622bc3438c72915f007c3ec87d70fa618342ff83ab073a0b8c6bf817d0e5e1a1c6c58523115d2bd600f819d01321f643eb87d30c1a17fc1d5839d05ee1b1c365851b05d635fc0be8d8b159f1d043438c73115f1c4463347418fae1f543e98c770e2231aa17bc7d70faa1c0408886fe833b002c45f86d501321f643eb87d50fa60bdc63a8c77166612440da85a90e8200744578bbf05fe191c56787d50fa617fc1ce83b1035e2e4c3eb8c770f921844306840d19f63664623819d07de17dc3a3917d11cd2b3e457874110ca1f543e987d905ee31d404c87d7075e0e943388043012609a46bf8ac78d162f4a457c74110ca007c3ec87d7075e0eac11d80490c52304a432c009059e18c4089804503bd1d0617b800907561d0416791408e8302643a080930e111d063e987d923cd1c263ea87d30fb231d430883b1075e0e9407b826915262f4c03e868b19990bde00483af07560e941ce82f7022a0464167915d01320ebc1d2803f0126219217bc00901320ebc1d282f702261c24022803f01261d04318886584d235fc15fc7d90fa60afa3a0c7d90fa60ebc1d281df0e811c261d783ab074a0e748ae42f789de002c45f80090daa02643eb87d30c1a17fc1d783ab073a0b3c37e810f0dda219445780210a3a44dc173817d05ee2fac12142f78c1a184420787d90fae1f4c3e48671144a1a1c55b82f715922ea458e8709158d2b2632286b907e6366255bc7d90fae1834308840f0ce21f4c6228acf177a00dc35c48af8fb21f5c308860d075e0eac11c88af219a105a457c3ab075e08e43ec87d70fa619c45128687156e31145678bbd0c9222ba55bc3ab075e08e451287d90fae19c43e987c9156e2ea458e8ac705fe1c263238708956f0eac1d782390fa61f2429b86451a72355c650820915ea2adc18091dc944b1f643eb86710fa631cc5668bb91886192c457c0371941219600f83ab073a0b8c0be860d0bfe147400e83b1035e02646bf87d90fa61a1c633812317211d066bf8269057f1a1c3468bce81331f643eb87d50fa6289415f8099178e301431488bf0e82003c45786710cd6188486787010dfe010c08880928e832b2460286d5178e01a404c86430fae1f4c62887d518a61f2430685ff07620e7407c80fb03562df40d98105164216ac1a2817f108e1fcc49887470e8214b43858864820b1f5c3ea8107020a1152457c6110c1a22bc04988d10092103a468c6290fb2) (q (ReplayFast.packedGroup 6 0xe7400e802122ba2b340fb811f023a06743168c6702fa18e43938626871f1f4c3ec839d0bfe0ec40d58b91027a065c0c981990c220ebc1d583a517c225244a687f30fea2394296801d004203dc8ae823915222b345dc838f144914b63ea87d30fb231d42d581b50332291c3eb8c730f9218441d883af01e632bc66c8a91002e123400385f70fde14b429b90f497c31f4c3ec81990faa31d43eb8c730c22181c1d783a517c209a42368bcf194a07d45f686d91a7a095c6684ca5868a16ac3e486070bfe1b54317834319492f863ea87d30fb231d41a285ab0fae31cc3e483ab074a2f843cf916b17d933d631983da98fb11a415f809885871b6417d82c2986b00c45dc4be38fa61f6430883af0762066407b8a9111ae211c3ea8c750b5606d43eb8c730c0e1b5c2998c1509be01ec1dd8be2910316ac4404be388da2f1a440c1b502fd21d6633871102f91fde27e846c84b306dc2d58c1483331f4c3eb87d918e631f456683010a761f243ea8c7503322fb436c8cf5172204740be83ab073a0b9c385874312621fcc440833f0581066643a87d90fae0eac1d2825903321f8431d8d2505a1066612c8611033218343fb841490df246443747f7986a00943fb8be30c5e096462ec26303b930d612c81990c2218342064beb836e30d23fbc7d30fb209645dc887503c61f5c6398c7d159a0c0429d81b707560e9416881c7025e20d413187f7179e21bc14b82128333066463e805914490bde3ea87d30fb231d42d585a31662044462f42598fa61f641d582f722a22f3c1d282d1038e33d45c88c7d159a09645f542f78fa61f6467a8b910fae31cc63e8acd060214ec0db87d518ea1f241d783ab073a1b54167810517c604740be82e70e161b1c3a18c4b126200943f982430c520bdc59885ab18b92f8e3e987d919ea2e4463e8acd0fae1f541d5839d0c5e2ffc37f86c705ce2faa1a1c7d70faa13ac36586fe84b31f543e987d918ea0d0c67a8b9110ea1f5c6398c7d159a0c040db80690f9207b45f1836b051e09626b2c93510653496314866a99eb06643e987d91492003c07c8cf49a0b22341c94cf58bfe0ec41ce81aa99830cbc619487583321f4c3ec8c7d159a292400787d90fa617fc1d883ab073a03e443a4beb823a05f2499c263049523463ec87d70fa60ebc1d586370cd218b466086a889271f643e986a6871f0a7401887d30fae1f6463983010a761f24308860d10da24cc20a8643042a1d140f18cf483331f4c3eb87d918e631f456683010a7601a43ea8c7514920e940cc838f068a0cfc1a18b3117da2f3c0c0811122f6022404c8a91092627fc01280330062310c5dc8b9d03aa469c32f8bea83331f4c3eb87d918e631f456683010a7601a43ea8c750f920ec40cc85f10b56168c2d38b3118be02640c08111011e022c5f68bcf15221b6414c88d123562e440cd87470c8627fc019803118862e745dc49ff836e478a0cdc1b712661fd440f888d01b6066c1c948d18faa1f4c3ec8c750fae31cc0888bed0db22b34306801d004245540fb8c4311a200cc65341998fa61f5c3ec8c7318fa2b34180853b0f92066400e802103ee190c4ff874519eb1c2c0ce49ff8fa61f6463e8acd036e01a43ea8c750bfe0ec41d5839d12621fcc4238c151662060443ac1ab172204744ff448798be04445f641f78c2218341d783ab04821054512419d8fb21f4c30685ff07560e7429182eb18ce04840be41998fa61f5c3ec8c7318fa2b3429d81b700d21f24308860d0c0e17fc1d8839d035e2e440cc81f7023e319c241851d0a46315c36785cd033a12ec2768c6d08c6026420d84871b5e33d443a82bf014a2cc40448a90833b002463e87d50fa61f6463a87d718e6317c08a86d7030206722e6c6110c0e0414861862f08c507de3e987d90bfe0e741d881af172231f456681f7023e319a0fbc7d30fb217fc3eb8c7318fa2b34180853b0f92183428e8523095e1c2c0fb86d509de1d0c8e98c5e83ef17fc30687d30fb231f4566839d076206bc5c885230e16147436780090fae31cc180853b036e01a43ea8c7514921f2408e817d0b9a1cac26391ad03ee008c012812f189620c436c8bed0fe604444238c15166117363e987d90bfe0e741d881af17221f5463a87d718e6183428e84bb0b0e317c36b819d9a4a064c68241998fa61f642ff839d076206bc5c887d518ea1f5c63986110c1a17242e885cd18da315c633851d090612ec2c3843918be067436b8d250332341263fc7d50fa61f6463a87d718e61b5c36c8c5f021e2fb263ec3af07560e941ce915d00d21f643e987d518ea29243eb8c7318fe003c0228047158e00fc00e8bb90ce204345c88a9105fe31f467d829d0336064c8978d2103022cc263fc3b10faa1f4c3ec8c750fae31cc3e486070bfe0e7407c80fb0206040407f81ab18be2fb422a8b311722168c36b833f18fe3054692884d02821fe46368951194b16443ac879a903b090c40e802501bd31763088607108e3054034846c989f1f643e9860d0bfe36fc626c51d0a1a319a625c3010e8630fe0978c39927230664768836964319245904c15868a05fa243c7d90fa612442438c56981f03ec2624be18db2477a35ccc150d720fe46cc4ab78ff206dc41b812e821b1f643e9810d0c8a2ada086c7d90fa604346214bcd8c220ec41d780bd01e52ea63fb8820958f) (ReplayFast.packedGroup 6 0x11522e6c7d50fa6173463783b10bfe0e7432187e903562e4a2e6c6070bfe164c2c786c90b991fa604c8499054206e43e4859f028205e442688ed0f3f246c35e41a78132126415081b90faa1f4c3eb8c77149e0ec430385ff075e0eac1ce81a7001e03ec2c781ab18de2e4c2cf814102f234844238647129620745df41a78faa1f4c3eb8c7701320ec430885ff075e0eac1ce872b003e007411d8483177e31643238cfb034e02945c9472b81321f543e986110c1a0ebc1d58243082a2efc5908c468e4f1f543e9860d0bfe0eac1ce851f05ce31ac091817c8a5b02643ea87d30d1201e459943438c5e0d0a243c7d50fa60484635444d91da21321c7c6c70c4d0bde635812115a10b0e31786268217042c5978b19029a2bba085c10b16de050461742bf8d0e37620fbc3af074a0676318826883330f3c23641118ff62152085c147027e2e3a04cc1990fa61f640ce8b31238e292400787d30fae1f64639819d166207dc15f810b159a06dc04c80250f9214ec625870b0c1a17fc1d5839d003e0bac291887481330afc04c81990c0e1f543eb861102221fdc22a41118fb21f4c0cc8607033a2cc40888c5f05ee1f5c639810b159a0c0429d809903ee29243e486110c1a11b41dd862f09be0f6c46b84150fe6190c4988746857f07dc6c340998fa61f6430883af0762066407b8a9103ee18341d58105194e02645dc803122762b320fbc7d30fb2067459887d518ea1f5c63986d70db2121a04cc7d30fb218441d783b1033203dc54881f70faa31d43eb8c7305862fb436c8199074a1f4c3ec810519a2026452483af1ba209a422881d71b420f742768c4e83ef02640cc87d90fa62f3c15f90dc833b06643ea87d30fb231d43eb8c730c220ec41d783ab074a0e740fb80f722ba2a44566819d013201ec64280311772041466886d917da0b0c15f8ccc85870ebc1d29162833b18440cc819d0c0e11a20fbc7d50fa61f6463a83450b561f5c639802503ee317c22682c3159a14ec1c742c3889a06743ea87d30fb231d41a285ab036a06643eb8c730f92184430383af074a31fc0878bed02f6212442687f50ff2220c4a882c30f3e071c1348c7c889b06740cc87d90fa6184430385ff07620e7409d81ab172204fc0a08c3318da164c2c7877f0a5a2b3463f85cd09da33446d08db308ca112404c41f7833a1f543e987d918ea0d142d587d718e61f2430385ff07620e7436b853303ee04ec0d58b91028231b42c9858f0eb212bc3cd894d0fea11320fbc7d30fae1f6463985330faa31d436b819d068a16ac0da81990f921844303817b109221343fa87f911b2254426f879f0776119404c810508a233420cec1f701f206721c7c1b5060204bc48a817a833b1f4c3eb87d918e60e3c62f85330faa31d436b819d03ee04ec1a285ab036a05c452487c902f6003c08a8847008a011c3f98bb9021a24c417f8746871f06740fb87d90fa61c9c636858703321844306860701f20e3c3ec87d3149218342ff83b1073a003c00e81af0a3a2e44633811f159a31fc27e8c4e833b07dc07c87d90fa607dc3938c6d0b0e1cac3ec87d303ee04ec3fe8c5f0fd21f643e981f702761ff462f819d0fae31cc1d7839d074a0eac8ae8acd060214ec30883b1033203dc548872718da161c2c587d518ea0d142d581b514921f24018817b1772211c3f989311292190c3a387450daa1c2c3694949973a003a3fec7d30fae1f6463983af073a0e941d5915d159a0c0429d86110762066407b8a910faa31d41a285ab036a1f2430686d717c605ec3f98849106224c43fa812f0e8e2364019864309be310c1dd8416833b1f4c3ec83af073a0e941d5915d159a18441d8819901ee2a440fb872718da161c524860d0bfe003c39587e900622ee45ce86570a3a0674633811f17211fa63e987d90c220ebc1d8819901ee2a443068c8500f645545e3472b8fa61f641d7839d074a0eac8ae8acd0c220ec40cc80f7152218342ff8c430066313464f47278aa61c9a0cec5ff073a0ec40d787d90fae1f4c3068ac700422b3428e872d03391c9e0fb81710fb21f4c52485ff07620e7489380f902d206bc063800e89bb0eac1ce82e30c820b9a0fbc4190fb21f4c0fb8c6d0fa61f641ce85ff076206ac5c885c902821f5463a83450b5606d41d2817b108a1ff446e856d0eb21d8466041f783ee3452226c8d909b907de3e987d9149211340fb800e8a5b1f4c3ec839d0bfe0ec40d58b910faa31d452487d718e61f2430686070a760c0408f811d18ce05f425d851f0b221c2c39587270eb2189c29686d50db213fc5f6863317fd14b61a285ab0f36476c3a1444d8fa61f641ce85ff076206ac5c8813f1866065c3ea8c75068a16ac3eb8c730f9218341d2832f0eb216142268c5f0212040c5f68acd0db20bec29d811f0f36319c4a4851f0fe61c2c4988742889b1f543e987d918ea0d142d581b503321f5c63987c90c220ec41d786d70a661e6c4a4894d12a21fcc3fa87f91062239446c884d0bee137c60a844d178e10e462b848d09122a4462180f70fd201340128bb9159a0bfc097438f89fe11b408241f78fa61f641ce85ff076206ac5c88193033229241d783ab074a07dc1c78099087a2f34548807b195e0074010915d190a08e461a8acc871f1f643e98439071e315a0fbc1f7032633a20fbc7d90fa629241d783ab074a)))) (q (q (ReplayFast.packedGroup 6 0xf6c20385f10fa61f540268a93037200943cf88ed1046037c3fc891d112a21cc41b87d718ee1fdc5df805117a22b423fcc0990f921af23fbc0690faa1f4c3088607075e0e9410b81c708da09a4629807d17a51e7e29b85f10fea02643e4879e809b14dc1ed84070fea009417b81010faa1f4c3eb8c77076218441d780f3009e01340348bbf15a20bfc0db853b0fee1fe463087fb17a6022459985f3025e0cf441b8bef11da07d443881c7042d1fee3e987d518a602643458d7e8ff31f4c3ea8101149e1834303912109fd1fde3ea87d30fae31dc29d80690202293c3068607011a022c0078bd316660d042f98c6101f613fa2f9c5a517d517c601287d50fa61f5c63b8099076218441d785f30be212642488a9318a603cc027804d011a022c0348bbf15a22f4c59982ff06822faa3fac0990faa1f4c14f82a1177e013c54947e989162e4a29bc7d50fa617fc1ce83b1035e2e4c17b8a4f0fb21f5c1ed86710452003c245c7d70fa60eac1ce80fb0ce60b8c398872687b71f543e985ff073a0ec40d78b9305ee293c67d81931582348217bc7d50fa61f5c63b80990f920ec430685ff073a0f6c62384950c8a14dc2458025035e2e4c3f48ad1007e01145498bbf05420bfc17b86bc8fd306cc3ea87d30fae31dc29b80990c8a1f2430685ff0602047c63585230e1630fc3a242f7922e246449b87450e16145417b448b81321f543e987d718ee0f6c62386450762184430683af075603d4549813915a200cc65087d90fae234433843db8fb21f543e986110c1a17fc35f8a93091611bc24183db082a18dc3f491ac87b702643e987d50d7e2a4c24c82a10fae31dc3e483b10c1a17fc1ce8049008e06bc5df8ad11726191c17f853b0d7a245c48c89370e8a1c2c1ed47e984d61afc3ec87d70c2218341d783ab082a103c315866b03de08e43f487f518ca324406c8cb88feb098c22e80948fd3319467044938fa61f64356448b8faa1f4c62c848b0d7e2a4c1d8860d0bfe0eac1ce8139035e2b445c980a5191200c45df8b9d0cae124a245c09909161f4c3ea86bf15260a840dc87d718ee1f241d885ff073a009402481af177e2e4c32380a50d7a0374381c91b0ddb23b441146bf876218441d790bc89b70a8424c80da87b7047c17bc52318d507de3eb87d30c721cb20bcc7d50fa60eac1ce8178834f0bfc1808bbf00a22b420bcc2e7034d04063ea87d30fae31dc52780990c2218340bc81010c5e18a42068c47001e19140cdc0fb0ce636ec082c50d18d504068e8819b02022f9c3ea87d30c1a17fc1d5839d020a188436386bf0a360b940d38ad0820b1f543e98a4f02f21f5c58e41018faa1f4c5278179020204140fb8ac111ee110c3eb8c7701321844306840d188e191469c8d9900360bdc26584ef079a36ec44b893f11960d0e28684b485ef1f5c3ea83a5073a1bfc364832f049907de0cd81790faa1f4c52780990fae1f2430686070bfe0eec1a184fd18c21bfc1ed86c90d8e101c564851b18de31ac2588c0518f636ec35984da83371f543e98a4f0c2218340cd8415188e1ae427e83da833704043ea87d90fae0ebc1d58b7d09fa1bfc47b86210cd6427c11c41798faa1f4c3eb8c770132184430681790c5e18a42068c470c8a35ea0bcc7d30dda1f5c30685ff21860bdc28e873109ba1cb2080c7d70faa04040fb817903361bfc376c6cb0d8e0bde3ea87d30c1a17fc1d5839d0a361c9c1738b9318362b1c17b419b820207dc3ea87d30fae293c277819b0e02189c0878ad1090f1f543e9860d0bfe147426e81a7890e306a0cdc6ed0d8e13f427781790faa1f4c0cd87271725066e00483b10bfe0e745638113150222ba0bcc10103ee1f543e98a4f0fae0ec42ff839d033613bc58e86c702f1066e08087d703ee1f5437f85ff0d961b1c3ea87d3149e0ec41ce81798e4e2e4c00780f90355040608286d50faa1f4c3eb8c77149e02641d885ff073a01a4046808f15262ccc1508499034e11743f48179001e03ec0d58b930e4e1b1c37e819b18c21c0c299810115a20c0457a802513fd066e07d87270e16026424c82a10faa1f4c3eb8c770f9204240818bef15a20bec19e853b03361d0a37ec6c70c5215ae31c862682f304140d3845d01321f4c3ea808d15261264150808f166601a43eb8c77149e00240bc8ad1022a1bf408941798832026424c81b90faa1f4c3eb8c770c1a17fc5638b930fea316421c8c6f0b3e17240a08179108a213c4ab889511ba23bc2b591b1095e147463547f58132126415081b9014a174406d881b0fe7255c46284748fd3069c04c87d30faa04140468a9309320a840478b3300d2293c09d8ac101f21fa45638b9302d205dc21c8c588fd303e408281a708ba02643e987d5011a2a4c24c82a1011e01a43eb8c77149e2b448c281150dfb0c0429d86fd0dda27fc012803100662bd45df8c470b9b195c31341a781321f4c3ea8105011a2a4c24c82a1011e2ccc0348a4f076217fc1ce87e9034e04ec56080f90b9a1fcc3fa8c5902ee06bc5c947f58c2217fc24147f3876218341d5801d02722df427e811482ef06e405285d101b6206c41089571232214442581a1070e05da2e6c7d50fa61f5c63b8099076218442ff83af07560e74395801f003a08ec24181af177e31645c98647014a33ea0d3c5cd034d1fa63eb87d50c22181c167846309fa) (q (ReplayFast.packedGroup 6 0x1d43c086371abe0e741d582e50c42186c3ec87d70faa1f4c30385ff1aae0a2435684810b1e12fc25e87e10dfe14546ad873b181520de2a984b8906743dc84d47fd8cf2019c2b4843682bf18f40af47f98ace20523f5c46f224d13763eb87d30c1a17fc26e41eb838a07aa14ac0070fd621a20b2c619000e1fac47c415f873a0eac17287f90fb218342ff83a50c6e0a24127832f02761ff40b2815f01fa148c3f0817d052a043628a810c852b2f546048b55180e0db414a81b30b920684138885311da21fa3fec39d07560b94311819f0e4e1f843fd8d7a8ff318f467083ab073a0b9431b81c50ff233ea26ec4dd0a3a1cc23f0c7fd1a95026604c8d7a8e5702643ec87d70e561d7c5cf8c310c96307a395c7d90fae1f54395410d8a1a370a04cc7d70fa6026408687e10c923112411c76f222612e2410c6230c42207e2c384c8903b0fa440dc007114a25043ef4815a1b212e23fdc7d90fae1fec5e48bf70c8e2fe23fec2dd1b151fee3ec87d717322e6c3228b948ff334243ec87d70c1a17fc29182dd0a2a302c60486470c8a07da3fbd0d503d11fd66048b970c8e302a3f4cbaf176219145d347e18fae1f4c0868bbc8f9323ec30c479f8a020fa2395cc71176e192c62047278c46184430690ad08291c26311861b07b11bde33a86e9838a442235ec0a5014e2d2235cc193016e001c85f88148ce706d417e812e8be31ba437b86268b530ab407945378262045a209c4ad056a03d2208c4110c16104a299c3590f4d14b624d91888927128c2d7861489171f4435e43db837e06ba136c4ab01e5069e3ea830f0de21d4a0cdc3450f3905fe3158bfa82f317e42fe8468827314fc2ee849d0c2904160dc807b0b5205fa080c6cb077203ec27784c6809b1f4c3ea813915a20134082801d02021f5c63b8a4f23e2003c5f7810318c21b6c6c34139809a041400e802501361f543e987d718ee293c04c87c9076217fc1ce81b7060214ec0978837106623b449a8939103e003c07d80f903562e4c393870b0e8a19143238c47177e1fd40278a9309320372082c1050faa1f4c52783b10c2218342ff83ab073a05e4560800f01f604e40d581a715a22e4c393870b0336103c623419b8faa1f4c3eb8c770a760c04026809b01321f241d5839d0c8a00dc3a28bbf125e255c43d811d183645fc1718be503c60a541b5826c82f3041402687d50fa61f643eb83b10c2218342ff83af075600842078139188e2b4435c8671047218b433486390a4605e2082c7d50fa6293c0cd8105001d07de43581e8820b1f4c3ea83b107560134306801d02722b4401081050bfe0e741718c1b024231ac28e85230c7243420cdc1050c561f543e987d90fae0ec42ff83ab074a0e7407d80f90ce606ac5c987270c7207dc398866b0d9a45fc5d54105809a026c3ea87d30fae31dc04c86110c1a04146308533033619143238c47177e10540278051004a1fd45498ad10372126444580dc83371f543e98a4f07b6066c00743db809a1f543e983b10c2218341d783ab003a00846508415048204e46238bbf006e2b42082c3db0faa1f4c30685ff09da36ec28e810487b7013404d87d50fa61f5c63b80990c2218343228647188e2efc20a83cf009e00943fa805118a62a4c568849103720c0429d91e101b90bde23483d683eb0a0412741a7992a040465387d50fa618343038c9f09fe1354630417785fe085a026c7d30faa18441d783b1009a03d454981770e56069c31d909e834f069c3e987d50c220ebc1d8804d01ea2a4c395862b0fb21f5c1d582390c6e19aa0bbc7d30faa18441d8804d05ee293c30685ff073a05dc20a87e1001e2b040d687e882ef05dc3e987d50c220ebc1d8804d01ea2a4c3eb8c770132311c32281f519f6328406c8cca83eb069c31987d90fae304a0d3c1770fa61f54308804d0fb21f5c306840f034e311c35c862d1825069e30887d50fa6181c236870918a505de17b87d50fa6293c1d885ff073a05dc1ed8b9282ef069c30883af0762013407a82f702021f543e98a4f0c1a181c1d58177090e003c20780fb0916311c09c84ff0d72046c3f081f482ef1f543e981a7166601a404c8611075e0ec402680f51526126415087d90c0e17fc2418c59014a05dc09d814118de164c03a8ce10c7e1a9a243c45d0125069e17b87d50fa6293c0d3800e87b72b040d641a78faa1f4c0d383b10bfe0e740c083db035a2e4a1edc0990faa1f4c3eb8c77188e19143ec80ff0ce603ec56883db0e4e07dc243861d0cd1069e17b87d50fa6293c00780ff15a21f4c3ea8611075e0ec402680f5152601a404c82a109321f5c63b853b0c1a103c18089ff00622efc1ce85ff030206b45c984150c56041c33980fb09164384393873103da120c249404d8faa1f4c3eb8c770132009402686450c8e311c5df87f500a2013c5688a93060214ec24c89ff0fa61f5404c87d718ee01343228c470c8e2efc0278a9300a218443068643081a1fd401282f7034e01a404c84990faa1f4c3eb8c7715a214ec18081b7149e1f24097883711da246c35d91f5166614b403d8bd318a607541e78536834f01a404c87d30faa1f5c63b804d0c8a311c3238bbf009e2a4c02886110c1a190c20682f70202069c0fa8537822e471c08d41a78faa1f4c52783cf18a601ec8d48b32809b1f543e987d718ee14dc0d385370fea) (ReplayFast.packedGroup 6 0x2444490483f922220fa46cc9271211202e493880a91af250447f480192822002468c93f123d231649f88fc8c3323e430c45f791de17da45bc8e90bed22be47385f6912323942fb488f91c617da1c9c89107251fbe4478392800f1fbc00347df8fbe001a3eac3b5001d06860d981a081bb06e406e41e9838a07a20f3c1c503cd0f6e2f083da8a5b175c29645338faa14ca2d4c1c10b5109b60e0826c89b706e426d48ab876a469a452c3b9181d225e1da918e912715148aa488d861646ca445c4a3232522261da916690f71f548a347d38616454207bc1c101ed03c60e080f081eb070407a43d9876a0f62079c1c101e5063e0de818e887b0edc21e41af837606ba0d5c1bb03550f5e1da83d687bb0ed41ee44c587721312261c3b9098513061dc84c087ab0ed41ea44c78772131a264c3b9099110ee1db843a887f0edc21f47a98faa1ea23abc7d70ead1d563eb87548ea71f5c3a947518fae1d420d4c1bb035106b60dd81ac8f8f1f4c3e347a78faa1e9a3d2c7d50f491e8e3ea87a288270704209417f876a05fa439c35522f5085610a8393111a21b649a886c90ab0e4c2fb91811125214e0c0816c90a322241c9484787262254449484581c20252419c0f902dd208607080ce903f0714869481981c203321cec50b07391ae603186b88fd3019c3f0c44721891f6603288b68e6b09ac12747278d96189a35fc95710f5184622e82688c1b42a442c45ff838a07da1d8c319075f094412643ab8502008406a439d8ac6316a0bec28100420802086c3b70c4d0266196824e80eb0ee4313404d8132427c02680750132434203ac099213e013404c87d70fa618342ff83ab073a0b8c39a404d8132427c6a583af0c221f4c04c87d90d4e17fc3548289090609ac237909f009a0edc04c860d0bfe319430e810d01fa161c3f4404d8c221f4c04c87d90d4e17fc354828909060ebc03a83b7009a18740be8501103203f440f417d81321f4c3ec86a708de0fa43938d90809b013430887d301321f6435385ff0d520a2424183af1032161c07e824507620e740d7816e809b18443e980990fb21a9c2ff86a90512120c1db83af00ea20642c386270d9636443ec8099038a1f4c354826b213e1f8402686bf1b9501361ce83ab05ca1f5c3ea804d02fa1c34608875d182d01366bf8713009a361a03ac7d50fa60cb403a87849033026484f87d30fb21a9c23786a904d604323f0c0990fa61f64353846f0e4e0fa2086c7e1021a20ca3fdc193016d0ebe04c909f1a9602643e9909f075e1f5c1d5839d0ff6140440bc2e30e611fee3e980990fb21a9c23786a904d60ebc2ff909f21a21f5c306883305a61cd628e87348feb0b4c2808832875f026484f87d30fb21a9c23786a904d60a241d74727838a22944a088f30c3219d46bf43af8fc20ebc28a8d8a875f20cc6708d1107d2018c0c99130874b221c40c42bf91c2205a0afc8e11156439204cc63f01320afc0af86230fae18342ff83af07560e7431b863d04820b943fa88450ff60e9407e8441001e1f84291804102fa225c303870d0e4d181e5aa80a514f90e9631b863d0fea21143fd83af01320eac11d82bf0c4618841d8860d0bfe0e94445800f0a46432c2648607087a208412681d522f6044a303c2bf02be181c2ff88472372164a423c4711aa121160af809b108d1fee04c83ab073a0b9431183b10c1a17fc445800f0fc2148c8658b53157a047c60047f58c7a0afc0af809b0c2218342ff83a5073a120c3518855049e214419747e98a46132204cc63f01311cae00f800e8133352c31e80991b151c9e2388db68d7f35044228dd4813318dc6bd815f01360e74429863d07560b9415f91b90c6e1a8c31187d70faa0ec41d286bf01321fa43fd870f1b2211c46b6843d08820cbc8d5824d0e562e8c43986490e4e2e9235fc15f01360e74429863d07560b9435186230fae0ec430685ff1116003c29187e1035e1afc3fa817d0e1a300c44bcb59014a29fa445c0fb057d220e39d871890e72ddc0528a868fd31f643f488730c96191c61d48738fb21f5c62a86491879214e42988730c7a357a439c24f057e470c07e815f01361f643e986110c1a17fc31e86ad10e6120a220c587088121d6131846c90a7093c0af809b0fb21f4c30885ff0d5a120c4298d4a90e7148c4104855857e18843ea87d30b0a1e02410c2bf0c4618841d2839d099220842c2832e90a71c2c15f860d0bfe470c428c0fd0a462082427c3e90e3222a4426c9111251212e0e190e6909324444a24847876217fc1ce81ae80eb162c03a44dd814e02bc53742bf8c7e137415f47e98fb21f5c3f447f58fb21f5c3fa484583ce19d486a42bf908a0e741d582e50c1a17fc28d815f01360ec43f081af021a05f40af809b0fb21f545ea8c09181a2d543518c01014a29f4423824d23762fc45d1875f057e2ff2423cbd50faa30343ec8c09048a43b45e048458c6e04340af809b0bfe0ec41ce81af0fc209ac12583ab05ca183428d87d90fae18441d788471812302c0798263047621146bd404d8f1a0132423ca7d01462d52422c647172d1c9e3af8bba897f2ddc5ef80a3150d057e31f815e833f250445283e482bf18843ea87d302be1e0c196807519c218f43e986210faa1e0c1968075097e18dc1ce83ab05ca188c6ab819f0e4e1f843fd44bf8fa618843ea8783065a))) (q (ReplayFast.packedGroup 6 0x43662e9836f234523fe26a88fe9843174c1b7885496f343641e64a9d95ca047454e4b1f963e2de409f8c20968703f42c48168967b2b545a18147167943b612286a8a1cf038402a50e38846059286ec32d049905ee4a8844d02f543660e191c88fef07143fb4bad841e079a0fbc1c50a2a0b740fb4b3996722eb40528a72a1ab227c1e550d3985a04fc59647fb80c61fea868c0fb222d433e42b81d0a19b159425b50cb80ce10da861c01b079142fe8be88aea17b13541e550b3888642ae126843f0632154c3b650a584d6092a851c18101f2046284fc19104d603526ecc8d90d25375600e8c669ba3215c4254dcb8a022f7a6e4c587087d371e5b28b4f02422a926e1c45d087936fe236843e9b7b014c32f80549b7719dc5844db78f2e21520cfc471033e47026d9c50107c51c3648888cc87c31c341f04daf8da2189a6d0c36f0f69366600f8d989b3f0f7c25a4d99843a01625f6cbed0d29364600d83cc9b17082c0f34d87843a0772566c01b159935fe86f84b49af700040e74d7584a2073a68ac1c3003634526b6c4430791357e5ac83e89ab720dc8934d578e761c526a8d1cf03a5352e1018ce09a8343fc1f24d3d86321e0a69cc8490edd349603187ec9a4303e48564d1d89fe046a68ad1c90795344645d84349a1347644484cfb8ac612e2676c1c511e933ae89d811699d310e42c64ad180ba2b42670c01b039d289602e8a2499b310cc0cfc19f1169334610e8cca999b35940974ab7956e0e4a665c01f03f9331e00c8cc587e233061e48391a3d20f920dcc1b9116e22bc5d48d6501ba0e440974cb9831e0d4408b4caf8b72329e1a5818e994b33ac676861499431b442c480fd098d327e40d83e4950309ac5404c95843e30d40ff81df06060de41734c918fca10ca644c447079a10d4642c4cb0aa6131a63fc6670e0931f607d86d1222d31ee16e81e898ef140463ac4cb098931ce31b862698e3140426584c098df162407e8be298db127c8c84c658f761ef434f8c6498d711bc3574c67877246da632c1ab01a931861a782a30765317e3c487830b62303a62cccc7198a0eca62bcd1d1a360eca62ac73b0ca130267148c091fb9314e26a86e4989f080c0f342b38c6630c415983d9189b12948c84c4b8896111c74d4c478896111c7454c4583be1c14101873903d21c64433c84d10cd30d631d8c3498873afc1f98df698833bcc1f98dfc987f0fcc7094bc98a1e2f2261ec50b07cd30ee2da8468986b087c0fe4c33a2e21ed2618c6330d8a0acc15781dc985f08c460fc2c70e81306e25385a8982f005470c4c158a0213b42624c13888e0f32608c7890f020d343d44c0f86a61ea2606c3090ea5302e36884c7098a0f5c2bd8bf898130fcc5774acd8792473c0e7491788e2245a176c4c10a022b32174c2ed072e0ba248bc91707c9301610186e88a0b0fbc28283e6957b0b7484d871b04d62af2601c0fb09d2131a600c5530a022f8a5ffc4ed11112fee1fe86b7116d2fe629f852297ef15c42bd861497e303ec2634bef85ba207a5f6c90511e12f9e42b8a8697cb03ec2644be38da213224abc0e301210c9607c818110a605a408a8119064a0cac0dd89568fbb1f741e44be188e22f7e87f83e897ab10dc89984b697a70b9c0fd4bd1a1fe0f9a5e7c6c90c52189a53fc56514fd2f36203888897930b740954bc7901e22825e1c43321660f22543c209150d2f0600987ec977f0b7484d4bbda16a10da5ddc46f1579232646488b69773234c25a87ed07820f9a5dbcbc307cd2ec622184cb07b92ebe2238b08974f47245774ba58a821d4a5d1d0d711e52e7e1da862b0c4d2e7685984329737006c0098e2a9733293c3c14b9787d6132c8c34b9387e20f9a5c8c0e100ad2e3e1fc83e6959f0b3c567491f923e18625bec47108662dde85a83e896df0f9c5accaf709692cce18282e6963b0c9458e4b31858e086c3a04b2f8c660782590c4a701e92c7619583b29633153c08b4af585960782498c93123b21e6a577c447002a0f22568c0d901092b368c383eb07cd2b264778ece958f0fcc1f34abd8f561aba549c2b323212a461088a878026073a540c2d3040129fe21b913311e5293e1ab87a8949309ac35886aa944b036400887e3101602124abc30d0765253644d88d90d29252e00b81ce92930ed4161c6c90585251649287189283135425a493f91d6257a49ac78b0d621a3a494c87d0fdd249e0c08096924318cc1ee491f91a612d248cd0d911e5245e21983eb08860f6248ac7df122342a41f34909a26610d247fc4b521be0f3247ec6c9221d214e07c885291f7112c21948f98d621a4a479c565097123be23883e891db16bc56442f7876a0bda474c7cf1895239e0da911e8be714d42f946738a6a19ca472c3112195066e3e6819a91c306d460a48958616452a443c30522fd1f5e3eb91608e8f1f3c3a347458f9e1d120bdc1b502f51ece3e587b28f6b1f2c3da47af8f961eba3d8c7cb0f611d0e3e787428f331f343cc41cf8386073a0e9c1c303a507460e181d0839b070c0e640df8372037a06dc1b901b504be0db812e8f371f343cd479d8f9a1e7235dc7d10d7521e644a8878800f221c0034843910e210a416c8871059203e443880e900b221c402484191c22102415c8e110552036470880c9007238440148c99232232243ec91910f923764ab88dc91c7) (q (ReplayFast.packedGroup 6 0x42a4564850d1f5203f44c8c18302cd26360e1832114a209341aa816b0aa6161c0378fa89303070c76781c51f2e11bc23880a5015e3e9c141863f0d5610f44bb84a5240903be0e18ecf03263ce439482d3038a3e5c23280050c2e26044f1850d0a2a3ea47d880fd0d9e1314170864105be13242d683b30aa615f42c385891f4e3ecc21b88b9109203bc13a898d0a9244ec1108cca81df119430b826b0146093c18c876f0f561cb42a3861501de127c35440ef932225fc077913a93c70fa48d981269303070c767872905a607147cb8465023e289c1f488a9109a278c13580a3130212849028a3923fa28ec38d837d1f620b7c1d982ad0495481620982b52322480e31f9200a3fb1eac13581c3038a3e5c358863f0d51278e0e18729038a3e5c14189e28e53070c0e28f970506070c28091fd07d222a44268729038a3e5c23292030bba18fc354824f04960dc41a482af07660c14181830705be07f429180090a7a045a901c1c3038a47fc7cb52018452332a8ffc63f0d5d1ca628082d303861eac394871b1f6147f60e18ecf038a3e5c23784711f4e0a0c31f9127049e1abc3be9196a3f7472c0fe51f98a7e124a8fbc43723eb44cc25c51f3850607f28f8c283013147be0c989c6a3cf0c8c12651e591361f948e051e392e6191c4c251e183fa477e1258371060a2d1a8e5d1cb049d47762f081aea3b717940d751d78bb606ba409c437102602da528c1c3038a3e5c52891d5850618fc8e891b923a70dd40d751d18bca179c3574d1184ca0932550cd11121929460e18465038a3e5c5288aa0a397092c5a3c2ab06920eca550c1c3038a3e5c545c281004229de31f81fc94a30a0431f81f5049605f41a4837505560c141d949ad935a01e44ed49cb8436451430d81fc934f457c0fc498f84ba092a4bec021133d258e0e081bf003e263a232ca7708ca07040de81bf038a258c08a8d47001203e4689896f19ca25f4649898f843a014a4b7c1c10376267a232c1c10376071423283b509da29dc31989631a8e25bc8f98ac103be344c10e8c9312fa267c672497d838206ec0c980d912e125be6b881c51a8e183c30081c10042007c672851d1926143406c898088cb119453b8963838206f48888cba88cb132c0e086130c1201a44b7846514ee358c2368d7d08a225f40dd81bd000626f44d38963001e2b0407d8d131ac635c40a08965950a0f324b1c1bf131e06f40e28009022607544e58d470062007c649446580d207040de86130c120edc4b1896508ca01ec4b4499f850203324b7c06912de1824309846c92df07040de896f13a625d403d899e92df07044b7808100f225f24b7c1c1037a269c03e896e80db09440dd81bd00da339402e80631976344c1318a51048a2f72542d0df096d29466be80631a2602646c780f90cea34b40e081bd00ca35a402e8cbb090e358c1db80631a26001400081bb037e05a42c3800f0126110c21c8a511a8e23c442b90b1150e073c8618c9304060fac02d4a519ae2358c3078601038206ec309801f081e147464983f30a1a2d1c542406d838206ec0de806d019a034c545800908de444465d805f00c2344c6b48a5102d101b60e081bb037a091403680cf2396002422181671542344c8888d7b80be32ea036c245038206ec0de846f00da2a848888cbb00be01846898d6902d629462c385531ae201be2868c5a80db0a043078601075207040dd81bd073606fc2218d7b1ad2473465d805f00de01b46898a5114b637246b882e30a3a143408e8b04a39b07040de80929af707040de8d7aa39707040de843d1ad235ee049806119752a2e12881c10376034c2378a8a9543094469681c103762a8423783ab01a6033c6a3826b003a324c5f3c20903ce2f9c4314aa184a234b40e081bf151609ac1408d471542216485490a103ce080c1048c9300b60fac1f24aa184a2351c0e081bf1af6080c10582091aee324c02d83eb080e0f946b188a32162430a545cd2d075207040dd83ad019a00740108c930472351c1048a8b10b22a1a545c1bb037e42a485083e903d204840918aa094ef070c696402b83822a2c0dd8a6f015e29dc565811d0c0e02ac4c083a907360bac0f68b39005600dc48a51c7915a0f9a565c1c1037606fc5658a59014a2ab28e1c3f10c9e0f948ddd0ff120146e6141824ea36f04ac1f491b3905a22b28d8c53d235f177430a51ad8c7a1ee439651ab810a00ec4008808a3530dd42ed816303551c4685090a907ce1c440f451a781ee468e153824aa33f18dc5e747d786261f5a17dc2fb0db21d0a8cbc5df06fa1ca43e35193849e092c1a482ad04d1463e1ab87a6a3170ad407b51898a9e150c39845cd8cbe17328c0c65b2321194e8c887a70ca645fe5e787a8a2f7062c08951718a9e1d5a375c6eb0c4d45ae099840500a9459e2c2843ea2c71b34896516184960dcc126515d8b5e16d4263515b812e024c15680f4a2ab180c0c684e922a3046408a830d2275318622f843c809b01346304325809a0c925fbc04d17ed2c760268b1c892701342494139809a04e28a5c04d2315451e0269196912b013444a4615809a18521d9c04d076544de28583e28fd7154c3f5512f88864486237843ca23f0c6412750b38d221a3c12890b2a21f434c5c6510b82822c5a5edc05d0fd92f665ec8bdb0eba2f5a884c01f043a07fa87ac2510495) (ReplayFast.packedGroup 6 0x23e2159c46f038a03bc1258fe504c63a2412e8251049e07cc23284190896261c50e83b305661aac356863d08e23b84517832f0f8e06942ef8179143227bc09189bc945f185c00281c501de092c7f282631d12112c0018251049e287431e8a2f01ae021440388b3086a154c31080990f763d2c2b28fe118ca28e60048be3098e14f42914a2f81a6179c3e3809903550ace0e28fe50896001400186170d621a4c486880d113e021406b846f038a3f9407784711dc2034400e81df181208c41594a09838a18dc7f186c5232212941ec8a0907e23f7250ec005038a185c1948377064e3fac3568f4b0d6215a45508692930f0714077824b04c611bc12e824f08e23b844c3837506ee035406986ad003a12b407b498783e603bc23282c5076507ce077826103e62bd24bac975130e1a244c149db843a26ea146c0210c7e0a3410041f381de276c0f949dd87e640824d7c9dd135e01e44c341f381de0984319862d0c6207cc237839f074207147f38fe3049a28741a38a218482076a50ec0ef038a3f747f28261049a0d2c1a3834d0646076c7f5878d13ba26bc50e8e8908a201e4510898708ce129c89385af08d928760779111009e284e1f88a1293fb16d430a49d5859645ea4ddc1dd069e077a4cbc21f03b90cc6130824c83e703bc13083310742001400181c513aa276c7f281f300d21ca4126826b05120d2c1a3834d06463b84048809703c2076c1d58feb01ae129c3188633016a03d47f38fdd10220094025878d2162265c4fe89af079a0bd42f941f3838a03bc4ed8fe513aa09840f989bb13db0d3412641f381de07147f289d305123a2413083a1088627b4126834b069a0c8c23581f31fd61a9421c89df13ba275e3ae89d693db03bc13084670c662bd24edc28313a5275607782610742276c0f0862d0c664644252849f095a285c4ea809512fe01f474d843d1d46111c74e49db859603ba4e9c2610495271e30d81fe88d727545158689145d119e235860508cd26ee1d58a1d13a61a2451043ab87561a2c34389dc8757276c3468a4283e701a40f98689144226bc5178079093603cc4c341f380d228ac50e89ad093603cc4c140ef838607147cb80ef03e619041d591c4933f0d2c12646118e5e1cdc2a087568757070c0e28f97003e386c1d583f30c223e921d5c1c3038a3e5c07781f30c8205f476789bb133e0eac1f488a30ffe07ec101801f1c36000c01d80d91d02447c4e34611838607147cb80ef03e619040be8ecf0c2e26ec00286111f4e2df4221801f1c360fac1fc83d90c563eaa4e3c1c3038a3e5c07781f30c8205f47678617137600143088fa716fa110c4cf83ab07d2229c41e88a30ffe07ec101801f1c36000c01d80d7012605c40c08f3903260542308c1c3038a3e5c4cf83ab13760fa445190b101de07cc32081fb003e386c12587290556271c2a9843f088627b43088fa493db000c4f1c3f30791271e07781c3038a3e5c0f98641133e07ec12582ab049e0c641d589bb07d2229c4a1801f001605f47678a510c2e316c7d486cf0c4e271c39787ab0ede3ecc04c858523de3ce24e3c3130cba090a4ddc99f01de070c0e28f9703e619040fd84650a0214347d486cf0e6e1ccc189824f06ee472a4cfc1c3038a0a0c7cb41f3838607147cb828303e526063228a150e1e27b2209c543227507ce0e18fb1038a3e5c077851514a211940f983ab07d222a441489810042007c7678e1b0c7e46e412581fb168e0aac1bb832704861aa479c84130cca064c4b889bb006604924c0c1c3038a3e5c07789808757070c0e28f9701de0eac00f89818c7e08020f9c1c31f6207147cb80ef0a2a267c0f983ab838607147cb8a5108de0eac76789811366029c31f86ab082625c20f9c1c3038a3e5c7d883e90c7e07ca4cfc01f044a07e20f9c8a921ae228c46281c3038a3e5c077820103f6002400f82030622089c1858e1b1f560fe4328873b1f5e045c26584ef096a3ea2077ca51038607147cb846505a603bc010828101aa267c23789c71f52278c30d86210c7619040f98fab1f620c0c184850b07d2213c454873b21ae3ebc25a84cb0e09278e4f181c301de07147cb8021050211940fe83052395278e0e181c51f2e278c0774a278ac647da4e3c465038607147cb80ef050200844e382e10c820b7c8fd49c7838611940e28f9701de29441408021133e3ec44e381f303fa472c4f1c37103e907ce0f9824b0e52269c15683b2938f29440e181c51f2e03bc140802101aa11bc1698003060a0c0c18481fd0c36188431d90e50a2a3eac451884f0e7642c47d7870509d6132c7d283f10795270e14080210c7e47840fa49678c762f3a394c24f0692092a077c72903863b3c52881c51f2e119407789c30a2a3ec4170864105be259c1d982750496472c156825f199625c474080d91c35266613a8991855e092a4b3c1c3038a3e5c52889c30a2a3ec4320850d1f521b3c4b383a1132211bc1ef89bb05061aac25491810c4d264652889bf0386270c28a8fb10a1a3ea436781c51f2e264479c8999069226de141824a933329440e189b7049a09941aa8fad1d0226640a389c70a5a22944de84ed08a23e924c8ca5101fa2636190899081df070c7678a51000a185c0c98f39130203bc190898d1f4e278c21b8553234a05aa4f1c1c31d9e064c79c8981131a3e9c1908a51116a))))) (q (q (q (ReplayFast.packedGroup 6 0x17643be87c68c9707142428fdf13e23f741db80ef049a093c13186a5224e16bc2ec846d0f8e1a8430584a30b0a1de447e8fe109fe189c7f3862d03ae13547f18751139e28cc3258a0c93e30e041bb824e936703bc232898b04ba18cc13089b313d202d24f7c54b0a8e33d24f4c37922bd26ce07784651365279635289cd8f0a26f63c486c90f5126ce1d989b303be0c1405a49b3858a03ba4c5c633101d261e8c789ed0f4d0df61be87c6930b0ddc3e348f991f210f24c1c6a713031abc4b4c2a9232124462ea86150a7e14f467a490f8272177467a853d0c2923e631989868e2717548fc44858e260a24242488b88920f22242c1c511161212389c713049522ce4bb80af12e11eb605380a513651c4e0e288f9049e002c4598e8901de3f942258251090a11bc30b84711dc2007448786ab0d5e1ac43498713121a035c44f80d31812179c31987ad0c4d243e30d863d05d202d247cc1c511663a247f2844b04a2121423784711dc2035412780d106ea035c38986b10d5a1aac2f38a2f0c7a1f1a459c1c501de098c242824b0512222e2388ee0890b07140778465000a185c488848504c64584125824d04de18cc4458fe51fba226c2238c9084df098c62e82b304de0782445c0ef000607143198fe518263f72408c56317a9121648881c501de001430b8e8911f23f74319890f1fca112c21988b31172241446890d7090a25a412881e1056e20447f386e50f16222a4b4c44b038a185c34a878b09fa3f9c445c78d1fd6222c2768fe09117071425b85530aca3d2c04c8655865a156e3528784890b001430b81c51d123f9422584331172435c45988d1120a201c48888f91fba243c0778633076a10646a28d490006285c44585b5141611a4242860b094a25a412880870d2a16ac1a286550daa13ac7f084b5096e14ac2b1855b12d734243cd4655838a03bc7f3878d1fd625ac4f481df0db228b418987570ea619548ab496b945603bc0e282b703aa1b8c4e687390c8e19c47f14969838a3a247f2844b142e106448888f91fba243c2da8469094a03bc31981e108d62044607480f849a092c0ee81e1101a0d1c40749118996243c4b481c51fba3a24224891112d6001430b84331166241485883eb01de3f941f88c091fc608cc0ee82510d261ac431b866c92f3153c89d496b838a3f74077862d07e23f8a4b4c1c50996243c7ee80ef12d218b47f28fe3088e0fc4488496981de098c232893d98ba0acc0f0824d04964584137c34704dd24a68b083b29223001400186171785243e07780050c2e0ed467a892107d6110c66c48f9800a000c30b8449173a0f3245ac32d02d9204647b80ee901f0dcc137c2a5076502d60f980ef08ca09bc13c8287076602d4406c8b503c1202611781dc816b03bc137827908ca07cc14383b3016a0bbe162890a816b07140778fe504a22034137827908ca07cc14383b305663a241448ee104d638a407880d912f2262c05a82ef0d6223e4389c0050006185c0428693101e243a05ac005000611bc4de80b5010a201c40842ef800a000c0e286a705de18dc31e80851fc63fa440483f90e262442406c1c501de09bc13c846503e60a1c1d982b31d120a24770800500061a94350869b05de20ec128880d121638a407880d9130624a41018313046246ac4c286451fc524a60ef80ee921708bc0ef480d838a03bc7f282b31d120bbc77084650c2e0754187830d058e19ac7f38fe3120e203406b805b07d6067c7ef843d224e128c2d785d90c2a1014236480d84a2071474480050006185c042880d121a1a543c68feb0f723fa439d8a1f18362612483c1c51d123b8471480f101b2478c4c1483b81de20ec45ac30b03b920ee0f080ee86cb0fec1e442ef838a110c21e8fdf08963f92159c26318ba0c2c0f0426f83e603bc23281c50496093c128825d04c63a247f282b304de0ddc1d982ef107627c44f08365116a23e6221844b087a3f7a45ac96b038a3f947448d451a9200140018617142e23e48938a291fbe05e421987ad116a22cc31390a9100e241431b863d010a021c34986951fc63fa4150859f0d660d141f283e90a220e4c1fb88ea907707147f28e89137a178c34f87ad0c4e0edc1da846712d11eb61bb87ab0632071430b877b1fd61f1c3638fe70f1a1a543b486b59092242a137c2b3038a03bc1258fe504c63a2412e8251049e07cc23280050006185c13786af0d5226f4358849f0d264644483890d121642a440688bb11c6021421980d71fbe0edc24086271dc203641f28e2907d608cc337805b03be1ce43738315056e3f9c1d986e106521e347f5426f838a3f9474482510c4218dc31e8fe31fd224f435689bd13de1ad4137847d02f11ad630b89fb0d26291c389883b120d09be0e28fe91fca094435a826f038a3fa428a90e5147622a4291884d0a7e260438a426f838a3f947448d451a920014001861721ca228c4538807120a1f94043869508660d143c58fdf08721e047f5875d0f5a27944fb826f05ae24a24f7c9ef14461c3c3898a1f143215042ee8522937b11940e2844308a2112c7ee8fdf130f0f64240914b087d24f631b81c51fca2824362844308a20f647ee42b3838a03bc1258fe504ba0944127846f05663f7c21e9127088623e43578a090d5923e62a98319038a185c3d583770bb21df47f587c70ede18f449e86ab120a) (q (ReplayFast.packedGroup 6 0x18cc20891d50f5a37946fe884103591eb63d68eff1dfa0fe439d8a108f5b1eb401b846f1d4e3a9428a873b109d25b607780b5139620ea49ec61b228906b620880371c8238e471f845107e206b201bc0d912da25ec01b89729077092c05a80ef08ca098412e83b306e244fc05a863f01de1194130825d07660ddc1d5883b0c1627023d6c93d137e1eb44b8493d927a25dc057897e927b028c3d689e0907702d423280ef04c209741d9837104c608740ea8327227602d41008009022e32bc08947778f4e1c1a1d5c0b501de1194316821f0c7620ec335877711660eac125848584ba12121d5c245075522ce126824f04c2097413f83b290831eb4459483b88ca03bc05a8999075612148dc4777843e18b418781de890b098431d821f0c5a09140fd837103be0c0c1d943ab8c5a265a05ac0ef08ca07142428fdf016a110c21e88f91fba0eac061862d1fca1144299ce8908d7098c49e43ab838a119407784851fbe02d422188f91fba10fc7f284511d12098c12683ab012e16c43bb85328187127c4d440b5838a12147ef80c3087a11bc4d98fdd01de11940d683eb07e20fcc7f18e290c5a18dc11980b50cda19bc4dd89e90d8609be18483b2835b000c66040c3838a26cc7ee80ef035a030c235849b0c7a1a943dc824b1fd6261c43a8fe504de180c318862d081a3f9c5058fe28f4b18b4325c63922ad11ae06181ad0f7207142428fdf0f4a3f9422c8e890946129c061883b13e21eac0d683b701de119430b8feb130e18f4355827905123b84235825104c20ecc5008fe30c96243434a878d1fce18c41c7464b838a26cc7ee8003113e2812235c1c51fd612147ef91270aa6001430b824d12ea11ac18c864b014a1dbc19089471e9621040ab47a5818607142428fdf224e16bc2a987ab035a26cc7ee80ef0006185c43a824d063227dc7f587a50ede18f413789470c5a227c5028fe2907707142428fdf018626cc07784a50d32449c2d788750d36092a061c1ad136607142428fdf107610e424d89fb0186071424d863d1fd603bc4c3826f0c5a26a634e898f232109be0e28fe51fba12147ef83b701de119431389d70b6a21d449e846c818707142428fdf0872126c4fd8feb1fba0edc7f2898704de180c22f85bd0b6a3a2406189a9048a26bc4eb86270c7210344d68fe293af071436386cf1fce3f843c684d5146926be30d86a884df071424d80ef08ca21d4236824b049a4584137861b0c3a18b47f189ad081a04e42a5872c930f16ec4c349ad838a12147ef8439093627ec7f58a0908be16f42dd8e891fca030c4d4824522e526a60e284851fbe03bc4f989a9140d030e12580c312ea26bc4d6868913ae277a061c2a7018603ca504c1c51fd6126c7ee80ef08ca21d4125824d06e628247f2846d04de18c47f38a0b8f1a284a504c7a5049927ee07784650d9a1e043c485bb069a0ca443a824b08da1ea4318826e907706b40e289b3090a3f7c07791270b5e27ec126883b10e928161f883c8940308c43a6867093f707142428fdf224e16bc0d689b301de119441d887504960dcc236826f0c5a25a48de47a581de0d3447b87a493ef07142428fdf01de26cc2d7887504960dcc2a98fdd08ca000c2c2846d1fc209bc3188fe7120f13544b2483b894a46f2325c1c51fd603bc232832f0766057441d89af0c621e347f341ad936607142428fdf01de06b4325839913d2241c1b9824b13ee10e42d786ad094a21d24fbc1c5090a3f7c893849b01de02d430d862d1383464435449078c960a1c127464b936606b40e284851fbe03bc232864b049a093c130825d0766241c34e84a5224e16bc43a4907838a12147ef824f051203bc126826304ba27044f984390d4e186c31b80b51fc60c0c18483051216241a4f9c1c5090a3f7c12680ef224e126c43a85bb0f0a3fac4f98a050eba28024f9c75f0eca28f24e0c1c5090a3f7c12680ef140e270489389a909363fac43a85bb0f0927060e28fdd090a3f7c07784390b5e1a9c43a863709463f8c1f88a149353449c520849b0ec221d42dd8a4c8e1f0f7c25c464b936606b4325870f094a1ab412289f30c361a9a387c1c5090a3f7c89385af01de119443a824b135207142428fdf01de449c2d78875049606b430d862d12d21a9a325c9b3038a3fa47ee80ef0c963fac38789c10c0616f42da85bb1fca27dc318862d1fce3f8c3a8878d0e76292a4fbc1c51fca3fac077846513ee092c394825d076627ec7f3878d146a135405a8fe1060e03ec08a49fb81de0b1c22a8309016927de12289f390760b9405a49c1893603bc232861510ea23dc0e280ef0c963fac7f48fdd1fce27043168fe5130e3f8c3c6873b1496152c50949c181de126c43a824b08ca26a6137846c8e1f0714242847d1fbd192e24d81ad01de0cb438782630c9617e4236470f838a0c8c24d84851fbe10e40d68fdd01de1194125870f08da09bc30e863110f61e02387c1c51fd2180c2da85bb0f02187436886c910763f847f3875305ca135451989f30e1e28da325c1c51e96126c2428fdf08723f74077826310e611b42da85bb0f021b443648fe11fce13544d48a31028206ac4e041ad838a3fa47ee84851fbe0edc07789f10c96273c893849b0bc61a943e3824b01321a7c240877b04c623f477085a9035a189c2368fe70c5a180c7f18751081a1cec1f884be939f) (ReplayFast.packedGroup 6 0x28de1428277076528d624d86d122ba1b445f191b1098d28c61e4841d07c928be270888894570ed467a4a1d896e444c3b6406d8c722e7a002c0050c12180403684af0b1e16340de81bb065a2f7237bc2571295001637b8005087207040de80931469241e1f48af709651bde24080048a3707040dd897c813b027402e806319610276656805f19a90016515800480571ee48de4005887a110c01581c1037a0014000809d19f201740318cc91a3e121c888858b1b2e37146e68675146223c41e688571439027e135911e813b02740e081bd090e28d204ec43d088601b41d483a3075a0e6c2a9809f0a36017437b809d197d1bde02e843d088601b42a9809d120e333a04ec1c1037a444404e451b8c1e18043098609194a241c681409f887a110c015860f0c0207040de86130c1206fc28d863108da02746528cd7145e02441288acd0406082c1088cdd190e007c029409d8056184c1d6919100c6027c04e8d9b0a3e1bda04ec063087a1824309846d088600ac0de81bf000228dc1e483cd07d60fec265809d191603e408a4a3780c628c644e90d7114221840368553096e287626581c1037a06fc000811b0122045415b825101f2074c686451b946a10f4221802b0c1e18040e081bd0c2618240df91110a36329466b8a1d145e2b341018211190e287c0294a2f8c12184c300860f194a0fac1fd809d190d28760e081bd04a2024228dc09f038206f4888802b0c260eb48c8843d0886000428d8d3b1b3628741e488992142362c28f8d58943b366c1f583fb013a328a28dc09f00c607040de91110056184c1d69191087a110c28f86f7145e19d428d8d610b16343a28dc02b07520eb430991910a3e08ec031806d0a362872517c005000228a647890b11409146e1db84af0c1e18040e081bb0b16458c6938d0d0a36082c2858b38943b19d404f81c10746182400087a71a86362c1058863143a215c34181ce8def34c468b8d4d0b16082c37b8da68a3f18fc14186aa813b07040df8a1f00a900ae31b83b7146e00ac0368553038206f45178487013a2f3c28784b911a600146c78d7d0cea186204ec4af1452341c3078601075207040dd839b037e147c1738a31013a28f405089b30242294a04ec1c1037606fc04e8123136528f60dd81bf155604845bf4a31838206ec5188a7b013a2d4a518c1c1037602840558a669453368c257860f0c020ea40e081bb0c260e6c0df8a29019e146c2078ca9004214341f982eb17ea2dcc08e8ac4945f01b40e081bb0aa6290c51a402b946e10f40e081bb147a00ac13580d3146218dc5174a3180da12bc5268cad00c6292c658402b8aa601b451b8a3d087a07040dd8a310c7628bc523802b0042033a015c60f0c0201b4257851f0aa6143462d8a4d190632b4050802a949b01b4257805f00ba3354525c58b0da5291e0e081bf003e08a40294a31838206fc5188a290a1a12e446690a921420f9c1f5805b0406079c65b805d19b9290e4be8a2901a609ac518c50d07360ea417584af0c1e180428d8a430972233485490a1148e35746698a312135291e1f381c1177e32dc6478a31006a29f2521c4af0c1e180428d839b07520bac0e0850d0972233485488272142079c65b8c8f14620f9c53e8033024d28f60e081bd090e444451e4a37876e1bf451b4a418c1e182427f8a3b875206f41d18a3a947b18241d1806d095e183c27f83a9037a28ee0df8a3a946f01b451b84af0c1e18240e081bd090e13fc1d183a9037e444451dc2d10235241e0008906946307040dd81bd037e28c251bca2b1469027e0e081bb015202b404f8a6c946b32ec02e8ce494670fac101866e94632a7403589b2945f184c3048b9f08d928a60e081bb21f9285607c8d1a80db281c0368a2f142a01745158a28945f281c6bd4a2d838206fc0294a2b838206ec144848101a528a667b858719a9288e3148c72943f183c0e08613037e10344fb805a940f06f40e08a06943b2ecc0508a74943343ec0e74a1787e608245664a1587520e8c1d6839b18b2161c658406d80da35a40328ce480db0a24036824a94270a240664a118512093a506c7490e01282e0058a098c7a1b3c3134a0780da02424fdc78d17d927de1d483ad0486007c11d49f3868a1e6a4f0c6290e9219ba4efc4cb0235275e0dd81bf166e047455849cb838206fc5ca8abb006229e24e3c30b060607fa4b8c3fb0e760f2c4b886509383098457a49bf8ace12e24ddc05300b212ac2d449b394de047452c49af88e220724d6c05900a614fc25586148a4b0a8424c848a8a4314942fd852093530ed42fe85fb0819265e87f8bb892ff0f0425a497b8bce06ba4bbd107124a1c6a384c45d0e1125d625a8973a1be0f2a4b8c89f120125b63209156927b120421e48418ffe00ea41dc18102cd02d60ff83790606013201bc0b5050600da136c01f04da0c3418389c703bd1eb6131824c84db014c1368d98875745141d94037806e093a0f9c4cb022d03be2d887a6806f02d40778465006e09d413f824507560ecc0f9834703da076a1d5c0ef016a086c0d6c2c503b500de1d580b501de20ec1d3821b0496098c4b68021003e03c40d68ea11df200dc186830703be186c0fd40379c7e02d4077821b006e10443199144835b02d4077821b035a24f40fd41ad874e03c407780b51662086c1d582d306120c0c18382df03be))) (q (ReplayFast.packedGroup 6 0x7b447e823a8ec306f41c58b2d0c120e8c4de87a68e8b1b243c445a3837a18241d187a70f521b244d587890ab318041cd86fd15910e2e0dd81bd15ce0d840e08a630eba1e2c19c838b16560c0429d85590f0a168c321874505260a8457e869b16511d163c5878506021f340de81c114c606ec57381b1108e214448e86bf0f26446c59486990d362c8c57e80a504e1168e180853b0ab21f340de81c114c606c430983ad23222ca41508499108e446c4a9878b0372168c3cc873b1ba61d0e36687868b4706f41d6861323222ca43228b1b0382298c24c853b0f9a06ec57381b10d0e2c7c2d181970bed168e30781bd0c26168c59283cf081915663e681bd0382298c0dd8ae7037218040d88613075a0e6c6eb85590f8e042c2e987430c86464459482a118651d0e0dd81bd15ce174c3e681c114c606c43a18b2905421264423885512761e543a34743837606f457385d30f9a070453181b10f6a256c4af896122fa211c3a382930f2a2bf4475869d091a2c8a2acc7cd037a070453181b9037606c438585590c861d14497893b12aa211c14982a115fa2ca434d87b10215156638581b91bae1f340de81c114c606c430983ad2322373459482a10c8e1a244238af315f224ec3a182fb0daa1f4c580438b86721f343c581bb037a2b9c1b081c114c61d740dc860f075206c430983ad07161e14085855923221d543ab8b290e161b5415087b112b225848ec88470f360be42d18b010dea2c922acc1b9037a070453181bb15ce1564655803300622c6c3338af28ab307040df85590ac2199c0294561838206fc02a4559803a064c68543e180b600c4655438b8f16183c30083a907360e2c3e387530d921e1a1c5c1bb037a2b9c3ae871f023a2c1a0dcc601037a0e6c3ac81b90f8e0e2c38f871d07c215643ae8561027e2c9c0918b068ac306ec5ab8121170915660dd8b67184e048c5f943e18eb218241d187a7037606fc1f086bb0ab205046e34559837606f456d8529823a2c0a1f0c1bb037a14a21c5c1b90c120e8c3ac87a7037606f41f0838b0a5305340a3876115d90e2e3ac860107361f1c38581c1037a2a641c585290f1e050452f8499091a2c4c34c8b0c8a531aec29d83010c120e8c3ac87a7126e1f342b08559038206c40de8613075a14a44758643127246443a1879110aa1edc0a08a5f05422c4a3dbc1c1037629a41508b68871718241d187590f4e24dc35d860107361f1c38587b707152a660dd81bd16d6050458a4937837606f45dc47b7838206f43c7814106d6297c57d84990d362c4a3c7c1c1037629a424c848d16d21a645b046bb837606f40df8a9902822a921c5c38b07120e342b08559037606c40de8613075a14ec29488eb0c8624e448d91910e861e3435d8b6902822c4a1f0c7590c020e6c0dc87c70e1618241d187a7038206ec0d88613075a06fc1f09191126e1edc5b38a83185a2b0c6158c290f9a0d14180853b054212643c78195108d1ede0e081bb03620c6c18e875d027e2e2c5c68a710f6e2e2249bc1c1036206f40df8b11165a2cac5318a9f16520c6c18e87b78f9a0c0429d82a10932211c3c7c93b123a1d0c3c686ba87c31d64300839b03721f1c385860907461e9c0dd81bd0c860f8418d831d0f1e1edc595813f17151ede3ae870b03621f3c180853b0e8a24dc49d88b1108e1edc2948197038206ec538852505262e2434d8b488f6f07040dd8793027e29c4292848d17121a645c04793838206f45318525091a2ca434c8b228f1f18241d187590f4e06ec0de875f13562cb43c787930dfa373a3afc13f0b562e323aec1bb037a06fc557813f153d14a63e783010a7642fc3a243e1838206ec0d881bd037e2d9c5418c2d16222b0c61587cd0b560c0429d8745126e24e4458852518521a6461185d1091a23aa0dcc60907461d643d381c1037606f430983ad037e042c3e5875f0eba2d9c5418c2d16222b0c2e985ab07c20a8414e829318522e845ec91910cc6199434e8c2b183a308c29d8033092e02940dc43e1837a2c4430483a30eb21e9c61685ab068a06ec5b385d306de06fc56181c115061f2c0d88613075a14a41c9884712c21edc3858bc3185246441f08c2b0cc2307424b853910a90f860de8b110c120e8c3ac87a7185a16ac3ad81bb16ce174c0df8ac303822a0c3e58465036214ec4758497091a0f825e1c1b1108e24740df8ac303822a0c30783a90932149442a86430a761d54615452983762d9c2e9836f037e2b0c0e08a830f96183c1d481b105fa0bd418082f917422fcc6158be9175230a424c8bc30eaa2ac43858721184a1edc6138529127d2f0e32186670916307448d853911d52ea630983ad0cc646423f7c0dd0ecb2ea43f7475f837606f43b2875f221d1d760dd81bd0eba2ee68858b6c96b707040de83a3075a2d6a5dbc6a50f112ece53f88ad07c92e761e28b959132227485490d707ca1fac25b4b7f854609a25a9c5d50a392ce60db81b30a1a049259bc83d02a52bd61f88bb69593467c3e34ab1861e1bd43ab4aab855a03da550c063000d13de27884f70c2929fe0e2800694f7019c53f4a798d061b9253ac5a9094212b43564a6d937e159c8b44a59907a055a529c43f0936449a528c5af08d1293631984ed07b9278e00a89e2949722f421b4a4789960462521c5e70f8d28f62d78a2b09462442220c3b70881) (q (ReplayFast.packedGroup 6 0x1aec05281ed038206f40a08a5f15f6028c24c82a10fa2052c2e486bb08ca06c429d814311d617dc43f891b104a09cc24580dd0c8e04740f480270529050e0de89a50c1e07040dd83a30c2618242ce85990aaa2c5c58787a902ea05dc34f80d319f233dc32284eb081a2c2a052c13f038206f40a08a5f134a172435d86a10d4a2c340528177028607b654c81ed0a51050e29d814282ef06f44d283a30c1216742cc8b17161e05ce2f887a8828707040de8a5f09320a843e8860f0362184c47585f71236209424580dd0c8619140128415161504fe0dd81bd027e2d9c0b98c2902860dbc1b5810b0d362f5a0a1c1bd027e2c440dd8b671406184c1d68173185246440ba90d3068a16ac0df8ac3028630ac29d830102ee070454181b903620b9408585d30f6a257c4b088eb108e12341498c230d3a2f5a172c1c1150606ec5b381b10d361a645eb8c23052617442468854853b174c6d041f192621d1a0bac3a30c121e9c8cf87a882e706fc09f8ac3028630ac29d830102ee280c0de8b1103822a0c0dd8b67075206c41d18609075a0a8424c81f121a61e9c3d486c9053a05d419e834102e62fa45e289ff0df200940188ba103aa22348a68242853b06ec0ca8b6682eb065c24c82a110aa0e4c0ba86ed0326136a0f8c197068a16ac24c82a10a760c040ca8854828705dc09f8a03037e2b0c0de8b1103822a0c0dd8b670372183c1d481b107461824172814305fa0bd417c8ba117e62fa45d481ed1852042c24c85d303e21ea43a987d721a61c2c60e85ab0a7243620f8c1bf158606f458881bb16ce06c436a86f50de2309486985a50a6a25aa0bbc13f140606ec5b381b9037a0e8c3098609075a1f443e587cd190230a408590d323221a5c8bf4143827e0cd41728143037e2b0c0de8b1103822a0c0dd8b670372183c1d481b1074618241d68393231a34143768c1903e247644368c1d053a2e840188673184a05dc3d4875721a6190c33085ab0336085c61481c709321a2406f8bc500d209a214ec13f066a0b940a181c1150606e45d4829d093230a219aca0303762d9c0de836f06ce042c0f68bf285cb06f409f8b1103762d9c1d18609067a0d145f482e521a50a760df8ac3037a2c440e08a8303762d9c30781b1072646348ec81f1183a1f5c0bb8c250b4a14d40cb885483e3306429c865682ef1b5437790d30b561e6a0a1c1c115060a741508ba1175230a209fc1b9038206ec0d881bd0eba07c409f8337139229c40a185eb0bea17bc29a852f0a7214ec5c18b8516ea2e2c0bb81a702160cd41ae8847053a0a8459d865f17110d7630781bb05fa0be459d8b4d0dea1f5a19ac60f075206ec4b089530f661c2c3a986d50dde1bea0d3c60f0c020ea41cd871d0eaa2b243a94177837627240de835d06c62d5c0f6810a828706ec0f8813f038229c44e483370eba06c40de8143167600c414e82fd034e042c1c48b890fa2126419a835d16ae07b45c5864713fe0bf414e8031037606f41d183ad00d201e459e812f04d220d40e3886f02ed0cd617e8334871307040dd8a7103621a6434d8b8101a62d2424686bd06be31e43f741a78eba0bf40e081bb027e29c419b81b10f960d8c19a4143837607c409f81c114e227243ae81b9036206f41d186090b46050c1c482f506020be45ab8b8b169a2ea45c4849903da042c0d3870b0e422e142e587b312be23ac3af82e58de21ea20d3c1bb027e070453883370c1e0ea40d38755181a1d7c5c686430daa1e6c4a788b10a4907b6307860107520e6c38f8755159230320a1c1f1027e06ec4e48143037206f41e3835f06ba0d8c5a48b57021607b434d8b8909be2e34352876107520e6c172476188ca1ee46eb867b0d0e449c85b8db889bf0e8c30487a70f5215643c743c783e204fc2d181c1037629c40dc81b1037a0e8c30483c705260a845a48b890cbe1a7434d8b751702042c4e684970b9e1e9c3da875f127d0f1e0f8813f0b4607040dd8a71066e1d740dc860f0362211c68289531aca195c5ba83c7169a137c5c587d70daa1bc43af86fb8f362e3226fc1f1027e06ec1e38b4d0eba070453881b10b460cdc6828d650726195c5ba865f1712113442388db12a6050c23283a30c121d843d486d50df62e0c2d28104878f06c40f8813f0b460cdc6828d650eba0f1c0974105825e041426f80270fb91d860f88337027e06e40dd81bd0ebe2e340cd879b0db21a2436a8b4d0fa62cf232fc613075a19948c84657806604ba2d1c1bb0fa21f3c5c48ba917150f1e0dd81f1027e070453889c90eba0e8c3098609075a00cc5ba83c70fa21f345c4865317190f1e0f881bb027e11943ae81c114e2050c0138007114200cc5ba8025056e272419b81b90c1e06c40de86130c120e4c2268105163e0e2c5c183c7079e369c20b865f0cae189c5e786d109fd0e2e0de81bf13bd0d8628684b883e306f41d18609037e0e2c59687a903e21bc4377811a866b00c414e8ab683e318241d181bd07162cb43d387a90d9206ec573836113561d7430983ad1656168c8c88b290ec21e4c19a833315f22c0437c862703e22bcc3238d7683e30ea41d681d5047607c41274793837a070453182a10a760c043e786d503762b9c0d8884710a224ec35f87470c8e2bcc3c980a3014a2bf43528b228f2706ec0de8ae7135604741388b0715fa1e3e1d483ad0d42) (ReplayFast.packedGroup 6 0xce48ec88b1111e1e6c245853b0daa190c3ab8aea804f04140de813f014a05340e081bb028e296c06d8ae909321f444cd81b1074618240a08143004e149448d817311d5009e09f80a5029a051c0a08105037a07040dd8a5b01b62ba424c87d1029e06e430783a903620e8c3048643004e1c2c3dc87a71bae2bb42ce83390d1222444578b3d23b245f43cd86d50eae2bac32382fb15a61f4c56c40278c86050c0a081bd0376266c0df8a950c1e18041d483a30c120e6c3e3875515d60c043228add004e05d40b9c59d0b322bb40b98ae282eb05040de81c10376296c24c87d1037e2a540d88145999a22ba013c1bd038206ec52d84990fa206fc54a84650c1e06c41d186130c12009401384170fda25243d48aed0b3a0ce430c88910cf647643ce4143837a07040dd8a5b0c1e0ea431b863f0c7a1a8434f875515ae034c5708aeb014e341c67c8cdd0c8a191c0fb4141837a06ec4cd81bf152a14bc29d8ae5034e2baa082c1bd027e02940a3814d0376171457085c70216266c1d186090d3e041419c833315da2b643d486f90dd50416052813f029a051c0dd81bd0b8e042c2e28ae10d4a2b5c1af81bf152a266c2e18ae5034e2bac18085eb0382296c06d8ae909320a843e8860f0362184c88d83930c86191460c8add082a009409740db827e02940a3814d037606f406d85c70b8a042c34c8ae081b704fc052814d028e041406d81bb037a266c30983ad232205d457683390b3a1f340e08a5b037e2a540dc860f075206c447585f712a220e43cd86d502822b74019814315d62ea43a9805b0e8632aa0a1c1bb037e06f454a8301025d050608281bb037a070452d81bf152a050432f8aeb15a60c04018812e820b06ec0df81bd152a14e429d8add02822baa06dc0a5037604fc0a68147037a266c30983ad232205d457683390f9a070452d81bf152a06e40d885ed091a125c5708add0d321a740a0810b15ae2bac1b18293060230ca052c13f037207040dd81b1037a0e8c3098609075a1aec05289b915b629a410b810515320c0406d85ed0932123424b8b6916c22d7434c869d0ca6042c5a2893706da0a4c1a28c3281b704fc35d8105153214ec1808217037606f40528adb0b3e070453481b101b6042c2e385f71072050c32b819916ba00c432f8b34828704fc35d8105153214ec0d881bb037a029456d859f042e036c08585c711d6246c4a8895f038229a40dc83a30c122da429281ed0f6a1ebc3d383870e761e6c49b40db842e04fc35d8105153214ec0dd81bd014a2b6c2cf81b1028a17dc41c882511d624e418081c114d226e430983ad03362d840a191910d36190c0ba8b450e8e24dc14980a70dae195c06d8b6302ee2d720a1c1bb014a085c09f86bb020a2a6429d81bd15b6167c0d881450bee20e418081c114d2183c309814283e319dc0b2419b842e04fc35d8105153214ec0dd81bd014a2b6c2cf81b1028a17dc41c8301038229a430786130d32050e0a1865716ba06640128414833320e40974145827e06ec05285c516c21a9412741438c8602940dd8b69027e1aec0828a990a760c040de8adb0b3e070453489b9037218dc0ba8525126e246c4898345089a47640f8819b0dae1b64343868916c62d2c5af81431679041610b81bb014a26e409f81bd028a066408285c30b8e2d940d3810a842f06ec05289b9037a0e8c3098609075a1f443e587cd16d2042c5b691910ab21ea20ccc1bb014a06f456d89b9027e1aec30783a90a6a14bc29c8b6316ca2d740d3810b02821edc0bb81990eaa1d5c55887210dde2d2c5a78937067e0be41b488e6833305043db81bb16d205140e08a690c86199c59a803101be1bb448d848a82ef06ec0e08a69037a2b6c309860900d201ec0cc8b5e8283184c1d68140828b06ec0e08a690c260eb424c849716d22d740a0c6612321041609f81bb037a029456d859f038229a435d81b10c260eb447588910bee2544438911d22ee20e40828b6923222ea43308b3516ba0bf432b4105827e06ec0de80a515b605142cf81c114d21aec0dc860f07520e8c30986090d620a8408286d50f521d5c3a989370c8618e40cd86870d122d7c59e814116c6050c5a582f904b2195c034819916b9050e0dd81bd15b60d140a180691101050e1d186130c120eb4134846d0c5a07541e7866c828306ec0e08a69037a2b6c1d183ad0dba23845a5806904d2071c0ea8b3500620bf410b41058376070453481bd15b611941d1860913e62db43d486ef0de22d8c5a582f9067a195c08240a5838206f409f814114be050c5898499054206ec052810b0f9606542e486bb0372183c1d481b1074618243da895d12be22c4245864303da1e9c49b859d11d614ec54c81770ead07b61d18609139905de36a895923b2257c0d881bd0b3a1e6c475833f0a6a2bfc37a8b0e828706ec0de80a502161f2c0ca81c1027e050452f89a50b921aec0dc8613075a06fc8c8864302ea1ed449b878512b6257c4b0859d1bae45f40a18a99175219841f08af0828707040de8a5f03620c0429d874711d61e5c2468847161a0a4c34e8afa814b06540e081bd027e050452f89a50b9206e430783a9037606c430983ad014a2c4c8c8869b0d2e1a640ba8afb161a034c0bb89370526028c2468cff1a161f343dc919f1a0e1d4c6818a990e7a1cfc6db40a5832a06f409f8141134a)))) (q (q (ReplayFast.packedGroup 6 0x7a4135836d0e7a1cfc3d58209040a09c4357887f10fa11bc60c895d21ca04bc14e88a9105204a22cdcd071e5a3c8c2cd867510da3cd22cdcd070036070c30e86190ab2171c2218501087e10f4452856f0af211dc27186148a0b194c446850b0b36141478a85d18036070c25a8421119642c46c845058b361bec3ac879919e633bc28582dd096a233446590a9104e24948588505187a0fa45e4871b1b220fb42e8829d089e24fa2cdc50b0386432430c855921ae43fc2598505187a0fa42cd83ed0836171423a8cf319de2322446cf190f323cb2443cd911132227485490d707d21fac2594881887e10f42a9846f120d21c61048a8703ce217612890a48b933bbc7758cdd0f323b942e48ee710ba19d4778886d8b0a459c89380fb146921763cc8ee5108f070c30c855921fe110c21e846f21c917263cc8ee50036142c2e446ef864a1bbc76d47cf87e20962377cecd1dba187476c87cf1daa1f5c26586ef01f61fbe08b84c70a86175429147d7838a1f5c7698677088e186444f8c13078a00042ca83df0cf51f5e66b851501f619ec33a8edf0fa316148b38a35224d19ee16e81c50c3618643e4897721fe1fc43d583e90cf62efa2e3d0ff113e171a3e7cecd0c36135428584b5119a42a485089250f6f0fa42378abc8f671ce41c447b18036070c2ac90e321b51ebe89a81e68f3b44d425a426f87261a1c13783888f2f3c5c3cc8f2a8ec3159403390c08847108c25b469780ce2452192cefd077618d434b83250f2e1d823ccc677088e15623cbc5ed0f2a132c77a87970386186444f88bb1df6006c0e1861d088e430c77b879901f63284644879b80ce3af23ccc6f507763bdc7808c41014a03ec08c853704a2062c49447959dea1e543cbc6771df51e5638f85588ebb1e3c3ae8793879a228444e886111c629e40e9475d8d0a1a040e9875d0dc91e3e00d81c321921f242ac88e310c21b9434681d28ec318747668ed31daa3b640e28743088e132c07d84c70232154c0c090c500ce3ae23a1c1c50cee186444f87c90fe2111c66b861d0c36304c1e2800107d643142ca855308de03ec60184c70992138c28c86150d821a9c355871d04d6313c33846eb94fe1f22192c5ed0dd61d0c7768f171db60714795801b0cee111c38781650df2132c0338553064a3b1a3a1c4d50e42070c26a87428843108421285a48ebf006c342868103a6314c3aec8e310b91d0e77a870f1df51bb616986ec8e433b3476981c51db21c3e33b84470c32227c1e683c5000216541ef89968dd71bac7768f171db63ccc0e285630cf21be42238f2a8df3186445d889f2192435c217870f21851bae37584d50df61be238fc4471df51be600d81c30c32227c1e590c921ae367c37c46fb8df619e433a8f148df73c6c33b8f2e8df3070c30c90ff1b491bae26a8ecd1da63b7c0e286bb8ac619e486d46978d2e187435e86bb0dd51bd60df81bd02351bc679286751e3d1bb630e861b0d4e196439746eb899600dc30e8efd1dee3c0477d869b0f1a432430c88f5109243fc46c88a52166140435883e908de1baa35ec61d0d7a1aee35d8ef68d7b1bb401b8efd19ca3bdc7808efb0d361e3486486190ab2238c87f84430dbe1af421e46ed806e187476d8ed50d763b7c76c878d0cea432430c88f511c6212487f88d921661ac4375846f07d2140437686ef89962292376ccd70dbe1af639c86bc8dd7186c89386a70aa61eac3b346bd81f6187430d846f08ee0fa428084c9098a1cb42b784e323691aee3dc86468d43093434ed161065d1a5e34b86730f7219142ba868906520eec31a86870bda3b3c00d8ce507661d342e485010711191630e8645087d1a5e33986530d2d1a6e78086751df51a5e01b8edf0a1a1a5a34ccb9507951a5e48f86751db11a2630e8b9904991a1e13291e68cf711bc13586ae8ce7135477e466b88be185232fc591004d195e46983428ca7006c2e946478b0a459c322c45f182117d62a98443087d17c600d85ef89aa17222f6c25f04f2092a2f5c4d50ba714342e4c4b5119a232c85490b10b8f0f3489783e88b8716c452745a5a37e12da2d1c065122d167e3e58c208b3b00544b8459780ca26ba2cac677175d09b610e826c8ab3006c5bc4535876a28f2297c3b5122114a61da890e89bf070c5e0449780ca2df2246c1b711d1122e0088ad088cb09fc4d3444d9556469a20bc275131d04fe31c813e821718e408543e18b5627ca1e3c021151108fe31784fd230d08f611f83a704790ebe2018a2e851b270c14643938d9a44921c4c6cd23590e1e14191fe86df06fc472436786f2221a1b1c38314850d7e1c1897a86bb0c548b84341876a27ba19cc4ad23150cd61bb89ce85f716ec8c742e58c660f6214ac3f104e71c44328425989aa30f42858b58842f154c28084c883db0d5c2db87a683730fc486141b18b2e17e42ca41a78a2a0f9a0cdc61b08ae0f640ccc49d087905160198497028905de3e381758d8e44b20b9c8f111a21b920a7c40d00a905363208626828f18dc5cf41438902449a0a0c23303b904fe31487490cd1042e31487490cd504168fa843481b70ebc052c67513f5009e01381bb037a05ac68940278c1e0ea40e081bb036206f41d18609037e06e409f80a5029a051c54a8a5b01b62ba43e882a109320414013810b03da0d8c3d387b515da25644ae89550b3a) (q (ReplayFast.packedGroup 6 0x241487f81d303a20f9c1018205040e0fac1de83ed04a203ec30e84cb098e15c465083bb0c6a136426b824d0d0e1df489c82d1061e19c435886c108c6167c3398f148b3f095434786d718a22dec0d9859e842b006c26c84d7038a187426584c70aa6131428082b70df623c486487c90c32215c42487f121fe074c0e883e704a2081410383ed0429094e2538462842b0fa437d824d04960c64135909b04a6342c10a43698f1a1db217fc1c501f6187426584c70aa613142808ed305fe328475c80670fc23b6217fced319ae07142658edf0cf2186487f83e71db20ef410a825101490aee06d80fb09963b347728eeb0036070c66e861d098e154c15b8677088e23c4862885700ce074c75d8251052f328410ad1610bda09341a383b3061a04540c0832e8253074c34a88d910b5036e07d861d0996131428084c70aa6161406d801b038603ec30e84cb098e161426285d50a020adc1dd863502523bb46818f2b1e6619d447887c90c32215c3f890ff03a60fa4128846f087a092c335826b0a2e2efc79841298996135c26c81290c3a131c2c2869a82530adc30e84c5098e154c2ea85870b0a190c10a801b0386140447890c90f92186442b884d10921fc487f81d303a20fa41f38251052e081c1f6846f087a0934125831904d6426c09482538ede1db43c687cb0b9e0da43c88cfd10a904a62808d0b0cd6145c0948f34842b006c0e1850119b6337c7758ebb1de219d43c688f12192186442b88d1109243fc0e981d10dc21db41f3825504a60bfc18e83f30429036e7668edb1dbe3b640e286750f1a432430c884921fe1db41f38319077a036a0b9c3db064a05cc15d82b70f2e1af477d467383861f2400d80970d7e060476242bb9d9a3b4c1dd86351db21f5c3a18edc82e70f6c19282b702e6006c0e180fb0ce60aec6818f2b0fa23ccc33a855911e2432442b89051092074c345868d21650aee25782ba8d7b006c3ae467399ba3bb477587d1122e3bc20b9ced91d9a071466b8edb01f61f4476f86750f1a05ca1edc67307b5194e30683e48ba309e41d945c98c3a186c47043db864a194c1ed85c90f2e0adc39085d08ca73b3c3298ee71e420aee35e82ba8e43006c3c7875f0f25174678a87b10a1a17421edc7211da90e2e6a88d90864b0c941c583da9227063404b438b8716132c30e90a30ce603ec45284c7022e244c2a185d50c2a0eec31a892f0a45253e0c58265012124fe1f987dc92630b8449846738ce63bda49dc46322b524c613f8200911b025c25380908f2b002430d88e9050617b4100824f0e1f0dc41d9466b88b219aa1edc70f064a0f6c44680fb0c3e003c00f80370f2a3b647698df90cee0fcc5d3488d8c3a229427180fb0992244448985790dea18521edc0fb1222244c49884e3097624dc446818102da05a48c2837507b522361dd86350f2a00dc30d8ed91d723b4c033867702ca00544468df8926f449c52991ae92630eec31a80fb1222244c30e90a3022e131c2a185d50a461854497c61b0dea1b042c987b9213924a63dc8780923b186c0d7835f06fe1aba48dc5db0351245e33a878e922b0dfc0d7491381f613a40c68118922306fc0de8112921f0a9c07a4907840607ea475c5170c2923a6141872890cf0a0c30d824f049607f4100822713d22d1a387cef7064a1c3c32981c30a1a219c2e88ef491cf2a141e548e58bea12da470c7b90e5d236e2b284349163187430d87330e5e150c2ef851c8e1f22c47698ed50a1a12d446590b11db21c3c0018c12919308a402c48b19daa0eec30d85d3002a0a0c6fc92010c69227661c812e91231ee4322488d8506480243fc1c30f9221841048a8710ba1ba2436c50b123d219e286891e90a315d421f47b78b5a16d421f442f888e10ba377c20b0aa11b9635f88d511e51b6e09880588d7f019c003467b841631522e4cf110f323c7a2a8c2dd03d2219c44145058af2148a192c6ef064a141437286bf0aa21724428465d8cee3caa2e4c515099618742e48f110cf619dc78f45518d7e132c42885510a2a070c32e8f210c3a3cac33a8f330b0a2fc232ec61b219218643e4884d21fe1fc43db45518d7e214428a84cb0d7e214443f801b077618d42a8865d114622a44568857109a1fc436d46f588ee116421e46db85ba1c645df86db04d643d40e9465d8dea0fa41f3846f07e63184893843d0af2161422c86150cba19d44368e048cbb21b4703455190fe3c7c37886750dea148432e83e907ce11bc1f583f30aa2380232ec8a9115a21343f881288aa33184893843d0afe116430a8133022e046c2a880090116197402b487f8a2a19ea436c0fb0266045a428c4cb0c3a172479146bf89aa1334798850b0d7e3c5c79586f98036070c22386770df2186487f87ed08520fa235fc3bb0d7d211e2a98c5a8d7f18d4321850b0d7e1fbe87f88d30e7d1afe16e886912562efc0f487190e360814103874706da24bc35f82708eb7432430c90d721fe1cfe1f4873d88de356a372c4cb0c3a3bb426a8ee70b9303ec3f788a48b8f0f2c8f48c3c8b370e441e545059dfa172428287950577166c423873d1e3e145400d85c710d2248c49582ba8c8f47a41f342bb99fa340430e82dd177e1c6438d81e906da1cfc3d582050c8e3cbc3ad82710dca1afc15d88508e7b145433a801b0b8e21a449581298c360b745df87190e36) (ReplayFast.packedGroup 6 0x219c8c88fdd0416362c0f4826b05ba1aa43dc902691030e4c2e485410dc1219e321861b0bda4644004851f050611bc10082d3236d1e5630d80090f2a0a0c423c201060a07f23adc50d0fdd1916109875b13e6084c322875b8c5a18cc8104645908e22042868009006e0034560862b0daa026c10984af1ac6408c7ae806303261d6c33a902910ce3f7434490270a420ba416e8b5506be246c32246898f7222442a9857509721a24467831914b1219e00488669103211c36a895312aa17ca423c213108e2234812486f9052209c45488cd0e7d211e10986290c5e408241bc0e101210af611781ac8427143444083f10f1e22a486b8d5b11020fc43c788a921ae084c01b850d057a2bd452184b50aa613544d28a810ace18c4240897f1e6520d61f8878f1152435c45190b10a1a0f242218837087d084e4438015000200dc28682bd038e01a44238997074a20b430c888107e21e3c52188a90aa6435c89384b508de135426689a51502064c8db8125016e02cc17a8293025e27fc41a849910de470c0f282129503449c3188f8d0cea3e4c4bfc26316e21912440c2bd0c6218b4257897f110224bc22f845908de449c4d2862d14c617642c8877d0f5926960068009158125fe26a9042910f00dc15e86310c5a003400485d309aa2b04443846f224e154c52183f12085221e2e984d50a1a369440e806f1146018c2a990b11f0e10fc1f88d6c908f143445688d512fe2a02418c7b90d510af615e89a48be711bc423843e857b14344f985f3110e00dc2218069154a018c0c98faf09aa265c2e9892f096a2e74491801508de233446783ef224e209c41e8553024a04ac0ab815305ea0cdc0978beb106216ac8b682bd18a52a964f985f3110e2a7e006800915823ce2443c01b0886143444384d50a1a00dc5418a99801200345608f66950b35fc6c846b385be08022f9c5f30c5227cc54286b2952b049409582f5025d2a16286801b07e22a14544c0f91ec52a1601b8a8380c629e60038a5f915a235439f46b38c5217cc1f88faa8be718a452f8037088627cc034800d00123eac7d68ac11e72018c0c9850d0f1e1f7445188a7115200548589129107a20a41e281250256133426882f5025e20e4359815302ae0cdc2f946b38a1a064c0318d2b1a5e186c2a9855d224e17dc23786b314f202dc8e181e51f2d2a0639e83e294f300241f188a7115244a441480b7150204aa534c099065a2eda531c61b1305297e22187938f26430a521c50d17961e3a0b0c00901c2058251ec96f0c360a040be83c723be07d251ac319142128be1c889e2940712044ad49fb87e2388a0b0d0bb019e05841bf85db035527ce37889ef8902449c0048a11051246a406a49c3927a1bc24d7c1fd04020c1412148e789aa239a4c0c05512e3014c1f5820315991bc6004861f135e18a431780fb1582270c7828ed51e3a0fc44b8844308b21bc40dc8977113211bc85481a712d63c8a4b8c0fb138626bc3178f050c523c741f88f1f1daa10f44b8846f130238024e1c9af0c5e3bcc4d78ecf134a110c4e14981842226041f247f98aa6266a3afc88d1de51bc631780370de23c147848ebf1e1e143433a87f88de318a401b875f1daa3c7437889dfa39206e23afc629006e1d7c4e1c9c307e21e4c0dc49cfa1521e3a4e1c6291df11d7e76c8ed71dbe14343af497192e218bc31480090c3610f423780fb134a3b5478e8f1f1e0a0fc41f288a30f22080c10591f31dcd269621f8553087a266e237806e92e300244d780e113860384004861f158225544b8899b224e06fc09989a4938710fc21e809308f203fc8a3899b22d618d24d7c9af08ba036c77949af81f626bc77b49bd89e6269a4d7c43d087e03ec2a9846f111a01bc4d74161801210e40b080ce92e310e44b849b996b6135a4d7c0db1e09269e20283d6934b11fc335499b801236f2372c50d0dc91e5e1f984d50f2d263e1f983e493031e4445145a58aca019c2d2497b8a1a159462d4971801225c244dcdd9113525de1f88391037125ce43d878692e3038448b85db019d245e004891692d718a44afc61b0f722604015495b8c52186c14485ed12b34644355495588ba18d2423c50d108d254e6e1863492a30a24125492f8a1a357a48bc0e12176033c1bf81aa91c3449c21e855308862592446c50d1b8611742378847087d2206286888090b70a2485d47d78a1a24623d8c5650d7e2354259479787961e4e8f4878e8f230fc442b90b1118a33840dc868b0c9d1e3e28683e68ebf19d457a475d98b60fa42a988a3087e42c422181b88e873bac33a8ef08e4317e4301851c8dc314745a985dd224d1b5e1d991950c1e147235ec6c10ce11a360c081148ce719dc8e4465d8c0a16d48ad44d9a24e10f42ea85af0b210c960488b21012d036e19284d901b5173e16883510229167e187875688270c3420944d7837a0704048434f86a20d3c44684d689b30eec15d863489af0e841a8834f01ea02421edc8d105ff00dc47842bb8c3623a414182d1044e0c0c0fd4297844e07ea10ac34f068e09320b9c343002a0fcc4b940db864a0f6c0b980db01f6187426582b70576071410a8d031db63c5c00d865d11e218647958857216222ec64481d300ce094414b8ec6842b0aec06d82151df619dc77a4215899603ec17f82150036071430e84c50a020adc478861910ae))) (q (q (ReplayFast.packedGroup 6 0xfde48d913906be1e22109c79504250fd628687c92192441c48f882d21ae42a459c84b90f1e36942e2859907ee0fd48bc4a6388e229ea48bc0e1122e033c2fe85e714c52b0e07c8ac29603135448f41f181f207c257fc3f10f1d206e40d878e95fb14345d1490980ce15944848afb89aa43324efc46f13bd23c600d80191d091e4606b861911e234943c88f11041626947fb4ac381f63df255bd0ff0f1d277e3dc82890d5d1be628686f8929741a4314906c8be319dc22389de83e33de43148f76820f006c0f840d781f6035c2f8894b156d035e2f880d70c66407c2f881071586006474f4ac3806e035c31685f1158640da06bc0d70be23ea2558c19315612b0e00383f1115a22845614af9978e021a57bd03b0c5240da573d0410c52412206bc0fb03862b9c00b81070be2035c57b80f91ec2017c3f681c70d12084c7f04af781f6270c315903695db17940d5479f88de1e7a06bcae701f617c4576885f01ad2bb600d81c30fda252e02f8ad281af03e47b0805f0036070c3ed90b10fc6202c004903908a2095c3ee89e3010a252c1f580d71c792b9e07d8ab7820e17c474f4a8388a2095c0434a6981f640ea4ddc0fb206d25fe3dc878892a73a6c3178ea490df3bcc4d28fdc8be317c4437862d0c563e940e1886f0c5617c40838e9b002e2b9c57948819f5a18cc81146e18a7a1b82437cab715da00dc3ad86190a1a17c42578107110218cc81186752052254c4b9897f1fba3d74779886f1506064c0088bc91c7226ec8134881806e1d6c30c850d095e041c7d686751f66084c4bf8a691f2e3b3c79c819310de04ac5e482d311023ec2578d0210c663eaa576c0370eb6186455b850d002e2bc45764af381f23d72578c037002e2b9c0e3875b020e03e43448af095cf14345734af184263d2a576c037208219d4823897f14d23be45418f62956f00dc55b850d0be212bc0838e9b1d423a943198e811d461d6c43486190cea3aa41098e89041607a42a882d311023a9a573c05f14f128661058a191b152ade31785f12042041c31785f11d3618c47d280170eb61a241098fdc8be303e401b80090be2006455b862d0c5217ac8248faf1ece114412b805f0f261f8c3f683eb07e6202c42f8ae71c852ade00c8ab7106a17ac8214ab7803200dc3188ab707e21e3c45188ad2162001c502805f08a23d9255bc019006e00247d58f632082095c02f84510fc61fb43c9880b10be0fac1f98085039e035c71f45f18a1a041c73b8ab71d4218b43148e810be23a9255bc10707e21e3c45490ff21ae2adc74086311d4a2b8e26a8342956f041c01b801b0d122adc5714aeb88a243c2574c05f000d2b9e04280d7039d2b8e74489a51cd12b863c78af706852b761f88adb8a1a2b5e26a8b6e937700244bf888113d20b8c18282bd026226ea4a9c61b0012254a4b9c6310c3a162c86e832d087e09844b942138c36002410949b9855e46424aac28319a1254e141824b03ae07f23f5c45114091d7602f87ec857714341f8875d0fd6290a109c28311d2092c0fe82ab04d1041e07d82bb0c66084c7d48213057618cc56b8ad3027618ac6e1845d087e175c3178955020e000423789b9002638f42f689bd0326464430a87b70aea0f5c4a983eb04d62b4256bc213057618cc56b8fa895b343cc0594ad7857618cc22e89b90c5e18ac4aa879504262b5c81b81c314063f8256bc21315a703e47b049c381f6407a4aac95513852b4689883e4959b16148934ac387ca44bc50242bb81f60aea558c5150255265e434909a85770aec109901e8de3253c51b4561918a194215dc0f90576098c125828904d6135c3ca9161042618b43d685ed006e3d8481c8fe11dee158400a8e3d057a0ecc191832f207e0b2c33a8c0503b515860318ab11a4a1f7c1f583f307e221a48798e572006064c56142bb8576084c7d442bb81f2071c37882130c6a0aec81c82130036071c4cb85ed0386002456686871ec2018c6928ab10fbe217c43483eb07e643cc2b08fe11c7a064c561826b0496093c128832919c20ecc10186da959b070c7b0806302ca19d481f42bb8f2a0aec0df8609037a183c68e45618012158464e4ac98b16449a517c3f3145d2af6031816482531e2c094485d81f63f12378c631157a21743784ac38012079c05880d78406035c02b49538c36254a55ec631042603ec7d482130c5203ec004800d15822af480f80370426006c1f88ab11ec12af61099036956f0fc4558c06315421f744568aaf888644841f24aa587e222b44508a8187ca44bc0dc4a698b16449c30e8a598b1629a2083c45d020d280e692868893e71ce432849a5801228f24cbc6f112fe002437889c309020a2422f912701aa176c2c8497f8c36256e2408a110512449c3be86ae90cf1fb4344485d8dea280a3afd1910c36257c3dc846f0d5209ac1438d8b04de372c43446898416217c4348645839e21746c542138c8a1a24109826304960a243af46898426191431980370eb61864811875b10d214343228213001a002433a8ac10c6618c4131824b04d60a0c7ae90291fba018c0c98bbf0d12409a083c49d09420f5c08384868c8b191432186f510ce1bc44e1848112b62552433c88d10cd254e354824f0e52221e4f8832e90cf002401b800d15821bd432286430426186c286875b10d218647d290231eba19d40c990290bda) (ReplayFast.packedGroup 6 0x84e07086f1042520562868814816b18ec05a4b818d8e1d2437f43698cea0da25bec00911d20a0c31f824f16f208025abc63b16ad0536363814c96f705f41e389e916652de61b8832e96eb0f043c74b598aca019c86d8b59216d19163f8864496e3164421f4b6d8c8a41125b5d0a110ae19122a8c50f0aa117c62f887ec96d3019402e8e9c96cf0c841264b658aca432a5b1c2b101e919fe33f84b496c302cc004801b002a2a7c0ff80f91c192d7e07c8f64905700246be8fe51f5a02d482045f18a1e20ac46985f096bb005471243ab93820eaa180c30116492d6e2248e9296b30f0c0b24b57801232525a7cfbb0cf23f325a6c06700c63c425a5c05f00c639ba0abc19302ad123629d848c968b048401e4b3d9ef2019476349f3856e27cc3824b3b89aa436a473c56711cd197e1cd860907460cbc32f4b358aca400250cc25104d62862322c20b0c892cb607d80f91f0117c62f88bc89637018c0c98b1b0fcd1d7e03181930ebe1f9a094c2b702511e765df850f0f392cae6ae846b1d2d2ca674e8d6908d50a462878bc9177e0b744df871b032a064c0cb81e90f6a0a444ae887d04e12c960978961907225823aec0190eb92c8e31082cf1889280e6c48a0296432f245df80a9000d2c7e07c8f68963720a40954b17991e11ac6f14b1581f23d2a581c0611ce907fe4b181fe95ef1b1c3a4870495e7017c7344aeb84c623da569c0f91ed52af600c8aea950b1d2439649c78ad210d2380c74903c21c140f6c1ed0e010a8e1d98a37064e091a0ffc9db19a208746c381ff03be0a8c1bc89c7076502d661a821f03be02d40ee49df93be3a7a53dc5bb08d9292e235826309ad281e0e28abc940711ac75349df9ae211aa4d2c26123cd254e0e290ee9297006474349199dee03f475e429380360a4a058c25100f2092c13580b0922f0b3422a44238002227c4698423079923fe2c5843e91cb03e475e48db80be39b2453c86903d121be5038cba90b7114402e90ee904b0d5c3c1482181c2024a3f4c0630fb91f5e2b287e88ebf20fc0ab45f791ca0f322f8c14b0971157e39c87ab0e59035e12b8a24816702cc31980d71386035c269855f088e19dc06b80b30c5a002401b89bb0d0a0fc409d8067033e33643ee846f0032005407d8ef71d3e245c71e455f81ae252a2abc5d50b1d111603385650cee42e206bc50d016618cc318862d038e035c01b84451102407433b90c921ae23cc5794445888a410456e9048888b11141f8878f114e1f9456d903101f219dc2238f670a0f019c46d4445a08640b407c8677088e24247b140b3888a02cc269c0fb2071111622280b30a1a03e47b280670aca12e403788cf08de11c441e8b031df5111605980d7205d02ce059844501f63ea2222c0d701663e9c54f850d03e319dc01b8918820f019c2388aa1149502ce07d80b3020e134c009801703e204ec77b8e9f057e38f21fac3090ead0afe144821381c2002485d80cd049e179406fc375035502ce07d81f10426041c26983f50026005c0e18d6f016502de30e83f68167064c23880670cee18643ec8b0921fe0afc2ab855f088a23bc05980b70a0e037a269c1f10426019c33b82938386059206fc29301be20942fb43f581f635ca109c94b020f07c40e187d70386041c1dd862f0c5607c41fa850d095e04ec06b902d1ad217c400b80131d3a134c33a9035042617b47ef820b0aa240cc3dc875f0c0a17f42c78b0689a738ec6b38d6b0a1a002430c891f21fe20ac46984d3099e36943c784b908de171424488af1aca2a540c8819310423bd22f8c0d7020e18ac8168d6903860eec31781f107ea143430d85f10cea40d41098fdf04161a24501855121fe3bd481989df1b4917c628680090c32059487f882b11a6349402f878f09723bd474e83eb07f2052c71d812501c204b402a43f581ae410c8188d850cee0fd20f8c68501ae1e4433b81c303e2005c009850d01f239dc706861921fe3694477846f10b63af20f8c0d70f2219dc0e18428820f07c433b81071386143407c8f5d00ce15944798a7b119e11bc238883d16063bca083c1f10be2070c03381068be317c400d81f1088e1a1437cc50d11fd17c62f881f11386409431490210cee143407c8f5d00ce159437c80170026254c71c88671de621bc237885a90df2ef46d2486788e22ef447746f98386165c433886e885314340b2861921fe234c6d28429097117c62f881f08d0b03ec56945f18386041c03385f10df22bdc07e8f670c523d8a0f8c0d7203a26940f8894b0036070c06b8adb0a1a13543cb8ae307d62a1446588d508a21a1442b8ce104061e445508b1180123a7471d8b911de9269606b901d129626945884b1381f640aa4d2c01b0386035c8188629205a0fc43c7881b21fe018c3448ef5134a3f7a588c0d70f2303e47af41f183861864469879103e22b8c4a5c0fb01ae40aa3c8c0d7203907c60e1861911a607c400d8b1101f6006c0e180d70f22252a588c16500be186469288d3105643fc06b80090a1a1e3c25c83eb07e6052c092812d1c763a748738ef483e3035c588902b0686407426a81f0962303f47af41f181ae143457a81f0961f1abc586c2af18d92c2e194824e960f187460847d78cee1f5a3f9c7f3111d2c0e1448009049e035418c90f8951717ec0d7491b8a1a23ca3cac0fb01f23d42114c2291515)) (q (ReplayFast.packedGroup 6 0x71616e8bbf03d209ac101809918ba39da0d0c9db12c608746c3825d08c904460a581490222185c0d08791038a083454483f1103610b4521420d801a467c54c41c58c2e135421086f88343052c0a480b3001a1d6c2e9883510d21354544864b163e068458a863b179e2a620d0c00d177e09ac04c919f1ecd04460a581110f22065601b84288223052c0888835151104460a4814b0a1a00340888b150c762f3c01b8b0082230714286814b02921d64214891f219218640b284d1099a20a486b90ff167212e46d2878f0b8a12241f9856d11be237441c8111111e2a541c680ab0341058630c842302c9000e001800121b60f0c85b414b8426133426a81490eb2052c472816105220aec00a83c116ea290c49585651f4e40cc81681951fbe40c45678e3a832b1e3c45488291486157428682dd03ee2f2438d8127041a065459287b48577084c26a829102c2052c2658149016600dc3728fa7205a40c416783f115fe1b240ef87051146080c39c856085230584472814b0426133426a84cb0a1a0524059864305760a445ba8015078224ac521878f0aca22a48198fdf10520b740fb8719024e0bf444e87468577003431d8bcf16ae3eba148c50d001a00dc3728fa720663f7c8188ad311f90586472814b042613540a480b302c200641e08b750f1e21a449588a91052435c148800d16462e0a148c86f052214ca0b0c14b0426135428680b302c220d415d82d7806e29e215dc05f0f61058601b814b042614340a48a7900be05840fcc00d233d058626a80b31705052e10984d50a1a052405980090386006c37282bb0602058481683f115fe206c52188a31152018c0a5885710523bd4095828105a607e412582031ae90586059814909aa14340e1801b0dca0c0422c83ef0a1a070c00d8a7900be018c26684d109aa05842a9855d029610fc893844308de1e4c6d2897705ad116628681c300360034059814909aa25b4372830116461162180c00d12da18ec5e7903114f2018c5bd8efc8577070c00d86e50a1a0aec18087151fbe40b481982dd16bd1c5600d81c30a1a29e4031805f0e2a290c1f981608e2b14340e1801b14f2018c2a9814b087e449c221846f12ee46dc38a82dd1fc51c562408f2882c3290c1f881608603084c0e1801b0dca13540a4800d0602467c818430187de14340e1801b04260aec53c8643099a134426a882b0602154c2ae814b087e449c221846f0f26369416bd1b707da22a416b8829109a2ce454a8c191aca24e445787470f961c52180c213057620ac26684d50a1a05243ac800d097223344138925060218dc5e78fe6905713540a4800d08d718dc5e7904e8577070c00d86e504260524059800d0c960aec7ef8b9520590aee1f782bb0a1a070c00d80b3001a052453c805f00c6192c26684d102c2154c2ae814b087e449c221846f0f2636941f688a910522ce454a8d651af222ba0b0c06f08de10f48938e3f1df205847504459a1220aec83c43ef87e61e4c2fa8a4284272ca400a800301660fbc0f1821300120d0c46690a915fe11643eb846b0c7e2c82235c1e30c7620aa22cc343119a42a457f8b29002a006400680b302920fbc4b68213095e0eec43790e5034e11bc1f584591d423eac6bb846a88b300344b680090c762f3c5888b57148210f48938e1b1d0216bc22c857f119204cc30a4b29868623542e98b290b4b00dc2d24b29842602cc5888ae9806e2ba2588cb291f4d1ec63d88b8294070fc48f58afe8f633a845758faa87df084c3d888e5002a00641a188cd124a209c0a480b315c20fbc3ac886f060214ce7cb8d470a650c0628682dd17921c6c38c8127032e0654180486f94063ec23d8c0370ba60d0c46590b107960fcc1f588cd214223542868ae90f622a845c58b8886030c043da4213971a070c286801b0f6204ec1a188cd1196235485490b115422ba40038aff07960fac1f985d3205a18ec4378ef5162238ec74e817d060a084a5cac01b17232bfc87f8688971b070c286801b0f620d0c46688cb11aa42848588aa115d20f2c1f583f31712174c5c5cfdf05ba07a41018b1097132e242e9903297130d0c46690a915fe0524059800d0c96174c8164b238c7e454a569c2dd164523960a480b3001a458a0a4c14911ca2b4a5afc3f1041617fa476c7390cdd23960a4803711ca23b433a8b5e970b00dc4764b7d8a7a1cca145c2e105160802590cfe31c7e07fc7d5446588ca0eca472c149006e2d7c33a8b7d163e1f242148791164227bc58a88c711c92df60a480370a1a19d457a8a89001a1bf4580cb0115312c8631f800916fa4714141824f03fa0c9c59948c7905a1fc459047cd87d61e3a2e0c3f121aa1a220a4c14901661f342e080191b1e231c7d94b75a1fe234c3c783c1068523b62868619123e43fc5ba48c788d63aa23e6c01b0b811dae1de83df086117060a480370b821b9481a45c18a1a052452f8037154227bc7804475a0a61bf482841498292205433a8037016614344df88d515d23eb45258ea28293205428689bf119a209c59c8037003623540038aa1119642c44678943095e159c52183f307de01bc244846f0cf200340048b85087a449c22188ed1b2217042688475118e44346b2888f152a1f2c3e681490ed52e1633a8679205d2e0e7528faf1b0611aa595cb2b1f452ba600c8ae8902b159c378c0371029) (ReplayFast.packedGroup 6 0x3702604c7e50fc5087e10f863b03f5301616e8d8897e711c466e4bed91062ede4268bc0974f06ec0de8ba181f205a250fc3e5000e22b250bc47107c9285630081bb037a18240b48167065a16324c0c3a907460eb41cd8c59144a33da49fc7ed10bd21d622186130c120eec43a893f04a2260450a8a1f01f6044464e8111142e354a50aca1f038206ec4be8111142a03ec67b4a158036044407d8a15193a0fcc3f44a1f8222287a4c0c1110012260450fc0fb1a6924fe5db83b70776184c3048875037606f449f8ba7004e05a41dd83a90746003c50f8ba117d30b444884ba7927e09442218005174e2f6e00d81c1037e1f743ed83eb10ae352c02d4037806e2f6a53cc03714f11f8601b87e08ce700dc339486d806e21b20b0c03702c1231e01b88c68be300dc2f8475d806e1d72375c0370dd51aee01b86ba96b300dc5ac47d7806e1f5a55ec03715792cee01b8b3a963700dc58d485b806e216a3f4c0370fd1041e01b8106945300dc5144bdd806e42ba5ecc0371a492a8601b8aa0903700dc40d4761806e1d8235fc0370d7d1b9601b86e48d2f00dc34b4af5806e2bd2052c0370149108601b842097af00dc5f64165806e05922cbc0370b2d2f5601b90da978f00dc8534bc5806e36ea48fc037123d2f0e01b90b6961300dc5844595806e16523efc0370fbd1f6e01b87da8fc700dc3f147e7806e1f9a3e4c0370f912f0601b90c891eb00dc47a4619806e18625dec037220d1fb601b87ec800f00dc00346b9806e1ae240ec03710391f6601b87d8975300dc8624ba78776184c30488751a5924fe5db8ba90776184c3048875088600dc0028ba7002a24fa5d3c00504a2323400d8037174d1d7e01b875e977300541f987dc976f0eec5d7c6130c12118a5d4c037037606f40b483bb0c26182443a825102862e8c6468c871916006c0318ba7a15e0adc4884ba38886449c2378a2e92531b344944ba187460e6c8cf832e973b0e8c1d68268973308441078d28944b00dc5124865859e24423eec0370fb9108e1db90ac829f0eec30781c1037a184c0df82cf10ca108c0a74b95806e43ba5c6c5530632009a4c0c1c1037e26025c5c4f309f218525c4c135022d2e0e1898b818556090258cc54716312d863168b6096f70fe432891bb07cd2d868cd8b4703c1090e2a981008403080400f824283871e8c07781c30f4d2b3e2a185490989167e2a0859e9187087c8cd40f7856203da383c1d503ae1c1a362c3990cc3198436241418c5a0502178d1050f8d0b0617882c090f3007c171415b82b6003a345c355011216fc302818e8b7f02242d444e78b7e1ea20a9c56502a512462568ace88a7098c123442584ba08ac0ee429b864e093a0e1c4e7153101c610581c300360fc44bb91c30d160f942cd88a32152168442b81d106762ecc038829b084a441a14dc4910536114c461887904b5244e26b86150cd6244a345c9770d16470a5afc20f07f207da387c3030e1d07ce401889f007a07cc1e54b578226045c2dc818e84f716b42ec8614844709ec11181fa82af018c0ab45d1850e174259ccb390aca159c82c4b39a0be15a482a4b338c7e2cca59acb351e923cfc2b18f3c966b45bc2b485671f752cce4cc86a896533fec7f684511d192c9659290091ea215a47fb4b25964a159c2b18f4e964b2cd47ad4a818f6e2a02591c63d0d552c5e58b81b0964309145884b1f8bae17641c34a6d832614345364b178b2216bc21e4b15855a02241344b118d5e1ab4580c63723212bb6301852295a7033457680d0959f0ad40794a9f8d960024262862f14712a6636584c689431b2438386ff0a960c3c3aa40bd8126128405e915a86130e248b18393061218ac3ab4a898d9613ac2624a818a7a24da53cc3f9193d28e651c918694ef2c643824a5980c2112421a4a4194a646d4893450791e644cc2834a3d8e26116c09c912694730f7438984c693fb461c1ec853d13f928361f88a308ce719cc57749db88ba0f621c6c4d5071925ee52c8ac88e830b3c3a049758b7a11b2470c48111c1035e0e180d68343007c0d0486780ca219a3f5c0190fd525be3688a3892d30edc8ab41ff803e07fa464c01f119109b61d3826c8a6b14d4490496781f6455205ac62d01690aee31482ba8517190414549398c522e0247ec3b91b5d239631f91c491bf0074873428d8a360a3246ec0e1003a015a457c6771911227618682d0911f2b243648a5890df154c0b741f3825a07ca41cc3b7001d20ae238897a8f63008400786230e8d1e4e58b86311c651d6e1418a768e8f05f41e381f507de0dc4599471988fa449a38ac0c30d51158632082830ac21ee4354849f13324642359c263136d0fbe3208021050225bc35983ee8c2f00ac35784a512d117de30d82890902092c355843d055e31322e9c3b702e915b62a981528ac31ee41c34533804228f2266c2b7025a045a232d12f079111661db89668427008431d8212885344ec301818e8007159433c8002884708cc0ef40b5801602d21f7c3c705020a2c8e5438d91aa22842fb43018466466a17ec19313910aee3638a0c852343fc55741c58a160712113c46f1abd084e4b7828103ea0f1c1258329044e2d1a106c3f10d1243fc44f8a80838b006c4ba414b90e610fa0a4c2cf0e0d0446088814b11ca2c7c5ba88690292006c54f80190166071458a863f16c1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x320c52e811f18b214741f5850d0f1e228c45488c510520124537812b155a0bd403f82030416014c00f8cb680ff193c3288499054214ec4ff4049806a070403b80170026320c1cd83a907460eb452e8c591992047c1f5878f115a1fc428681bb0c1e180428e8049145a08ec4be8035076a32b40c98ac1196101260e08049003e007465b8cad0416362c0518a7280ef00d43078601075206f41d183ad073606fc65a8011191a297469a851d0a1a047c1f5878f1152435c0ce807700fe002408a844589960d0a03fc11f07520eb451684450a3608ea03bc1c1037a01fc03b8a60888b00d452e8d350a1a183c30081bf0a3a06f43098cd70326343407c8839022a34cc24183cf08e231220cec1c1037606f4537807315c9047e0e081bf00b627dc02a4035823e00d46b188750c1e18043098609122611b20a8c2dd114d053e1f887dc827b154c5d0406b8a1a07040de8439184e2c9c0358a8c823f2ebc01a409f8cea186201ac0351ac501f63f3883f02a100d601a8019154d00d655a803511fe10fc21e80290aa600142c2846f19ca0ea41d183ad073601e46108c5680f7143440e40798ebe027c35c4035827a00d403c8911196101e601a8ab5075206ec0de83a3075a0e6c03c8b43239a2e6203cc1bb037a01e201acab5037606f401a80f900f32d0c50a4035827a2ad40148cd51a32112403e806900f2094401a8a25033a322c0a78bdb1a1901e655a802919aa112403d8079023e165a03ec00500c2307468c407b80fa01ea03cc1bd037e2a6c0e081bf157201e452b4151832605445c68b36827b30e402f813d089206f40df8445022a132c5ca444581f62a8a01ac7db100e06f40df8251010a2e54265811b056e1f745ee83eb088a2894019803519ae07545594445947606fc0de811b0382075408a805b01f6044464e413d956a30e4222802900d233c40c9807d00f62dc467881c1037e303c3f483eb027a02063e9805a80fb07040dd81bd00fa2b7c03c8a6a80fb07040dd81bd010201f452d444580521114678819310ca23dc03d8dad04ae34ca432c02900d209440ce8b9d16e2053a222c02900d20e8c1d68449088a09440ce8269029f21940a780fb0222260464e444588921b243ae885f15d2228445e805f037a06fc47b8b950fba132c08d82b7155234ec2228d3501f622ba554c3eb00be07040dd81bf17ba074412b820319fe016c0c98ca3155200cc5354c39922232ea5b8c4511b592a5e2b18a96967f00645ca4ad58c0218245b84a658a1e309a03dc1c1037606f459f8ad500f6299259bc193166e1f8a55fc46f10392ad655a8abf187223ec6b44c39956a358c55f8c1d000a154c6b891cd19760064610c50d184d30760dd81bd087e05a407e81111b512afe6b18ab5075206ec0de83a3075a0e6c55f800500c205a48e680fd1733044462c4abf954e2ad46b1801908921f8c3f28d8f0cf210d40dd81bd0aa6158c0b480fd1ae1289e33c8a26956b358c1cd83a3065e180430480270b26093c135843d08de00140e081bb037e344c55380190d7233944be8d47176631141f583f30406016c6494aa7a39a32ea0cec3a3075a0672551cc391ac52a5e604843494cf09444db4911838206f4488429584160a5252ec0fb1839275e8b1865e9397005c5ee413d8c1e06f430481bf027a046a488c09310ea135a47dc0fd0b0e308232cc5010b2d0bae1f58a2a827b13fc07d8910806307040df840700a900a6014801d142500b6030867711f500a60148c9300621b3401640cf89da2292018c0290d9a00c464981c1037625f41d4839b019e04f41718aa6827b1b34018860f0c020ea40dd81bd0736140428e8b4305c60ea41d68241038206f44e589d71732444409e820f1aed04f66878cb70022017c56240cf80521b34018860f0c0218e40678aa70a3a23f414487b90b92196435440cf838206ec4be83a907360b8a018c60f0c261054036840e805b0fe41f98d7700da358a014cc93038206ec4be860f0c02148c0148869005a30146a3402d838206ec4be83a907360bac6c481c1037e145453e8abf1a8e00c40f44029838206ec4be8c9321fe00b452e83e907ce11bc0678009075207040dd81bd075a06fc4d98a9d005200cc01a8aad156a08e43f69111000a01ac09e8c211961297628a8d88805b43fc0e081bb12fa0ea41cd82eb005a07040df8a7d157e00cc1f3402da1fe07040dd897d07520e6c1758601037a30345a18a55005a0f9423780cf12de00143f6851518a1295628a8d26805b07040dd81bd037e00b452a8a97154600a409e87ec805b07040dd81bd005a00cc3f68a5d027a299a4cbc7ed132d284e0e081bb142531562868a5e98a70a2404c41cd84160732628c1c1037a00440098cd3222234fa627c46f1b6521ae435909a988b30cc0f34c39822235c2619d0a10fbd2e666198b991aa930d6454884d110530ce104820f1a6d30b686b8bc0985742a45de4c2980360742613cb510971309648891650229308e22187dc9397183c1d48613075a105412089ca97e72fcc6a74c21837606f40b44c1d837a06fc2768114973f18ec5cf4c19a2ae197a161c2c30cbd2dce00887ec96a3001c46a465f8c02197a562c007238d2aee2258ba8954f06ec0df8b5115762a9c0918ac496a32dcc5fa811f16a12dce090811d16e5303e6788c99144a330a606c50d0a2a) (q (ReplayFast.packedGroup 6 0x1d4a24cc71d1749037624c80dc8eaf1b3c28c84c8847b1d5c11e8241055623da489c34706e604f2488c5631785170600d85c091f713840ce4655959202642c5865491f3105c09e832709b923ae21e81bd087d238e22e82da919330ac61e48b3801213842a68acf0c3a461a093c2dd0a2a049a2afc4eb0abd229e00a80191bc1225669c8bc0910b0fc471c433393f63872160c333058121d61f88e3e90cb0fe44ee482f98560f92407cbbd21521bac20f83e48fd3110c58447d18c1e461a3d7c01b03a6473c1e547978036304a3b3c34902d90a868118449205d037615080dc800b03ec27680048e2702cc3134227a136440c0954225a1c2370c265822684430884112813c8e1f1b344bf46d7873e0c2c5ab46b98ac62f1a34bc3f1078919ae0328471144d001600284c48cbf00240684615a1ee079a254c49d095200aa2bac6f50aea06722cec20f0b3900160028a388ba300142e84613800a27f2307c005171518260028a808c0f00145204601800a24da2afc005153d09ee002827a8a7700143874535800a28f2297c00516c102d600280b4875700141d542a3800a0a8a294c0050fa1146e002866a84df001413744f7800a13da26ec0051165135e00289ac892f001451b4493800a1c4a242c0050a690ece0028484875b00148e543a9800a2d1a1d1c0050a5d0e6e002880e866f0014294431f800a262a16dc00511f10136002804c858700145fb41c1800a2c720dfc005092504e60028138837b00148a541bb800a22520cec0050c2904f600283b281e7186c33a878d1782238c42486df0abe1d9a053c0050d9e449c52984c908fa23aa04ec0150f2d01fe5e4909f177d01f608188c880ef023455540738a16125a035c3cd009342c417f402781e616a48d14005804e001403f40358f7218f43574005804e23ec0dd81bd027a0012019c3b50c5e0532014c471238100160028d710a1a00a2018c007115a0f8a014c031184e35c2002c027000a2e9a013c6010c1200a4019859307360e8c0134033806a29740248035037a0704243803319a6349c0148ddb0c1e180429180310c1216446e08ad5224e159c035403380621454019881d08de00d40148601224e297458b403380520e8c1cd8005004f0cbc0134029809200c401a81c1037a01cc24380a7005229540198abf159900ce03980490052295401a81bd0382121c053803105ae346a014c029006a06f40e08073090e029c024860f0c02148c03b809d03261d64018851500fa1f7c40e8ac51636209c23782db224e154c3af83370376070453781bf155a00cc29c8a95105e221418f409d8092362203bc035037a07040398487014e01240188d070a2a001c40e846f159a297c67b4073806201cc8e68443005201dc04e8cf119fe019c08fc67702c9027603b804900622a8445e809d1b6a374c238867723810276018807700c61f7c4138aa1115a180430984830092183c2918031038206ec0df8ab10a2a069c87282dd1366165c56583eb17e600cc64c801f00a901de0248d271a32348c66a85150cee125a039c03514ba029c03984cb0092303401887df0fce42a486b8077096a23bc0148cf680ef12d46d4407380921804018861300ee009c03986210ef600a4241809d0fda21a4357828304d6351c602909a80e7012430786010a4601dc091803100e6349c6da86e51b8101ce024860f0c02148c03b8123033a303430d811f0f021eac3048613006a11a4315862f058636ac6d880a700e624ac6ab42c38092303401882c31a36348c17ac67703290b0e01880350d2e0fac1eb419d8092183c300852300ee048c0188035076a0ea40e081bb073600a431382e7013a303440e87df19ca181c85488ef180a18fc6a741238da2130208fc035074618244a487a880ef01dc01a40a780520272051cc2b1b4901ce01887ec809300d452e8035009218bc1da860f0c02197c28e8308809300d41da89d714ba00d2018c03107360ea405382e70c8201cc0248035239a0ed452e80a301f2306416183d31475029e01880a300122392051c073006a0ea40de83a3037e309203bc6010c1229742c740318092135c03b8073006a06f40e084870c020ea41d18609037e297403f858f004e091405180a70062002461240a3804a028a053c6010c1200d40de81c10092121c2c78027063206ec6518c99193a322c33b81930aca2d2453880a72229028e0398d2d0026324a018c073006a0ea40e083ad037e014c018823a80ef01dc01a8a5d19ee070428681bd0092121c67891cd19fe19dc221807f0a0e335203fc03514ba03e450a4077809200d40de81c1090e284c004807714ba285203bca1100520e8c1cd832e80e706f40e091110093012401a83a9074601cc03b8017002232340188bcd001213f45f4407780e600d43078601075207040dd83a3075a0e6c0df8cb30026320c52e8031179a007c2038c590a3a00742658cb700b614346568203125e0d0c26e87ae80e732ec0398011192501ce01a81c1037e101c119805a8093012403b8cbb002201cc1d4839b05c6258c6494073806a297430786010a3a028c03f81c1037a2c140398a7c814707040dd81bd037e048c54e8073136501de03b803514ba01fe2868d7080ef32ec0ce803507520e8c1d6839b14ba1b5a024c0350c1e18041d481c103760e8c1d6839b037e01dc00b80131992) (ReplayFast.packedGroup 6 0x17b4137417b868a05ea0a9c06702a5271e03389c6885f19dc21745758afe15d25c4c2c517112e2e07c8b8a932326445554a958b0e2a52549c66315252a163638a8493bb13ac4ee49798da225e2453c01b114d1c4e00687129667006c1e5427584ea2cca111c63b04452bde3148af683fb18fc0fe498b860a262a555c5af155527ee07e89fa908b15144224c51851a47521c5c01b071502c602e80b08757105c1d54c498e921b1c31486ff06a62bda2efc7330bbe1cba255c4ab009e2d8a622c50d15e9211e39b872f0e422ebc2f08541033907f600488e5050626dc0fe88471316093a543c257150d2a5e33a844b00c22a5a61fc5dd0bbe1aba616cc2d097130e62ee85df0d4d27de24f86ae8a7b14f44fb43e1947245020bdc3e10b5605ea612c5150a1a401a60ec545022d306616e904e981f1e1c2ec8782981b15fc8934c0586e60132522c15d10e5262652280dd131124d62d785d5033904fe49c8935027d2f465e8861897b715f40ce414f8032053a1d1c407179a0c041198bda866f0b6c22b845b07460cdc8934bf78baa148c301859285c3174412742df85c20b7c09e4413882613125f9c5b3194d2fa636784c897b7043c02d429187e228a41488618845708ac0ed4b01859e0462417c3f9105d184e2fe86128f4300740708ad28ecb01842248b0881ef01dc07b84ab07b1042e157810a89b7060404844a18f4211a216ad19f09410a66009820f07f214343c785ff11460b6416a87ff10ae231401d8a9103a2193c14c84db06761d92523c24d0f0a16ec5274a09877228221bfc3b9065a0264007816f018a0dfa043c8072162021c1e68171148d0dfe1bf91dc932317ec3018ce88403080411d49318016188c49847cb8b061e22309c47d13050aa615491908b9730ac0d342a9855226421b6c7cb06da172c42a42b5895a0ad45804493892617542308612975f17f4305851c974f01845e14b7796ee10c25d2c45703392e8602e881c952b03f454a4b9d89d62a625ccc12d13f92e0e16788f70e822e0c3824b8d8c5600125c5c18102252df62288257129a0f325bcc6cb16e10526365814896e318bc0024b618c361884382485b8032216a5a8c0b30c3a28ee1f88a3b17252d2623c843c968f1b440024b278c5e13ac8c343e387e6005451883e3086e14042a983cb0996130a58ec5e123a506d633b88668367461c30e88a482a706d40d98152960b115c3074ae593da10f235cc6790d7119fe287867f17912b7e2da819c95b319e423886b8959b16e427f493389aa1aea496c0fb022238ba441c883025620b4496434f869e0b423a8c01b0ea103c600d80f10ea3005470d428b80420a2a29dc35d116112fe2ea8592843f0dc41bd816683df0fc4417417d859604f2078c9b701e218b41d9914509b903c600c81ef002a05f44db821f04c2105c1dd8ded08220fc44998df11be637b439d82830c7e0a348ea824f03f607f46ee80f10a76002425f8b190ea124ce1f8801903de00540be89b7043e37cc13084170406086c09e863f1265087e00a8019050609846f8841715aa04f4170821f1bda0fc456d8acd0d9e37aa56ac64104360b7c0fd4acd8c8204f417089f10c2105f600a801903de18c447b82cf0e822cc453e89c11186080c6f78ded07e218fc4998df30d8e0b84086817d1bd237740cfc677033d24ce13f81a71146231432786b1075a1aa20f7c93304c607ba565c447142907be20b827f05020eac192861f0166062c007813d03de06b255fc3f118792ae636883b918e51fa623880650fd20f7255ac60b22e9168e87f88bb0b452ace02e80d915b21f7a556c3470a752aae2eb849b03390eb612e89f102790a9615283a707320eb205ac62d016a45321d4c37103c2077c18283a89553151c5be4a858c722a12553cb51096901f61da8407179a01f439548318c7a20c2551c675178221241b442eb89960baa54fc6cf098e13142b7851703392a760048a9589da445c30e843f152a461a536c06314d92a6e2f28440952b0f3c29a84c2951b11444f14a818cf215a45e14a7d9382077c0f082ab027929ce8ce8059021e28aa30bc7b90c2d29c62e8809894df0c441204a6ba28a23e64e088f8901b2034530c5d10495194e1fc86531521286686e8a19013129760c1914094b70fcc70a4a5787e230fa52acac723d2278a520c05900a612ac20645cf8b9e045a51ec16923a605b251dc50118ea0f2a509c24d04960c9c1908a1294730e841d382d0946f19dc2238a28833f111c0cf4a2d841630a2232d0ff113e11941f248b58b1622d24fdc61d0b0e27ec2644a2781ca024a50ac4711789284e13a813c8ae715cc60143db87b61b8a4ffc4ed194127f665c81148827104c08a49fb8c3a161c30484c68c8f0fc432387ea93ef150c08a49ed830202f24bcc585098d12762eb80090a5a0f5c1ee849d0c3a120c262856f0271029e21f80090d9e457405345e7889602921c1c3830bcd19261a38b7885e71924179911a84730c4411c47a392f21e8a4eec62f07b9275e1c087c6936713941ee861d180526b629f819c93170dc41d44703869a04f2292c3b9076e17642c640dd8a4a1c0c06e4981869225fe194813c92fb1b2c27788a48807100c444497986ae27b24b1c31512f1179e2f381aa926f011c89e48458b6a128c0ce4077894e01da38ec84506aa024a2a7c54f062a))) (q (ReplayFast.packedGroup 6 0x3d9433b850b15ea3d8a03fcd791ebe3ce47ae807f1ece13543cc8f6480ff2f3c0058d830a162ef485483e908de33d4850882700fe3af26bccf5d1ebe35e46bf8d838cee3d926bfc2ff0c3242c445d8f611eca1b44223871313c600a46bece0d1af742b475e4d7987723d826bbcf631eca082c33b8d7585ba1fda59fc449167d35ce10487f69a2b18fc4a44c8199022cba689c50b1a2530a63e1872e93e71f2417f8d1510c2231426589f3185135c62858ac680a30b3c47b823f00a232026b7c50d123d15461078550990313f4640892096f7142c5bd47b38f66194256bc50b15ad35b6228806a8ad71b3c316856a9ad304b40934d6587e62cca6b1c5b30b253586367806c946742a485083e7146607a235ec4090d79357e1dc90ac80eb18a43658074844f0ee41134d5d8cee3d0a6adc3b522c535661f88c64927311bc49c4d558cee2f0268dc4051a35151e31e87b90712151c1fa4a7b887e294c53d46078da211b423484eb09c2181c6084adf89362b7a6a9c3f119b1354616e80a8935b17544d64d4f93721aa2679ccf31fd9353687b81e897bf2f7c30c4d4b9d9211c47bd4d498ac615a47b04d47856e021a6a2c6cf098e18245f44bad87f244045d6403180ca11c4018450f8a1e002485488272142329e65383e887b713541ed43f58e5a0fd439b4d4390ae34fe3f888709a7738bc72b820b1c412a7e3678a9f0af2131a21dc43b193b11dc64e41399a7213b409c83d6994b32943ea4d3989da03ec1ee861d098934de05983d89a6b23ac1ec4d33934e34c24d9c56f1365269e27089a69a6310f421f847718d934be31086aa986330c41724d2b8c66292a487c63318b923ee81a878d205d06ce27681b2897b12f468c47778b6a23ea091c2c302451d5631086ff0eaa0e7c18787768dff18845b08d2b0dfd1e9e2d785b509850d4e253890e85f70bec3d38353165d34b63c68f209a570d4c3d34d2989da3492693c4eb0d961302692c0fb09851036251840c9a470a0c0fd417793e205da68fc61b0c4200123dbc19d0f6e2a7a5fcc17917f134763178d0c92cf13b44b38cb30339346e200819c9a3302cc8c34b7f8702093a593cb7f049d27764ee8535164d2e9622d8ba498071b442b88c02833306641ea4d17a3a6093a689c91f172e2322687c35f108d343636780049a1732040f048678a1a219a684ce470cea3902683c05d184d1c964348bac86fb1c941be494b8036252a44dc89b079134163168a4a949317643094939975a292449c408382e2020a636c57918d9340e2ec89829a03260c4eb87c70d560e646264cff80920f2257cc01915f20f22632c01918c933f667e80170022387267ece830026379a67cc01b002a388249cc20f0c9d1e7626a879c8e3b18f41b140dd81ba1a4a10cc219043604f234ac0e10e3904a657b8129127106de2238694828b14e40db814482370c2c188811a99ef1e3c5cb834299eb142c4774cf39fea158c7f74cf18f6e15140ce404d84ee0a140268913049933be0318e6699d3019c0328e62986b186c35486ab0bc61f1a073c13d092e039a115c25d0455039e00e80e715a52e4e16e8515186a2e4a672c6790f9118363068b8e838b13540e245118a2221525bdc21116f5337e05686a8995b09e46564cdd8cf20a4a66dc0650fd933662388065143d335e059861f0e5525360d382dd23662ac23cbc6770f2e111c4a64ad787e62b5a4dfc50b0c32234c4df4cd580162392669c0fd0a51333e2858a5e999b064c286812a9997185c21e4cc98c3e3482661c3f3143d33062588430997f0194059861d0b2e31dc5ca4cbb888610fc2a98c20989f110c265843d189e1312557c85f10d221c21e2d0ff113e2abc1e24cb98cee111c30c889f078932de059861d003632d63f180070fca22844574cb388c20f5a381c3730e0532c62538934995b0c2c48940f580960c4407a860b2275306e0468c1a99570d5c5bf4c9996460cd223ccdc308f232924f6c53f0a39265e1cc8c988e4f050c49e848114220a248d48077849601dc06942218442332a113c6310e4d055e4f68ac081bf13b42778634815f034c06f8159012502b61258729055e26e437a82688157093c89383190aa6055a054c0a9044e04ac8db8829015a1f9a054c0a9115a0fa405780ab132d02a63f88a7f0152426a654c62f0c56257c30583088b3f1ee41c991630b3e1cba33fc1930cfd329e237807e994b02cc87089db1b86328e3db854508fe067264fc45d1279327623e819c99330ac45694c958026005c6f24c939d76019c77245438a86237a648cc8f207e15a48154c8f8aca159c81a49cb88b62c1a2e1c05f1395139e3c485c30f050d661ac84e696cb19dc5b24c8d8cee408a322c8610c89322e33b87c89397095c4e54c8986ea0332643c0e1129d320e2b18c2c9903045c08d80f910e531e61d3839f04d21a82209c413023131b62b7819c827f111c60983c909960fac09f4c6588a201743ee4c6187f2083c46b827298b3119c23491910b6a2f3262bc24f0d0e125a5bec2c90a6d1bce1f8869718ee0f9a2cfc6f30b3d05de1db8176966f16c43d44a7780c62cda184c3b5061113d627a8a7686ff16241bf4acb802e2df230bc63d0c2d2a060338a80942b019450a4ab380ca2b2a488c01115650eb613083ac847b0c4c11e48858cf22442408c3f911090d1633c881084df) (q (ReplayFast.packedGroup 6 0x90c03f8f5f1b2225147af82431b2208a403f8d9f0c32227c15d89e381f6278a15dc01f0042295c15d84472185278e1dc800e848708a403f8f5f11fa14cc31a8f3913c63dc475f82430fb1278e00d89e30cee006c4f180b31b35278e7c28d531d890aee7628065052508a615d807f1ebe08a47b98f750cf225165de90a90a2a23bc1468ebe84530aec114807f1ebe364430c90ff113e22ec4a28447218600a4141828d2406310a4a2c283051a480c7628e1508e2263a3cfc94517790aee03f8f5f057608a47ae807f1ebe006c10988fd0f3e19dc762828319b2480c52d479f8f3e111c14192030c32227c65f89e31bed1e7e762878b99b6186215dcf6d1efe0aec238828d1d810aee1098ec100ca1652114c07f1ebe3cec79f82bb1e9219e430c889f11763d0c22389e3005238241148eb885773cec15d8f5e867717b409e425b8fb2154c868407f80fe3d2a09fc3b50c5e05d203fc33b1ebe04fc03f8f6b1ece158c7b287d9154628d475e407f80fe3d7c12d8f391b06082c5de838fa14242a43dc81e903ce0b4c13583930f3e1aba12dc25b1ec504fe09f83b500fe18bc1c7433b9ec204fc03f878b01f63d7c3678d910675259e07d88958d9e13b486884c5082614646b1478b80fe096c09f878b0d9e13b486888a50af615c428b8d1b07ae2aac30b478b827e01fc3c580fb09da1b3c26284c70a2e0b0c3dc84a90d9e131428b8519098e104c1ac878312ce2fca3c5c07f1a3a04fa19dcbbd215213b486888a50a0214641f3859307d645741eb428f803a1f5212dc28f027e01fc7af825b0f160cea43bcc09086d1e2e7b586791b5e3834009819486770a3c7af807f027e096c7a48f4315ee027a160c56318410a3e09f807f1ac23d8212dc62b076a455a09fc78b1b1e04fc12d8f5d1ebe2cb400d8d7d1ed619e45fe425b9eba01fc6c7878b027e3d7c59a8f6b0cf2158c17f8bc110ae435c6e3820b145a361c6708cfb0a020cec10586790c3222ec52c8bbd21421b1c36a8d8b0fee0a3c169825b0e6e21dc3d59159058222526e3c42f1f092cd62578f5f166a3d047a187e1000228da596c4af1ebe3d2459a8b2d1e8904fe3c58d8f1ebe04fc7ba8db98cf2186457bc8d303a104fe3c58d8f00fe3d7c09f8af71b723d7c33c8c4980360652614c67902c92bde3a486c7003605842658c4915ee0b242e8824f0c9230a41974db980363e443cb8f92827f12bc7af8f49166a19e409f8f4295b3019456c413f8fc223d430c800111b2227c09f4d8f9b1e3d726d5cf3f1efa361c7bf4d9b888e006c1dc8619146e227c45d89e3005236ac7094d8f9ec21e2c6bbcf5f1b223d942238619113e22ec4f1802901f6366a587c00711411e2e7ae807f0f163ce47af801b1aee0bd45878d87803628da587c3f119b23b143dc828904962c3c41842f580360bd47c24b6b977a2dac17f4d7d9afe3e1a6bbc07f0f163ce47af8d7700363d7c17a8d869aef1d2400d86cd02c2132c57b8c4905921ee42e8872f1062093c3618aac996f154c4944c13846e014a09fc6770f2e04fa36fc7390dbd04fe09f8f448f2f19dc26a804918251e2e7b0807f07173d7c1c588fd1eca3d747af80b30772111c3dc8cb700ca3af46be828918d628ba1c5cf3b05773d0c33b88fd01660bfc30c90b11176363a094c4470cee006c09484cb0f2e0e2c3c582b7057528ce1698a3291db18a41dc864a80ff3d2c03f8f6883a3143467d407f9aee01fc7af8f3903a236446dc8f5f1ed636bc70682dd11d937161f58a429b830fac11f4885910a2ec435d4daf9b5e2f326dec4431155350e4518d43115934fe4308d3e9b77110c0bf41d19e7235dc03f81d11ebe36446dccbbd21420b7440f8f6291db3dac33c8d7283a33d847af81d117fe101c70644cd840623b20e8c209002603ec5ff84ed07d63dac672880510c200f426681d09b67083c3fb4d779ed236cc79c8d771ebd36ce6d98f68888b11145e64db380fe18ac7af8db31b6f3d946dac6771a2536ce7b08db18c562d1a3cac20918f501fe7ae807f1ebe1e546d88db31e8d2ff61f88bfc9b673e547c7842f8cf2186445d8bc121ae0bfc8588563088e10bc86183df19f536c603f87951ebe320c7b54daf89961aea6d6cf49190719e42858c82965b19e459d479580fe3d7c3ca8b2d1f292ff64078a28965b3e3c2238f810cf20bfc30c90b11176278c0148e171d922cb46af479597fa3d441dc807f1eb63d7c33c8f55088e186444f88bb13c600a47058ebb0f2a42b25fec2e917f936ae8568ec29b5305ec0db4d8f9e86368c6c74da78fe231ea6d1c447005136861058d749b3f3d047a486791b332ef485483f1034d2ff603f8f5f1b323e0c33c8ce5177a0bfc30c87f1215242c445d8f7f088e278c0148e111d82148428a82dd21ca2efc5fe846f04d642ec2334d999ebe364479c801b1ebe186407d8cdb1b32366e1dc8d7c9b333d94339c3f30ce5365e28a88ee9b2319e433b8f908923124402d4d8f9e86111c4f18e091abe3ae214ac8d7052a3d8a5d3c449174e32142ac4d89889201840a74d879f1a35fe26a8160979f1354875407f80fe3da20b0c16108422e54216896480ff3d7c03f8bcf1e9935e651b8f54979f3cdc00d8bcf1ea20bd47aa4bcf87721b447aa8677088e0bfc30c90b11176278c0148e0b0e261e668568eba80ff3d7c6bc807f1eba) (ReplayFast.packedGroup 6 0x1cba21dcccf105a2f22138caa118a9065e00d8473032e09c477c904515422252138c1450036065c34383b70a1a467c13886cd0c961ee44d788911dfa0dae2a98b371a7a1d7a138ceff209e135421d41978eb2333c285882d0fe22a8443382dd0be22f245df820512560dac0cb82710e3621f44ae87b48877018c21d912f103926be1c68aa101b5265e31b895a828b05144b6c7270c0f0edc2cfc9ef215911ae8568e3e888b11ac72242ed8a5202cc1768a7f11590d8631e859e828b051430384451d42082c1b089451d3d0d861db88671d4e1ee48b1863d027e0e3c46683610aa6272c21f48679b4e333a303c05f002e11141458a7f115a181c81b852901660bb2303c05f12d911162228e69088a219c3158e9f0c0e0bb464a8aa11159219e22283b70c56192c7538ccf154232542e1cbcd099619fa222c44500be005c3158a7f115a0bb477b805f002e29fc22283b70c56192c6678efe888b017c00b862b14fe22b422282ed002e017c3ef8827076e18ac325886685db161436891670b860bb2222c05f002e29fc66788d50fda217c1db862b0c96412c54384451c8905160a28ef3028a3a6c0a28997078e407a4cbc06312db005c53f8c54928b161463e4931a1d62e5c61e460782fe2f342e1c4570b6a1614303446b8dfa390a0a2c01b028a11cc2e1884f206e006c23985c3109e11ac53f8895915a36942378cca88d711cc2e1846b206d213e2c286d122ce449c221846f172a31c440e45c380be018c738447380360832235c01b14fe1fb4667885f10d22db2140c515050105161e38643076e11ac36686390dfa192c3898145169611ca268cd4717b911ce00d87db1d3e40e412b84511a8e170a0a2c84f003629fc1c68ae71dfa006c53f838d00361f8c40587df104e1fb442f8a7f115a3a946c2850d0f1e36940c9825708a22af437b8473024a02142688207028911ae2358b4b08d63bdc00d87df104e219e81e885185ba2ac2235c46b109f017c0318e6888d7006c1db8a7f071a333c235479990a215fc68d83d70dea183a3a3c45d11d6276a39dc45d1b8610fc31581bd07b11c2639d860d8c361834384473b8c361c248708dc30336328a335c6f50bda12040a18a110512464464c86ac8c1b117447545358036270a260c0e7092e2c2a21dc063172910764ee8d2687df346429a84c082472b7c2918122878f03ec29442f59ba20bfa140c2dd1635096e031828a81d30f4c272843a80e718f4039407180423d7c07480710222186c7ae863d1b6e3da2038c0711ec103a603880211ebe03a412d82f5050219dc31f8f548503188c5de90a90c7a18fc7ac850b19ea2e3c14042f58c7e3d4214ac63f1e95096e7af802100e2096c79c428b8fda1a2212dcf610c7a3da46c1862310fe2ef470690a919ea35ea074c07100fa008430d8f5f1efa18f47c480e91ede0a2c68940e980fa3d040388f7d05ea3d7a03fc63f1ea501ce31f8f5880e301f401086210c363d7c12d807f00e203a431f807285031e6470540e9803618fc6bc4071804218f401080e900423d7c03e807f04b6006c1058f69052a0fc442c8899177a0f24670841d00e101fe7af802100fa188430d807f04b612bc5618281051719dc7c242819b363e1212dc25b1a3e3cea12dc63d1e823d1c6ae8d9881d3188430d80051eb901fe0028f6e80fb18dc0104073800a3d32027cc2b131d00867af807f00e6096c1f7807d0c1a008475e8f6b1ec219e46a488668043008414583c70502265c56989af009e038407487b11a6e30ec68c460d87de096c039807f03fa22540fe83b50e5501f6039807f00fa096c7af860d1e720a347068f6b1d7a004c33c8d4900ca11c443b460d80e618ac68683ef84b601fc7af8f6b1ed219e45de90a9051a365c75e425b80fe096c03983b512da02cc366806d07de3d7c1da8ebd1ec63d9433b8bbd2152285c39583f91c19096e79c807300fe096c7af45a38a16165a299c5a30c31096e4a4825b1ed23d9c7b0850b0a663d8c39d8b7b1c1a007c14688e51d7a0b4c238884e8a67142c03e82131c1a3af4009859684b71b4447e8f650a66096c75e45718d9a13b445290d10a32145c2b882c31a3632ca1a6cbe10c3108a639d82110ca107d63068a9080e701fc7af822900e60d347ba850d051a19ac75f407380e608a403f8f5f03ea006c1a6828d05061d1c03288e9049e3b141978447146e1be44988ec30dfa2cf23a3c7e721ae047c0e88f90871746e4474832e869b01cc03f86cd07de1ee4141838704ea20c424f84830bba175c1c987810e1e0d3416f42bb888e1f720fac07300fe3d7c1f7838a80e701fc114807303ea3dcc7af8f710cee186487f8cf50e8e3afa0facf5f03ea01fc15d8f950ac619e400d828d1ebe3b246a5806510ed0aee00d850b1906165c1468eca83eb006c03f8f5f03ea3e3c51b8f8904263b24110c065023d07d600d850b032a19dc14685971d8901ce114807f1ebe3cec7a38dad0a163d0c33b844700e6295475c8e0903ea0a041948323044108a603f8f5f04520aec7b68f3f003625147be83f119b20fbc7604945928a3d7c7c183ef1d82019466e494580363d7c1098ec100ca3dfc33b8447181200a215dc2bb1eb90e2e7a18ab31d710aee6bb838b0451090e40e8c0110ed08a67af8229048636ac7b6424380fe3d7c1218f731f1e2acc1468ec88487)))) (q (q (ReplayFast.packedGroup 6 0x82c6198c7a80f302dc03c83b906c3078c891424398f6409a0dac2430cee3902092c7b90c7a27dc41840df8616016a03cc063016e1b441ea847100f2006c00b86b7036a151c28088ef115222b441487f101be13b486885710aa6302c2218b7681bf0ee400786d12042064c40f8681024a0b4c813812d06c2282c06f81168a8f11c436884c512fa13b40c986810a8e409a0dace9b09da43442628553036a3a8a35bc47118061b445c68e9b03261a1c340902711da1ea465b90230cee445418c855c80f30f5405b84710da2165c28084c90aa601e21eac02b016e1b441ea801b002e407474e84ed000a2e342b884c50c5e40b481985010dde40c21eac0b70056018c3f683d518061b441dc8b8d203a0a04819919f15721ee48178b070aa61d7c53b831902e2317c2ae81190d0e132c55e8e9c836b14040da46818a2a0b748db466b8a2a0b744414153874228e45ab40b7816e054c77b462995fa2f020a9c0b702a6004c6fe80b702a6005c00d800100563bcc77a85650cd639a477c820b0c523bfc33fc91b226a31ea335c17f08862ea477d465f8bba46821b5c749150a1fd439740b7816e054c0098e3d02a6005c05b802b2056006c80f800108e2193474f90370c52082c1b5903c8c9b05fc2218bc5207102de415802b02a6193400b80b71d3a40cc366806d0c5102de01581530c9a142c385813b03c6148417481930cfe0b744a684cb16aa0fac05b4309876a458c09f8309156a32a2326c01b203a159480e87d9204518a631e813f0f721a1c2f6855d065209bc5d79191130630e424146018ba21686585813c8abb1ee4366870f0aab2cdc3c141538056054c8158b4d14fe142664590388a0719dc6d1448f8c7227820a9c02b02a61b9477a43fd84be04f21c7c50b14ca20745628aa70aba155424485310fe5054e0318bd915421f7c45688bd02a60ff42388cf519b215940838b6507d610c4221842109960ef4247863d071e082c1eb9060891f1a2484643fd80562f641eac6892059054e01580630fce20fc55088bd115a1f7c32186010b2e11c467a8cd90aca054c08385090a062d941f584310886108424784cb077a16841ea86290c72367445b838f0d6e08241fe4629a0ca0f5631583d48c03018c55088d517b218a430086cd00da248c8179031203a13544a08293172a140434086df0711180655088d5115a1804315864c8c53018c3ef86c90c52197c31c87490f720e2439785011465197e14090328c9b40cc4988601a06640c45e7901c820f159408345758cee1862268c17114ed11fe237802c87df112c33b876082d713443ed412380ce018c46d402b878e00aa065c01902c900ae0b580cb0246193401542ed802203641fc820f028b21043ed412382d6032c2e4802b80563cfa065c2ed0246162c47f8ac901961722091c2ed028a15d42c286d10a52459c8938a53001202cc23f81231eba1ddc1f7412388de110c1db8a2f12ee38347b1864b1ed2048c872836b081622a41018059105235a22bac14502d63d82176c3c702d60514176864d1ec10bb62e48575028a05ac73b8f61002e0bb402e89190a510bb60b58f6105da3d722bac5c9003605140b58e771ec2213c02e8ebc82d71804326857481970cb404c90dd0196023c0b5464d91fe117c2c58ac90d0e0cb44f280988c0f23fc45a808f21b915d62ba86071e710e4e16983928c0f180444685750c0e006c7ae46078aea3d741db864d233e17ac7b346018b9215d479c86010c0e1c9c300465590c22a92326c4731ec518062e486008c1b210445146018aea39dc2e480170aea0edc3068ebd00ba001c1458f630c56192c300460d802e15d41db8f5d1d7a11cc02e8f63000e0e347b386fd0c03333c7b445c98132437465586548b8701740034575895e00aa246c13313f902de05b918687270edc8b183930b9215042ba843f08be18020cbd12f143d00ae015866b028a3ea401581451d02065c70d842309020a248c9865e832f05140cb8fa500be004453f8ccf1f621b340368fab07f2206a0cbc05f032e00647d583f10e96053a21dc61911a643fc285873e80570514767843b0b8605147d4802b1f4a11746e1860d087e11bc4a48553197a316c7d885010d9a151c2ba83890a960f5a015c1451f56018c1f886e10a1a064c57f8adb129a228c4548fb1118a20a40958125091a193432886b103ca2b44237802a8dc300543cc443b828a3b3c2e1873b028a3e940a28fa9028a0edc286819308763ec432586fd1f5e297c26a882d125e1ee4095846f0dd9170e0a28fa9028a3b3c2e183b70a1a064c21d8fb10d9a458c0598a5f105a04ac09282d3025a0d841c986e1022d170e0a283b71f523b3c7408063032e3e94315864b1f62333c53f80110b86386a0cbc3b715d2333c7d886fd1f5e0064574838c828b051433581968f330fcc5dc874ba25e2eca1b5c2dd0a2a35320cbc197028a0f1c1b5903708e6407c22e843f0e96004c3cc8e3c86d70f1c77b8687076e1cec80f801b0502467c81e86cd0c961ee41b588908e97096c77b4197828a065c335c9970cd5065e0a281970e961ed444683b72042409c105850d0dea17b48b191910c6a25ac418846f04d618523dac7b508ba370c433cc69087d1ed6810820b10cd1d2e1db873b1de614340c9843b204e1b3432586390dfa297c416812b0f7222442ba82d30e96) (q (ReplayFast.packedGroup 6 0xee408f8079005611ac81682f700e2019c26f8aae8117133c08f8079005610cc11a86d10772022c23544cf83e201e4267801b0026193480f44cf823e07c481b82bf805608d4815429998c238ea0dcc449037107c60f8802b0d6e0a640f880b3001a047c03c84cf0a1e08d400b801322c6133c09d8e45057e3a9a287c0b3001a458c82244b38aca0fbe5ea8bb117850a660f8800900f200ac1f78299002e1a043c8813b1d3a1a1c07084c1072e04c456988df04d60fac6c58c370f1d0a661f781f1022201e404d802b05161a2450c90ff00e240746b38d6b00be3a743c7829907d638ec68c810311bd0fbe08f802b205908d6015855c83e3047c03c802b046a0a3c1f78017002612cc2868289013201c40f88e4087df01e411a828f023e00ac1f784b30a1e15761458a1900ce01c2287c02b00f2047c11a84b3076a11ac55784df00ce143a259c3bb0136359c6b5867d20590fbe08f80690aba01843f6828b10be38fc5439040846b01e401582350036407464686290a1d0f7e04c8070846b00ac11a828b143201c403383de846b01e408f802b205a40841f78ea10a1a08d425980711c7e0cb486e8c5704a2410422381310be10fbe3ac806108921fb43ed8953121a201c26a90410cee095c1f78da915051af68568e508cfb0a641c7464f8ec22ec42d243df8416407400d83f10c8a228448181b90c9e40bc33e87c8846b006c2b2806707be08d4613455d992a047c015902d1d3a38ec0158a1900e2017c2ae4127865a01c208fc0790056143c08f80fb024e019c09d86bd00f21424003801700263a7c2b88e3c8db7019c0b246bd824e047c03c802b0d6e02cc00685650c6e0a2450886270ef6266c357450f98a601c2267c50f119a246a0fcd163204d049e08f802b00f207e458980b3001a192c81987590d7a40c4059850f119a24c487588a9115a43fc2678829109a1fc455781268d7b044480e41f983f2047a35bc0f900e11a060098e3a823f01e4629811e8c2f08dc36d41518302208208fc07902a2047c30b86d1171a01e408f81510c2e0ee48568013003638e230bc013002e006c30b864d851e38f230bcead0ae2392a08fc11f1b6201e408f828f02a200ac038862b076a192c81580670fda21a471e87952079047e015807100f2047c30b901d00ce1fb46af8aaf1c71185e08f802b00e201e421980670da2022c65a8d5f1c8110ce368808b1abe38ea045caaf0966227c045411f82a200ac038843320aa019c08f905a8867054401580712056019c21987ed155e38f2219c02b02a240ac015807100ce01e40a88007117a40e433b8447086611bc31b828904961ca435590bb0c2b1b0c13445f1803a03844b888de8b47001c45e844914b232145ca458995d21f222c1c20510a908d60338a7f114222f445685650dd61dac518410b846a042a0a8c4af005601c403c81e302a2006c00b8013071e15942c183b50c5642b432582e90a42391428682dd180e28443bf81468b073a6c2b88e38871f40741478e3a82a300ac03880790dca0e3c80e83b50c5642b43258e3b206608242f88150871f14341c7805f1d3a12cc71d8571803a1a1c07084c10262304a1c7c09b000e1fb440d88d510be2abc1f58ae31c7640c41c79033091e40bc10182a5046e1bdc0948e9c8abb1fb4557452d84ae11440b544b39a862b1a1c7cd6b1ace0e3a1efc96514fe108443b88d5114212cc1ef8b3282531a1c4bf8c5680f300ac03c807101f204a2216c50d0b2d10ae216842b197912a60c0858918de2d0c58e885283230644437437f88e201940b0800719b2165c45e83bd198104a6015807900e204a400b837f058639a21bfc02b00f201c4094837f002e12a416180170002325404c826b08e214b4750820b0c2a14042868c6f1d3d14b63158bcd168e132c497864c89533a74161c32d0132214c161883a86ff005c00d80011de6407474d8471065a0264429883b04d6408c2a981910cee204a161c583122904a6015807900e204a4161802b00f201c450c812900560dfc81643d58592428a1bfc22120810b0e50c8ef8853b30cc5df4129805601e403882c3065a026486e826b04a20dfc14e8efb07aa1b34036836b02523bca1eac6771dfe1f243f88bbe853b09440328471053a0f5481c8be71c7a19dc2ca8b091b76407a1eac22107a90a7636687b9053a0daa1eac5a320950dfe19683b90da216248cf878706b205b21b5c6cd0f7220942ae4357985633d2161c02b00f201c416182f786fe31ba161c02b1dea00ac03c8071065a026486e826b04a22f9c71d82c30d9a1ee438787830aee0d5c5278a710e922a1411b86bd135a123a161d02b206602de16e80b6853b18e41b540b78a1a02a203cc07901f602da097c6d102570fcc0098007158a2284045c50118ea359203cc079016e1b4401581e30256006c097829d1de613b486884c50116145c16184a907ae14b430b408b8da243442bd84ed098a001460183b91816148c1e8860b159e14f417b81170b9e022c185800f00b6008a14ec6d116e23bca097c12b003601e405b86d1171a3bca095c079016e1b44015812f1dea019c0958ef309da131428083d5103a2b1423783eb0c2e0f5a095c6d100ce04aa097c6d1171a3bd40338ef30da204ae65a8efa824f31ec16e8515024e081c38d812b025e258414e45478a2a1bba1eaceff1df2) (ReplayFast.packedGroup 6 0x23943ad898b049d12760b48a9b14790f861d383e082af11743a381571b9212720abc3b708ba370c3a3872b02ae0edc22e8dc30e8e1cac4ee8838965b37242c38c51136e0b9e0478168810b095c228808484470e9c17382228b7b161c5298dc901fa11b462885bd02d108461088144964f0174149414580ba05120e0c01300ba095c0e0495f8f721b3432083b5028e0c243138721175e2c1c4af8ab516a525e62da846281d324fc2c280e912f1051606c8144963b16d427f4b159c7a044471c44d18aa6134225ac8f3096a40c426a901c8e8f02cc3a34b13964e093231dc63b00e90b36166917a96170d2c0894afd811614a4038452d802e14b257cc01b002e3a6a57bc86507c92a4681189bb1c8124fe31f88fc838324fc54841898aee07040c44ad1a06e194c71e471b976e1c6a501c4d514052b365dd806e8f9b143430c891f21fe1f32563c01b0026392232ac65515212b160038cce9587017c0cbc3f3032e2ee2259c06709650fbe03383ee957b158c1f747cd89961f3468c4ab18c7e0082553c1a50b192a7e2d780929513323c5329032950f0fe45e84a8381c2014a53fd037203e40e43f58e9e94ef0fc41f98e5094d3007c41c4a578b6616324a6c3f306650d3e276834f218d1076365841c9107114457c44eb8176136a079c55301e5107620e8a56897b03ec24e441d89d618bc20e810d0c5206644a688830979298e36784ed098a14045ef4a5b81fa161c6a24a578c5e13ac365841d14ae18a468c81990e26220e2bc8883033929665ec809e94af18bc27586cb173a2a24314810d0af2148c2a0868094ab2a846674a478b2a3eb251ac4d50d1928ce3158d348e8b1d1452347e984d2093c1cc832e868b0d1426587e894330184008887693ef180c2fd858c87632a8c1d880a493cb01745b9499780be265a4f0c6070b91277621f80bd0bae06342c849db887a449c2c08ba49397001c4e149c787e2246a4e1c8ad117a22841f149bb802a0fcc48dcbbd21520f9c63b87008c130fcc48d44c98c1213224d9cc6f1942140426591ec82bf057c30c49af8a1a298a4d6c4db01720ac21a7c5bb061a0d3a4cdc01d11e1265e008891892eb0edc22e81571b85130e2618fa692e33f0c33a8fbc89873e5c261802b12d73ecc33a8fac92cb235449844c389863e9a49cc3f91271130e39e84c292c30fcc00a84648e7b1864469850d0e7a028a261cf971f52130c07d8fa51f5600ac57a850103de11bc30c83f1078a10f48938291099615e400c84c51d02188436786f51a01130e30c84c31d9e050c49e8c9f0b0e15bc2bc8457174a1ddc07d8891116627f2261c0fb013643fc261849d89da224454e8629093a15e46e1843d13fa22cc5d244c38b0e110423784ed09860fa24aecc6d12a7138c54f46f38c3243fc44f86f28cd7064c335493992720f924a0c05f12812536275862f03322a7a4a0c01102c924ee09e892b84be092a491cb8f21fe027a48dc4650c3124661fc8ac492230184065419180c224440c88876848f0c84123490d80ca018473448f181f21f52476c497049d236e07c8117159a461245bc06500c239ba45ac84f206921be43790589117006444548a78036006473f4795802a1e523cfcc4716b513361f584cc831306240b644cd8f921fc416e8c7b099a1e7a44ac64519c9224607d87d48daf03ec36b45a38032168a441c54b0d0121f64ba8a3c90df19d482b4855802a00646f4484f8cea40ba261c5010985206e4788eab002e3ed23f9c81b0fe521067cc80171d1520fe3ca80111cf120ee3b08e2b00223a2a3a8c7511f4a004c71c474997361d22412c8251bf2006c6ff482580260054768481f903e004c00b8ddc903f37e40088e649037005400c8de4902738fc0088ea08feb38a40088e888fe738e40088e9a8f6b1ed472780191be91ed600880151d5d1e6636584ef099d1e5670780191bbd1e4671b80111d311dfe70580111ce91d8600a87608ed73fcc00c8e968ec300640788de28e972d747dc4749982e3e6239fc77d049d1c5e0ef8b8103c11c2e1318b568e0301241e546ff8cee19e483346f7858a466a377c6770cf23f5a376c6770cf2425a36fc4470dbd1b8633b8679209906de3c681b68d6f106435b46dfa3ca0f2236bc62d0d960b3c61784ef09ea33aa35bc0651925143e224850e89c319dc80942f3894a316214fc29f05e5137e36384de858703e416142ed80ba0bb2074c4e101d11a3600c8d6c8d03186c37f467d86221b5a2ddc0f90d19066622b819885f716ec17d41a199ae0682028c0510e8119363188f388c53116c4d945f180c233a22aec8a719f90ac607c883a81eb0ac407a4365802a0d92287c679138d12561aa8b1480f3071c03c40878032021a0f9c01503e50bce24a82f281e7187407944df8c5a1c02267c6311705104e07d8412886717f449d438f889228a21b6c36d0e2d0bde03c8fa8857f111c7e341f1877203ec856411f859224da045c0f905ed01e60f8811f00f20afc29a89bb01f6022a15fc07903e2047c4dd807901f607c415f408b841602cc0069163207a151c0fb8dc114d101e603c84cf0116006c00983b9046a1b44601800509da4344856861b08260a24508824b0efa291409c86ae846b42b471c408b8116133c0158433071e08d4368901d0d1243fc60a8b8e871f10cc0458079005608d41c74433899e))) (q (ReplayFast.packedGroup 6 0xa0c173824f0aa60c6450e415f82be18bc1da81750066057c31f88f1136e0a0c474824f023e0c9c13483a705562f4a216c8ad12c909d682986752095057e0af82750dc21e2a13ac15f04ea00cc32c8c6e82bf00cc13a89ff085a00cc54a9031206a40bc47d8675136e1d6c1418251049e0c640af846f070e147c3d586b10ed21ad4348415f8ca640b43158a0b02be40ca216c033152a38ea13ac275045210b481f86790f1510b6216827486fb1ae47234275845209d481c8e41205e26dc0ab82511d46017461085f5144909d61148431205618fc4db828311d2055c128826913320aac13a86ab03f6178c237837d028e2b42218c4310452117c01940d780ba32ec06b445f8c7e26dc14188e90f460944127832708be40c447d850d03ea40b40a386d3093e17b414bc2df052e04f224fce9d04d2036415682750e462a3a22fc251050618fc0ab919304d2266415582750d5607ec2f1846f06fa465c32981472086411c750878d0a1a03645474431845238f471d8e4707c719d439e43bd9e1e19d4784434f9c0e19d4702421788e201941a68217178d0aa64fd8b34852b41ec33a9076845347c401940a1807602841f241c5925216dc58341c181fa0ee41a7800e836b132c44e41618ac619e443b414b87e6430c2218dc8825f03f42de412b8b9223fc22f8ac90b161a1c04c832d0f52156a019c033002632547068dfd0ea239040958e3b08e219dc09781930506093c18c91150aa615a486886d11c8d04be71d8dfd135e38f2095c4bd08ba370c2f98e3c817b25746a240ad88e20fcc36f4033815a2ac405e803303823d82019c0bd015a2ac475e8e0d00663d741f98f65136e094432a850d1ec611647b5867517a100ce31780331ed2142c6678225000e041e02e8e76817b02b45588ebd1c1a078c05e8f61020e3d741f9819700ba39dc7b2829515320a0c47486f51ed6093c33a832f0b9627c44f48f690d5207ec3678a930e5d041e25e8ab0817b3d9c05e809d1eb902f675e810700ba223473b40ad815a02f40958ef500ce1b9477b81b5025d04ae05e81c1076e37f477b812b1de626dc12886551df2116437e8f010d3626fc77f412b8c5e00cc77f850b199e08945798006817b02f477a8067025604be6208ef30e3e1f72095cdfd017a3bd43728ef700ce3bf43ef88d7025630a4780412b8da2051c77c856104523bfa05ecdfd017a3bdc25e8c411de604ac5618e68825718fc3ad8a9b0d36036c2e58a0b1dfd02f677e812b18823bcc05e88e7038a017c7808eff1cd2190406d89688257041c02f888d1cd1041e3f390d7029502b6056812f020e05841dc8063154222b445e812b08e21ff41548a79131e0d0e814919f20410aa655088bd0ffa228403184b482571b2c71d901d03fa04aa0b0c06315421f9c45688bd10520d0c3fe8161077a0aa481f8c9118410aa6141863f0f7220c41c3849f090630fc54282a8877b11c44c7901f19ea409a0b0c471154222f40318e3d1c72159450f8431077a05821a1d02b1c7640746b8903315fe333481682d319aa1bf2083c107036b157c3ad4107954222f40da87fd1a2a40fc3708106836b018c8158d15027e2a22097c0ad068606d40318aa1117a228409787fd096a11c40318aa1114222f44568bd903fa0f8c2ba9022896b38e472386d103fa22bc720412f80c62f6471d901d09a207f409741b58686018c5508bd9120606d425a850908e229e431d86d10dc2186231dcb9f0aea4102284c5090d9e2e7c8178561013e40d2284d033045240b4315893f09a340d404f902e84530fe411444b5954222f4031903108e21ff453c90511b62410a0dacaa1117a018c71d84710ffa391c0fe81b486870d0c55088d51142134425a901f20560fcc5779038896b2a8446a850d0969134671d8e431c7a2bec71c434395420d0c284902a86870d0c03184d112be323c61044d180c62a8445688d509a222f481984710aca169453c8431099636f482244d199ea142c61e90eb12320fac265888920590d0e71d86e51c7902f658790bc815b02f405681c18c7618fc54d8342815b13440e08bd910be02b431f8283136e23a41278251065e073c4f48906815b2a84456845915ee11bc14180ad0a3d07061db81c11c721bf45508aa51c7d134668a815704230a0c4db88e90fd107067228a551c7902f605e84bd14b2018c0e08197204507060318bd9032e0f1c04f9028817b02f452c8063154207040cb901e838323540a5c1fd136e094459b8bdc817b29640a580bd1d460704820862b1a6a110c5338a2483830fe4108414b94b2018c3ed8807017a052c74f8257091607042218a33206d052e55088d5029502f66e1845d0e8e20e421f84d10179052e0fe89b711d209a451c814a94b3390c59e8e391c822d0c71e83c714b2391a5a1caa107192cf659e84bd1c792cf603187ed10be2a8446a81fd136e09440e98b37856e052a59ac3b7228503a631f86d10e2603a2599c74710710d0e31f828311d22ccc127414b8a1a0d0c25c84cb0aa6052c08c4b33865e02b44f886a8965b39741f990628ffb11c43fe4a9b8da21c4c2944a998da21c4c57e489d8b7622748514887910e093a2decb2d0b79047e27e823f2146047c2dd49dd827a16ec18690a293171b2c2778412869f06042af834e91cb007c3ad44c98d96132454c42e785ce10fa3adc283136e) (q (ReplayFast.packedGroup 6 0xb6c18f8a4b11ea110c1288ea91016122a2dec17f0282306c1d145b78c6619dc299457589fa08fc3a088bf059e0bee33382fb08a915c60308aba810b005c0424189873e06220dbc675036d15861dd879e8abf314c2b8452f88be34ea04ecc950139051600881448a3f20fc1dd87948a13229c42044cd994a2cca263c2310a5d12f664f873a88f311e43a344b5803a2a0a24fc2cf190109b6136801e8923117c7ce40e9813603a2118c2310ded117e146801e88b3186c3aa443395d210c2215c0e91d9d0f062fc8432813b027470d43459856285a184c0650cf20d12154c61921fe0f9c1e0891e82570c8468840e9803e3e5c154812b00ca03a2093c5530aca049c38742a9855200ac7d3412b855204ac00f830905ee3e72184c01f1f2e0aa40158fa71f5a19dc18483571f610c26154802b1f4e0c2428088ef21fe05cc30c4197802a065a213c5fb08fa276a201cd35160a461a173c63d0f82184a154c12b1f520aa44b5873c85533e9c03284710d723eca111c45708b604be3078403033904ae09780a7025504be7d3817305ae04ae09583c7025d08467d381738cee3eb2097c0fb1f4e04ac57e806301d311c4074412b92d63e9409786cf0c7a04ac38983b90832007c26186fd1a8a154c30c81731f663eb47d783b107860efc1e24173825e04ac1dc86cf0c7a189c3e489fb15423ce2095c12f1f4e1b3c31e812a82af138c4fe412f92d63e94097801f02ae3ec430e862102e6069e28a84cd0b9505ce26186191176140c1a685151fa904be7d2801f02ae0ee409781730c6e189c7d88bbd104e3e9c4fd88511e7105ce261812f825e12bc23881ef10ba085a0abc01f1f2d053633c8216825f18dc095c713042d03a65238fa4814f2a5425e4033832a10ac532842700f500c6893843d1492115c680401f80620ee4074801f038203c200fc033003e3e9c0748ecf014e3ecc0958fab0cf211c41419203009e386a095cfb30cf211c40f740a780663b3c00f8fa700ca03a4018863f0da21c4c65a8fac803f03a4018801f01f604aa00fc0331d9e00c407483bb05061d6c097824f003e3ce418c8e1b0ebe2a841f98553115a069c0538fb081d300cc0748fa7029a3ecc33c8ecf00620b5c7d2414d80663b3c01880e91f4e3e9431f86d1127e1c4c4408677055103a60198fa501d200c2095ca6901e102760088e80806300cc7d48ecf05061d6c005801f11d226dc1278e1b063214340a68fa50ea20fcc04e817300623ebc2658fa702563ecc53688351e723eac19386fd04460b9a095c63f0256454c22c845f0c9905360198fa90eb6007c70d8ecf02ae00447408fad04223e9c33b814d135e47c479c421180663ea43ad801f1c36055c008888d1d01055e0198fa90a1a3b3c0ab85971f4d055e019875b0a1a26dc128801f1c363b3c10881571d02017451285f5184d084609584911e7229547d840e981d2055c10844918c7e1584315896888bf018c4a68445943e11bc611843c838b1ee436881c5098d10c645088ad147510b6005875a868b11c41a243e3a322147a1eac6ef12e1084654a8210829b26bc0a6439188ba1bd46e1843f22b611f42d989750b2105360a68ab086fb19d441742d78a6618740598216855314cc30e8216852f19bc2a7849084532bfc5719042805b11c4016422188a20292095c88f025507060fe872a820f018c08341b5800e10b20afd0310cf24142056c44b142900ce4728033015a06d440f8825038225d40af41b5815a004c00080330ea232544ba81c11c7638f4238822906f9057e114814d830207f43ad8c5111d2047c0b4889d0b5a2c7c2c640fd9bde19d46fa40ad806602b46fe80fd029a057c6208ef313663c0433c8efb00922bba0afc0ad1df602b4019814d13fe3c0407e875b136e157c1288efd0bce0704734414d815a3bdc07e803323e23c040a5c679032903f60568dfd00663bd407e844108de2a54620814b1de503f60568ef71dea00cc8f8869b0e79035e28682d6815b057c01980d700ca11c405680fd029a06d44e59022836b088406b40ad88e201940a680ad1986408a056c0650cee02b480f91f1058240a20a6ce391566390206bc15f0066035c0a680fd0d960aa471d901d205e0fcc04590350cea246a0a6c0d702be00cc0a68e3b203a40bc81583f323e240d433a88c920661d6c00586fd188a40b20a6c15f01ae1b5401991f107c606d41db89b7050623a4128824f0caa0c9c14b8ae7207241040a681730446132c173c2e704d10a5e0198283049e0c9c4db82510caa23a41db82970cea1822173c3d502790a5e1f9903f208e05cc37e8c650996088c4ee8ea8836b0edc71e8d09052238fc21d844481af057c01982e701ae06d480e83f3011640d48178675203a03f431f89b70eb60a0c4748251049e0c9c2e59033141618d414b85ed07c22da474e8171110506d666984411b9211bc22181b507e6052e1c8814a836b40a4811902514ce029206bc03302be0b9c8f880d72062407404e902a81af0f8c1f9863f03fa26dc14188e904a2093c32a832701ae40e481f90370cea172c81e82970bda0f8474f817100ba220a06bc0d7013a412206bc09d02e6035c0da8ea487c740a481183e3203d0b9e7218e3b1c820b9c6698dc91a12391c221878d14ce2f5a173ce411c8638e471e8b1509aa27846848e470f1a2b2c6f289b718a2) (ReplayFast.packedGroup 6 0x93a0bbc25d045a077207ec03102ee06640e381d101f90a2e16d84570c66270407c84270c762e943078b8881fb0b6c22e831f04a2110c07e8ea283330b6c22b831f137218cc4e082ef0a9a0eb42db41778b9200c207ecefb144a390201dce611d6a2894797403180760ed424f803b01fa22fc4c3845b0c5e13f40cc823f006205dc01d84b701fb00ec1da849f007603f422e8dc3087e2ccc23c8487072103f620a80fd05ce3a7c1458e9f00ba3bda145c0170516420414581650cea41f220ac0fd00761a243158d35088611f48938553207640fc1d8903881fb00ec1da80fd093e22fc4c3845b047e18bc27e819908b212dc0bbc4150bf6152c0bb868108aa085416485918ba2353c12544b78d1222fc4c3862f09fa438411f847d084e18dc8938c790bb21abc35382790ba2198448b4459917e116c11f84fd00632f342028d1b0c5e11f42e98459006103f61da803b093e00ec07e84b708ba370c21f8b3308f2121e2eb84d90c0a03b42c88181090d13662eb89bd0c1e451c1eb8047022912de01d82e7096e109c34484d8896f00ec17384b709b31cf412d84d90cea411c326869a89b31a6c3269040896f00ec63c80fd05ce078c0a38637179a1a2436984cb08fa1f0489384d90d5e154c135828705c61cc439c8bd5096e232c46888cd214223540f385c3002e072c3718eb70cea3aca2e1c00704b60d3e02e869a84b73a8c33a8ea881fb00ec1c882e70de203f435c86df0cea3a8c3778017069e396c12d8e1481fb00ec1c882e70de231e40f181470c6e1a2436987c108fa449c26c91bd0d5e154c36182870dfa132c25b88d517aa34fc1a780fd002e170a37ec8890cc2205a378c4270d121ae436f86751d461bbc1a7864d1cb51bbe55789e51df51b7e04e87c91a7e19143758e0300ba37b235ccea91e02005c02e803705162abc72e46898c56088c69a46679072078c01146578c8a3152326c017006e1a222a7c66f0a9e016a0e6c83903c605d63938022809b01341254155916e059201dc1552056073431783b502ea08fc1f5815500760b9c816820b0a1a17fc16e9032839b055481582e702aa193435c86ef0dbe005c74e81cd1ebe40bc2b386750de10736478818102562274265866707a6249c0498251007e2e2c15b81cd0cae217a377ce3b00260fe455b86888dbf191442787c88d7300ec0aa902c8c9b40d40aac03b05ce0ed40aa862f047e05d41f586b90c9a19e481b820b177a235c328871120791936840820b0c991ae631781718dc2122a0aac03b05ce1b7c37786790f9240dc0aa8645002e3a7a0aac2e70dde19e401d86df0f921fc435c90371b1609ac10588f50fca218442181e30bda1914125824f0e521e8c00082510632073415b86f703620cbc1cb823b1ec215a454087fd176a055422186fd02e2208237ecd2d1e3d1bde1938b8b026204f235cc6ef0cf20b9c36f86b88ddf40fc36fc2e71b721b7c37083b50a1a1f341a690ad1e011b7e37087c91a7e391a03ec6790a6500ee01d902b00761b7c81f867902fe110c3158a810a6601f407c828f1ded1b7e01d82e7207e19e435cc2ff0f92215c3f888711c79183606c860d142d00ee315803b0ccf40d4427848a87b340d4427808390fe38ea01dc6e10c56122a01cc7ff100e00ec01c83eb025a0f648c28443010519560308abc8b7b18cc32a43ef87de3d92173c3b50856127c0e882e71f8e36e47de42e79fae07461da82e703a216f424f81e30aea16f418f825105b6110c78080a51df9195635c919c8ca7017c765457580a215d420145bd8caa194c333902b207e0ed43198675206e16f471e90ad0d0a167c4ef45bd977a235c85090a918c216f481e46b98cfa1c5a329c6550cce40fc81586b90c6638f404f865313bd199e77b86558cce19d432a46b98466101c00e8a728d6b18cc4e082310c75199e32a867720691956319848a8ca701845b9448b977a122c5e0464d83ee42222dec63d1271167e2258a8083a310ac1da81d1093f167c393411f823e23c20e8c3d503c63ea424f8bc121ae16f40e884c28b7b2ef4854842b076a3f4c3c787cd07f242b4713449f9f4e10ac315849f07aa158c1448a110c6e0c64286806f1776208a24fc3d51f8635545de848ba1ae42a467b42e7813610ac31985bd05ce2704245842505de04f424f82db13e215342facc4d0b6f11f42e886ac893f127c33a8633177a2f0485490d70bea40cc498902a8917078c20185b708320b6c18f844304a2122c33a85f39c8e09d482390510aa240fa245c48b014a2ef42f1d043209e318472145b7893e19d45de85f3053340cc14c902c893f16dc81a440391ee1d0424f82ab14dd0b9e2de809b0856100c2db86331382026c31e82e70bc619d45de88d7214242a471d89392059179e2a682e507ba13e468d454d88b6115c68d87d0880716dc31989c10136292c17390751d620bb42f18e5485cf18f431989c105b60c7c173845708062e9467889b90a9a342c16285d1075a1aa22f1c2ef0c66109409e863d149617443e186a905e630c22e5c5e30bcd16f604d842b0b96193433a8633013616f452585c91d3a2da471d80110dd519362fa85ca8c7717444068635849e0974309c327027917d633a85f38c6614ca2f1c2511019172e2db90350b9308c431989c10ba20b6c18f822308ae09741d6847d1621122e31990351c8e))))) (q (q (q (ReplayFast.packedGroup 6 0x37aa213c44708923a8a1fdc20f07f607ca210c98111d9105600c80870fb5100633e824087ff0af42e843f784c625421eccccb0f72030c354828707b209e48f383ef857a04f21f0c5d1057a008a1ecc24506d507461f88677146e2bd400081d084b341cc53b825920e10f5e1f884711566285c5d68e5f1c2a22a486b8afa872301740a7437393821094177813c866f135459f42eb89aa0fc434c42e786f2184216ac1e90bfe218c28088c50f6508b620d869683a332e425887e0837b3ca4846850320e506ce2aa8788835304640898aa909fe0d74390873282fb1cd43744153938208c40a9403182ee00c409e415382ee1802017c2310c5a0dcc2638cad180a0772002c00500f200bc5a3863308561b4486884ed01f60ed48568413051228440d4824b148a302a0a2d033028a40c2073c2c502f900c619486370f7a0a1c35480830d82120c2fc85d7139900be018800500f2054c0158fa701ce06a41448a111f6202641948fa900e21e842b286e50cfe386c0178a4283530a240cc824a82a734ac07340f788c2289a073c005076a078c073862f09fa08fc45f811b094600ac250813f05a9039e01880e718a60012073c031000a03dc1448a1104961ca41948269074e0ab40738ad300120f840a98caf10e644f41eb41998d9a01b44188125137103de018800503c618cc0b8863313820a24508880d0652097430082ef058a46742de80f700122b4a0b8c9c1046205dc24b85a08063001403c842b006218cc1458d5b02e23bdc77d8ef51b6a3bfa0b8c1e3000a01e421586330062046c4e08d5b051606640b885330cee29c48259041209240e417785511c8106664e09033206240ac53882ef0462051671d85512059046e364811b028905c6018800500f21ad4215415b938218ea0a2c4fd00a2133a08dc633023500c60028079085618cc5258030823713f411f8741059e31fa018c031000a01e4215831f04ba0b6c4398457066e18cc4e08601072e0b148ce811b0c1e45242bf847d0f7617a2097c6330bcd01f6162807c8063001403c842b0c660ed40f19163025e0ed40028079085618cc8b181450be200c40f1840302b605c477b8efd1bfa154477f417182e238f474f820f00220fe4306417182e233d428588a921ae23cc70685511ecd05c675382ed1c89056e81b9045102606d20a2c031000a01e42158633076a078c0a29163025f18cc17789c1084a174409e83290f7a0ba40974145a05a38ec74e82ed1de904be1c281a907ee18848e840df8aca15c203ec07d03ba0a94120407d84ba0eb44c08c5e8063001403c842b046218cc4e08031025e037c1ff807d124213e43078079085618cc0bb813d0f7e0ca43d489cd181e06f4310808280fb001409783ff0c6601f206fc00500f210ac31989c1046204bc0bb813d06520ed43d2803114560b9427984f90ea605e4234887b0b1e037a097c3b50d9208fc2e6874081bf1e1c25288c081071744357407d938208c40bb813d0652294443d8b7f0f0900c631989c104620b6c22d831f0d1209741d6857f13022732002c0051a5600c4002808309da28ac52686331a1a03ec1da90ad01be2fe403e40df89da03ec3148a9513fa027489e40838062001431984ed145629342518d0d01be020c03e40df814e00c203ec1b31a72128c03e409d873e27f40c7830d0231020e0bc8aed08d101f669c8a511a51001601883b5000a10ac07d90ad1122020c1cf83a7072e2de427682891422092c197889d04d10016097803116f213b407d83b5000a01f4856889101060e5c1cf86e1177a1f248508d3f1c7e2dac6c5809d04d622745d5408396f213b407d85cf116644ea03ec005006204bc04186e1177a428416b8eff17de3be2002c3b5006203ec00290ad00fa0f62002c12f0062029c04188b5177a0a6401880a7116a2ef485484ed01f6001430e84c521a22fdc2ea88f10a46182c4de88b30b762942002c4ed01f600141ee91870c420fac200840507ce0f94280846f0f4e34a4681819c810700c427680fb076a1b3c86880830832037c856841312ce06040c1815d1625037e01884ed01061b8420c86cf21a20ed40f180df0826008c0ad8966810700c407d84ed0d9e131428c851721a20ed404190ad082616cc0ce83d9174a2d22041c031014e22d40418031014e22d406fc031014e03ec27686cf098a146428b850121a2343430d8a63177a11bc854891d07ce0fac1eb915d196224d42c984a5131a1aac2e8813101be14da097c031028a2e34310862b1a1a2ffc1ff84ed11560ebc07d828902e21e9c694812f155617643574171987e148a0a2c03109da2f3407ec1e301b3008c4f140398a461e9a018c1e3006215d401881c703a200e403e9039205e18cc0b8407d876a127a01cc031038e074431980fd007241ac841807d1e3d00ee31e8c3f0e6100e607e8031038e07443198a4b00723c5437d8f2f0caa39ca01cc031033218cc525822d01fa27040e381d1205e01940a280f90c7620341628251233a080c1888117099622147308eb50076004406c803908420bfa0a2c0650c6622148478e611d6a3e441078011028a0bac2d2422d81fa00c431989c1038e0744177863b0c6640bc82685630cf20fba0ccc0310c6627041188177027a03f46828637028e18ec2e886d30f861aa435786c1090605e42ee82e50cca1b140ef87310c92) (q (ReplayFast.packedGroup 6 0x18b430d82350496093c13185f702b211bc051817d15b6057a0acc6ab13720ce4302860b01a613fc0ac8118884f29741ec43a9846a044487481df03c227042138b570cfa125c1d6824f0752462489d4427938207840ef811107b208c4188811711b6132c30589b9051218f4355846f125d0f6e16280350596125c01883db0e4e092c1d684270dc218f4041850d1ebe11bc6478c5a884f18f404183e188de028a1edc2c505960f6624b83618c6a092a0bbc49702ee0a6e14d813c806b00d430f811106c10f2e1cf832f0f5a2d5c1aec35d060e22c20f3c261144100ee55488da806b00d408881e321d2077c0f089c1055600ec0f38b570cfa100453e8639047a1f0c124c083156a44ea0f3c1e30062078411a81df040627048748111000a08f431d86fb04620c44182863d022e236c55484cb0c162ad44dc8d2f04d6079c43490ff113e05f450b8855079505f653b83f10cf22cb201dc1e3006a07840ef82ab040643a4088817d0cfa100453e86390dd21fdc13582d3047a1f0c35486c11622198c01d848282fb078c018803503c208d40ef820302220014333817d04620c4446d86e90c162ad413589b9164505f60ef820314fa0c9c0be4035858a0b2c01a81d914c100d611e82cb058a00c40028035149618ec00182490df50e4e27f818f22a1000e42a87b50006147a124c37f1ebe2f64268403585960b1401a863b0062078c1248399068609040ee42498ba20cbc09e825d04910d0e2e8863d0f86020c58686a8806b08f416582c5059e00140bb813d06862ab41bc84530c321fcc01a808686870adc0bb813d0c7217443e186a901061b042378483009e00ec39c83db1c8508f60f18111225508d6167874111ee18c436384df046907ce72283f303e618620f6c2cf0e8223dc31886c709be13d4267823d03d9099e1d0839f0596099c51042ed9cb219cc84142358e2e133c18981ec82e310a48a0407d80c21f72018c031078e01f204ac0610b4501f603e862d00621b4407d8005046a05c4176868704c6092c13580950cee41042e88289057a3bec72084711759025613182170686110c22380951522038477d42ed8c5a03ec21383430cee0bb21a1c3b91376085c379836482e308d403e862d006203ec81681710d0e098c125826b0ba20af41628e3b07f61c920b8c23500fa18b4816803101163d7c36880fb02e23a7211ac07d0c5a186c01886d101f60ee40e38005036622045788677177a085c85490a111ae3bcc49c82348367001480e407d8062300c0458a4b1382063c1eb86d101f60ee40f183d907c20e4c03e845908e239a477c8efd22c606cc00c83f108623bfc1a18dfc88b3292c0f1807d121a300c04589c1031e0f5c36880fb077200148b181b30fe610cc7528ea71bca3a841f989c3068720141a144338892331c5178e3e87c3022c52586d101f63d7c74e8ab902e240b21ecc0311806022c52589c1031e0f5c368800503c6407474d839300fa408477981b31c7220443f9820f0c190f5e07d84ef160106ce4e081b280fb300c0458a4b1382063c36880fb077242b44c5839b00fa097420081de87272ae401841b386e60ca43de81b286cb11ac77c43438b3a083c2658b9900790cde35e8f1285d7111c3794171803210ca0a9c0190dd500c6018800503c6407c0a98171016618b481c90370bee0bac77b8d591d3d05c60a983b7000a00c452589c122c6203481e825d0c0208c4177903714fe38f4630889882a70014018901f2056054c30f80b30c5a40e481b84470cee33b430c87e5113e0d9471e8503215a3bda0a9c031000a407c8158a4b1d3e018400c815302e240dc51b903882a740ac77b84710b2a40e2043c4a11df500d65b487ec8063054c0888031006a108c39340358062054c01a89730c5a18c408881e3010e0bae131824b0d0e0f8441c40878542006404390491df62d0c7b242a19d422b7475240878032021c77c82eb1df9021e2288019020e053c7b18b43208500d60a98031022220e41cd825d1382078c30082ef004500c60a98031006a18c431683f7054100d65258171006a0a8447b82cf04a20bb40888677088e074417f8ea100c2021a150c03505420bb67518d8920810a8633b81d1208628d47504035a05a40bc74e8451198e191c237850b20660a2401a403182a600c431682a108c218b431882d504c6092c13590dd0d0e01942388595208217b430082bd07ad0b5621382d51d460bb482042a18c5a18c48168add206100c6018815283f3410c19b8ea08063292c002803103f20b548208efb1d460a84176c471198d0b564868677068a11620fcca4b1dea40b48178d591d3900c64e082310061054e00284b7203a0edc0a9849f1de5054e00281530c3618c43168973204a40847ae81f91c7220442a8820f05da409c74d839305a907e60029021204a0f64335902682a700141db87591382054c47b825d068640840fc8b5f09890d0e321834282a72704002902502a640840fc880d0aa20974262ce3905de180225bc005096e3bcc81184c50cee187c059862d215a2ef48108811139d13160028a4b1d36408c2b8856518a63d7225bc1c7098a22043ec84b70aca098c86e8f5c898b292c25bc47100ca408c33b8c4b1611128677e87971de90efe0d182b0868b11c40b28b09077e0d12243c0e109b5118677d845983a23be222ac019002a) (ReplayFast.packedGroup 6 0x40a41cd8251014a110c21e843f0192154c88f815881e7078c00181710062057c316800501f603ca0afc9c103c6000c0b880310c3223d444f88d902fa292c406815f04a205dc7218e47036e39020bec9610736292c7218e471c8209441108de481e718744dd8a91177a18647218e471c7e42a444f8b9315ea1bcc5a88e450a020f0c0798be882ef0fcc339888b1d4505c636b879882bf38ec8178a8d1d39056e2d984be82ab3dd433a8f7081fb10f458884a50d5903be07e8002816f13bc47b874102020f5c365870706aa03ba01ac3b90ad5000e0028003203e02dc0598035000a00c4001861f215a40a48118ef3013e14343f78154816f0014001901f006a02dc0438031000a000c8148f5d0186205205bc0050006407c001803500620014814815b1eba3bcc1b98a6d050e447a01ac003006200140f180b70c3e02cc316803501ab098c3d6800f04ce092c34e84eb01a9056681490231546409205bca4b016d055656c901c816f00140018035a03e00140188003016e055401a40b78e4e000c0188005018602da0aac6ff10dd030e8148675204502de00180050c323a6c3f980371de500d680e87f30329000e01880350006098c05b80c30c3e02cc350800f020f275401f894e816f000c13180350062078c05b80c39496000e001803100de000c01a8e9f0b123d82037d03f0cea40e201ac03500de021e66489c1020d01be0f181f9006a03e40188005010e18c40c182e903ce0b14117813100de0c5a043c15b006b03e4002803504c62bac06a8181124e05dc0af81190226152458e40358006115401880f9000a00d430d86310c5a0554043815f084e0e5c0b88289142205f4125815908de030c2cd8c3509960d7408b4171806a18b400180050c32227c53f415f83b20b140264087806a055431685f6806b2704001845501f200c400281e302be055404381710c760a24508880d02fa0b140ef8203062207dc08b8035099618f40f6859b08de05620b8c00301f20554043815f08aa078c30c889f02e2077c38b8311022e132c38083cd07e241a4223907c82e3270416283d882ab057c0018455006240ac176867900060554815415f81f2073205bc62d016d0356131892709b601ee1a9824a80df0c5458c88da806b1bb414a4003806a00c4002800300f601ba05bc2670d4101ee088861f03c60ba429090ad0c5a1044318815e80df292c4e080b70006044401881a9092e01ec1b9801d0846093c1ba80d508de028c370806f191e3d7a03dc111016e06a44e08145059e01ea0a2c17116ad01ee4e080b70062000c08881a9092e093c197837500f600d400286d3037a113406680d3001611bc31380a30dc218dc0a241bd8c0a182c1c941a9858a19f40ef417784c606044ab89c105660a8a05bc003006a00c400281e3016e18c43168cc908221484174815f8bee057c0be8adb0a1a30645fa415f977a186485488d3045102de00189c1016e041e17783d8816f00c40888003010e001403d89c107b20b140ef8311022e132c6b7817d15c1021e4e0823102ed01ee3938003822200c40f180030c3e18b4043807b04c6003c35082cb04ce275402281da80f7021c001862d0c6200d40188107024602dc37d807b05aa40ca083c2a10e7a09d400c869b020e2b12043c1f9010e098c26d89270496458415383ef06a5021e0d48235000604443168631006a00c4002808703ae09ac0de82750f3a057a0decbbd0c3242a485088bb15fe2efc0de4087822218b43188031000a1fcc04382d509a209641fd8e3a835308d400181110c5a18c401a8031000a06a40eb826b0e7a096c34d82750032017414e41a98fe606a468482750be62b5c142c675209106a65de81a909aa178a0fcc26116cd01ee03d8b9302bd000e525800280f707e48164003800601ec05b82778062092637088b4816f18645ba827680f700d40188a4b0e7a096c13a869b003202da001c15b138204440f1807b000643a40ef81e116ae0aac33e84012256092213bc12302c9092631b83ad049108f621f912703e721cc23e8adf0231000e03d8035047a0b3c01880051496000c04381070dd609d46848ad702bd01ee03d81df040643a44e08035022200c4002823d0c7608c4188811709961fcc0f9827502fa171a0f9c005022200c45de870103e60a641f88c83165906a6380860910e901ee4e082c50c7500d6088803500f642b400e86230c3e18941b982ef050a092c12783ad06e20dd4397873701aa150432f407b806a0444018800500f6060e0c182e7045618b4318861f0c3a186c00781a9086108ae1cf81310e160af20d4c277045621e409e81a904c2267a173c2cb03b21a820c1c6310c3e003c11a822b03ae060c11781310a6e236c305854500b62e2c01341838c5a18c430e861b030609de1c082e6830718b4318861d0c3621e409e81830351075e115863113a6092c12783610dee075c098853711b6182c2a2802700b508d616282cb03cf17441b04123824617c47af407b806a0dcc01881e7050e292c12783770c7a1abc23782350d36041c12d801900f508d631e83e10d5d079e01a815b85de056a0b7c38502de059c3e28a56806b0444018800503c600d411a83db075218b42148431050a0f2c13b81e7092d10c631689d30496093c131832f06e214ec5ab4429806a0a24088803507b6078c00280310752))) (q (ReplayFast.packedGroup 6 0xa5603f80030c6e0a5403c8faa852b18dc0f690470cea41020f6c50b00fe000c31b862315ea07b403c843b205a320c82341ed91920fcc08881ec833f067c0b2428580063e92139c96d0855067e28582a881d33d540e88f5280ff09cc054863d0c7e18840cf80e900fe3fcc7a6897b1fea10ec33a8ff080ff18fc4b68ee10c7a18dc31f82850aa6188430d87f9087a110c14e8a4b0856006c03f8295052201cc80a897b0cea406a03fc621201e01fc805843b12f619d4808429d853a403c748850b0032341a14ec29507223a5a14ac50b17962afa142c1110c7a18dc31f861b087e449c221846f08fa1a8c517824b0e520a1414a8cc5198e229c3b080410c7639d214ad00f1d22142c00c8ba0850b449c237843f0886188c30d8285011e25dc51e807e81d3067c14a8273022202a431e86370c7e188c30d896d01d2403c77783f100c6111400c801b002a0a1474b40e99dc2142c088813b0daa295452f8ae90036005400780e915d61d041cd879303aa01141308b56833f067c13942998cea26fa0cfc63d0c7e3f747f48fdf19063fac0cf8f4b0fae3f920cfc63f0c6e3f8c1f8832d14223b840cf8fe484e718fc7f780a9053209cc31f8fef0c6e400c1f8862112da3b9c148844500c63d444bd90050cea4022139c63f1fde3fdc139863f1fde02a414cc01900363a3c575849084e718fc31b9003146e4012054c0a904e60a5e31f8fe084e702a413982958c7e3f72139c63d0c6e18fc311861b04e60a5414b850b0f9e35fc2f78ff8852f280c80742958222006400d8015050a3a443e78e96850b003c525842b003a3862139c63f0c3609cc00c801b1d2a292c7d042738c7a18fc80c8637201a0fc455f88c9114642c41e4844304e613847fe42738c7a18fc80c8867087902a60549025015209cc13bc637204109ce05480031f4a02a42a3863d204d02a631b80030c7a02a413b908520fe3f241f880790416421c239906d0cf20bfc5de88c504e509de05480030c7a18dc13b8285052a10ac7ec8fdb0a162afc01588a91f7e435c14488f307bd0a5614283f100f2082c0fb9098850b000c7e78079212509de13b9091190641c439e8675211509de1f88277050a232213bc0031fb2006c239889520f102a60548add0c6e000c054863d0c7e09dc2618473205509de00182f707e20a5487f889f04ee0fc400d90c3141a203a14ac4190006240430c8679169e19ec844427797263f2a054c0a90c6e40da054c6370c7a04440018623015210ac7e890ad15ae388a054c623003601e40549095126617ac83940a980362b5c285811105ba00cc05485ef066d03f612586ad055e03f2133c7270902050c144895b003a1df435682b501a105f6127855b224d055e1278157224d03fe2948945016605f206dc0db1dc5015e02b8053026603fc206809284b71cf4802418f83de107c514409d831e08fc3078d1902320274168425984b23aec02e8e7484b3017c67740dd8c2a1aaa042c45101ba021211ec4d511c108d60c08587093908a60c08dd51315088614b866c83e702e40728bdb02d107b621583bb215a0cca0f0c7a121760544851847b12f1077622e8d3283af000c0028fa4839b1b2418f826104ba0b6c22d84570c6218041638c1f06261c1427884f7193a30320e1c4f70d010136318804c837b1c9c0a1848114220a24212833501f906de3188c2f036e269430041b784ba0a940ee404d884a0104026818384c21082026c04d03c101061178c1e8063292c3168263049a0104018417d8b0a1b4447e912714f61a7c3c04177884a092c1268809122607820b8c4570eee02aa03ec44907e601f2018c39f042a00c2020ca4b016620e43d68263042a0d2c0ed8041222102861fc90ff100602820afc8ff1592162c196809902af1a943a241538af21c62091c0650f35041e30e8a4a80ab0f3c02a40d58cea344a064c8970b190236046854e81570f748c384051749020e31b8226809333ec80e403980922a32018c3a106922882001c0830192000c07d83b90062001401c861d01862f0441480ab215a3bcc10b901d13f61bd47ae80bd10a2409a055c0050072020c01880c319da20f430e80c9000603ec1dc90ad1de6085c80e89fb02e23d74079817702ae02ac69881d903e500e65258031000a020c8148003007240744e080d502be4092041c0c9000603ec1dc8031020e032400180fb077242b4091862d0c3a00c4041824902a6186410b889f1d3a40bc3f5902c8107032400180fb024600c404141539dea3bec1758ef88247292c01c82770062000c07d80c905de0ee485689c10c7600e409186191176054c7548e691d3a1ff473b410784c6003c15e817d020e1a820bec1f903cd05de07d89fb02e21a8201cc00313820324177842506e618ec0798038810727ec07981710d42076411e822b0ade0eb430d8c9d010505c641c82cb04c2076c12680451615055e35085d10293076411540399382000c07d89f11412174407e8d3108fa00e464e40f3826603ca06ac9c101f6070c06a40f381f6180c0ab40ef8dea02f607d80bc81ab13bc0a440c981de00c4064872704910326077800301f60ee40188005038e078c0b880f31c7240a4811809f21fe200c064862d15e203544328db3041e2e3c3f98b448193409481480fb0772003c4e080c9203a292c0afd0230b963a6a064d023204a) (q (ReplayFast.packedGroup 6 0x5cc09281838c660bba0b9c0031b1208c4805408d82860024001808c81ab002406a833105c10356004832301aa097453041438012105c0a1814b81aa13720a1c009025f0e7c10d863f03fa26dc14191f103f6098c18180db860e2d5a06ac32312fd02ae66b81a1149609b2023c28d0012000c4a8828904c609740c18099011a011c05982ee808f42b430f81a880130024023807908be05cc261404788be010e02186771fbd010e22f8fe48013010c0048047011b38b433b8e30808f002403c8e1a801318dc00481470c562f340bf840712921b342da80471422093c12682790c6e306c2a782370c021a1c23482f30c161d4c33440478012051c36686371292101c0bf862b06460ca43bd80470d521b0c179813d046e02341254047865a01c400481470eea0ca436686d100860a24122842b00f201fc8a48521184a011a004c043001202ac21580791fbe0024055842b008601e4092801b01aa01fc33b812f01b6022c1bf9004825f09e419186010e9a19641c441259fe219dc7f640db8f721b3431b870f0f0616c406d810386d6093206dc0750aae2a1206ac0ab049e20c436187b90c6e1abc0928323065204f43a68483187e0e22055c95105122844394809910620ca436187a104d10026004803380f20842004c6370086002403a80ab1fbe19dc80a8ff1200a006c01940438426007a004c0091fbe07b4004c00900f210ac4a882890e52026413483a70981002600486250382010c03c855f085502ae7cf86771f3501fe77586771dc9011e0c981ed170e2d043418ffa801300244a889b7085601e4021c1ed1fbd002634385ed0c0208dc02188dd085601e400f82510c6e04c4161861700b601c434580090016044c31382b701b6018c5ee801b1fb9010e31b840b081201fc30f80b30cb6003c02180470156024c4bc811481570d640c6819d0f7643b4607407f84a218dc34385ed0c0208dc47e8c73001a002c03f8131022a1254029407f801a117c20583eb099613fc2af81310b7210ac0898079056e1ebc7ee40578e1a33ea02ac057000a07dc4b6805703ee1c2402a807f0c7a18fc30d80ab1dde3a5c00b805d000e22b446a8cf68157035402b81f700aa01fc384863f0c4202ac0818ac5002e3a22081c259087619d409740ab8a161c2431b863f0c363ba4733801704ae2b140fa82591bf6066c081860f015504be02e897b1d31035602b81f70e12015431f807f0c7a40547498017158a01ce02e896d1dd5015602a863f00fe015c31e861b1f463e7c0398db51f3501ce13980558296015431f8057039a01fc31e8fff20023fec30d80d480ab015c0398103033601543078a2a80ab18fc02b80730c6e0734081819b05b6116c5d28341038601fc31e805511c60fac0de85530286449c23781d50a1644dc09788a9215221345de820f2016404c80b87631aad083e47186750f223bc402e87de83ab403c71a901506fa406a0decdc500fd04be7488de31d32248c749407380aa015c47181cd00fe18f431b863f025e01cc7058f531eaa3d6c2858922825f04bc0de8e37203640443c88e990a16017c48c41bd853219d471a89411d2d04be718901520163a4c285899680ab015c03f861b00aa461c05583eb08fa449c2a98a4282133d5c7aa80a51eb5040e23e8581224d015631e80570c3604bc2fe8109037a2cbc47185a903aa0024081805505b507568ce81d5008a20e20eacb2f11c6044c1aa828b16ad042630d80570bfa238c087810908460c7c0ea85a900b60f3c475412f825e015a0e6c057039a07dc10782770f7604ba13bc62100ae04bc2fc857f1821083e31b863f00a107de31f814b1fbd07360a5863f1fbe01fc02b863d0c6e18fc47181f71d223a5c6f1850b171e22a486b863d0c7e238c74b850b0c42186c87584b90996154c1ee845b039a449c34f8c1083ef01fc02b863d0c7e188430d82db03ee06f46fd8eef002225ec0da805f1d7507de221831f04a22894714414b8c7e052c0f6c6771fc9052e30d805700fe344c31f863d1fd102a616d812f13e217d2028c051080501fe14b800500af052c02b807f015218f40018fb700f2417c82e905b0cea36820a5c0570c7a409c02b807f02960a140e8c0792051052e02b814b190640720a5c7590152015c03f800312da10ac10580c31ae902a613b80578c6e052c81b86370c7a02a403f814b0c46074402b820b0c42186c1f889f308e60fc410585c10c8a132c45688a1120628c4328829d20de1c4442c4057829601fc001863d0c6e188c2158fc507e207b410781f71d0e015c856420f80060bda0fbc07f000618dc0a58fc50856188c31e81d112da3eec5a7838e83db18f40a5807f00063f2c31b8fc50856188c0e88e2118c222645028443127a0bdc5a78bbc80af000c7e58fc503ee083c297800308560384004805683a3000c00d894b19f210ac7e28fcb01c2007485683f100af015c10181f6829701fc001863d0c4604440f6814b00361d2c856842a829707b403f80030c7a18dc0a5842b1fa225b47e081d11fa9052e03f807903da18f431b8295172242540a59072852b01fc0f6863d0c6e315443087f116d907b603f80a90a160a541f88abf16de228c2658857118a07b414eca2d04160adc328873916c107b614a8abf1152435c0f6850b00fe000c31b863f085625b414483d50006026403888f30985) (ReplayFast.packedGroup 6 0x20c0374037850623a444380268057001401b8033001200943938043155e2584009800300562f641de403780660024012872703c60edc01b8023158100de004803300862abc00987ed12c20824001802b02aa027433a8ec5006e028473d873b1f09027600487ed000600ac7658037014239f439d8f8a8087000c0198009004a1c9c21540338492010c04e803280e707ec0ec80da806700cc124804300e6071c146863f05061acc3ad89b7004e093c005877b0766189c33b8009004a3a8c77d847108662202019c0331fbd010e22f8033008501ce0f680338492000c019405f8f86009a02ec005158d00d6002881a804f117c4db8283049e0ecc31f8715070d00260048249004e00d4359845e806b002402f806e804f029c01a805f00ba3a4c8028073004d0176004805f014e00d44b687430cea3a6402e9009004f009c0a180d6804f017c05380b112da009c18f82db18360c7c1308633084a0e8c17780a906e5009e053805f0012009c06186751d2600647f840c39d3200647fa406f9fd619d47f240278012017c05380350162035423b846f00aa030c1f580270c6201040868177024a0c0411986e70cdd009e02f8035014e002405880d508de030c4b68477004e03fc097821503ce09643ef90a91b4a01ba097c47708de25b402a8301024a092c0ed86a50ba207e412c8177103a309430e83670c21049613083ad0b2103fe1f5822f0262016a061c96d143e030c12c84cb03f2079c16280f90a6d035602a843d224e16bc23685fd0946129c2528b170d561a9c0fc81e713ae08bc0208a0100b60c34183853b1215030e2cd8ae11fdd029e004808388be105c4db82830186093c2fe847d07660f8a01ac15300be00240618035024a10ac04186751de23a6402e80a701f614b47fa408380be00240a980c31fc900d602f800902a6030c058896d01fe03547498eeb1fe2017400c844507d60fc4805862d0c6e020c01a82330441035600481530186017c33a8e99016203fc7fa8451003225b4778805d088a03540a783eb202218b40a08637010600d41198261075a153c2e88a7481ff18cc0b882da81ab0174228819a8163002405840c388be18fc4db8283049e0ecc06a89f1075a2b543e340b19c6e19d4718405f800604940588675028610ac004805f0d360834061806f0a1a04bc2f7904b20922b9c2e940c3800603fc058867502860494004869b095e134c077823504ea0a047b2405f80be000c09280b10cea050c0ab8009018612f4751817302a6052a02fc16b02ae02c433a800900be40e475181dd018505ae0588675000604940a1842b0cae410202fc00300d2017a0abc0091a11052e1d78ba502fd04be28a8d5081ff000c02f40b18296000c09280090856006c10680b1000610ac00d83b71e02411c2868c550bde231c23a40b1801240fc001812501f602c411a805e8163000c092800900be000c215801b01de3c047b5828120a5017e02f800902ae3aa202fc17d016204940048157028604bc215805f01f20d3c296405f824a0024215816b00be03fc296416b9f0605ac765417d816204940048157025e00142158153029205f40048ea882fb03ec296805d0ca502c60ab80091d6a02c40be41578cea3a8c33a815702fb04940a18173a0723bec0b5c05d01ad055e33a80b1824a002434d8125000a054c0a48143025e10ac0048d0900ba03ec0798f651a62064c14084430fbe1f8c825816b21e620f46a280b10ad9052607d84410b0e372423b887c8287050c33a81250856006c004845f002e05240a5c005001240a20a4cff51d3238dc22e8dc3166611e437a81488287049421580170036117c0a18e311d263fc437a84cd08ba370c23c814989b210fa0a1c1250856006c097c009000a030a092c96d0012092207fc111207d0026004845f00120276097807e811b01fc10d8263035901fe20b814a801302340048047076e057c04e824d049e1eb45088261050e1744162807f01fe02cc007822b004503fe1b981a9125a38aa03fc7ad01fe01541db863305b6055c313877900fd0276004808d078e015413383290646057c023809d024a0dcc7144125816618b441c802301aa09141ff40d58e2a03f204ec3c700aa099c092877d021a449c05986a51072092c011814907590236004808d0856099c508408d811a002404e843d087e1a9439f409d878e057c0238055024a04343dc896d184a3f843dd80d5013904963bd87790ee205f206ac15f008e116c092409d81aa154c8938a530d4a1ca404e81259e963b840318fdd0036035a04ec45d07a2027206acf4b01660edc06a801b001e008c7ee80b308ba0f4c2468ba481ab12e446a8aa11dc102360468951085603544a8800921ba011c1e3824b04d63f747f08c55074a3d2c7708aa10ff6005c2378dc31d1103564a88009078e035400d895121ba011c1db81251dc209c47ab8835233e3d4a092c0471fc1035686e8009008e0f1c7f0801b071a3b845508f4a811b00241e3804702be25b421580551e963f84770850d18aa2a8400d80171fba3a2411289490c3a18ac66f824509cd01fe22b857f0872088c4c14047800600aa004c0d50286011c0048003011a06343d6807f0cee05ca03fc00300fe3a3402e818300063a340928b2903370e5c1b982c5057a02cc1288414831b0e5c1968373058a02cc11541739d26)))) (q (q (ReplayFast.packedGroup 6 0x14e025839f072e014c03783b901aa0edc311802103622c941978a111dc2452417e404b8bda0ee406a806f01d6014c1db8b250362188c0108069004a03c41328729190e0934381842b06960d1c51f8091135627ac0a185ab0956012c50789950a720be406140f18016174407a89c9103203540c98ee081d704ac2f685d10535038609e80eb04be136a029c68700a617b4098860080a71a1c0708601001603ac152805281c301bc1dc80d501c23b842158625076e188c1cb8103023a00840c981250a02148407887b90e5e0b4c1828303163626c40e589b4824b0ee41378c251389047607082c2820718948a4835f035e0cb43e540e180de0ee406a8129072e040c09280e10a4230944fa8131096a237c4c98237023a26a44e28b8b035504a60af892b025103d6394824f06ea04f206bc30b1715033600486e880df002406680d701e203841d383b9001618941db862300de1ccc2ef8baf0e42120c8d0813709ae080c11b86e904d62562037c0cd001600341818307060a016460e80cd00160c1c182805907d60b4c1dc862300de140428e886b04d630fa037c00b019a0c1c182805301da035c07080f1060601bc215800d0c4a0edc311872d0a6e2e2c089827b00421a2c0aa814281e3002c1da8313062a1d3c3a68a4081c30ee4312862301c2049439985df0a3a27b42a140e186260c5425a40d78772035429082e901c2035c00483b5076e3ec48138c492065035e1dc903c819b0ee406680d701e240f41da83b71f62414c8139033085e412a078c3b9019a0354174852101c30b7428a89f481af01bc06b80e102be1e82070c0d700de0e5426040d780de035c19583be81af01bc070800b01ae057c06840d780de035c24d815081af01bc06b800d076a0edc1d086950312118a06bc06f090e04ec070809b0eb2035406682e9076a0edc3118025027a09f415582af096a2374354818102a2078409980d705a210343b986d50c8626240bd89a1133a07944d140cd801603d4078814b0856038406681a30132035417180e1001a053a0a5c0f101ea0354005800d00f2052c07080cd03460b8c0a7c157029e0cea0a5c0f101aa00340a582e30302087a0a5c07901e203d41dc86250c46343c0a581651275055e0ab8187153d055e1dc8625076e188c0ab41658772003431283b70c4606140b381690692025c2d781578b1a14942ea873682970ee431286231a1e01e407880f5001a0edc193816e81e303d4078806f029503c61dc800b0c4a188c07087a1019a03c41c18846829703d40a5415582ae05520a5c3b7077206c431180210c4a32444f3814b049e1ca412589f9065e097c0f2837713a21cbc10086630d5103d60af806f01ea04ac2e8415f990e125a07ac0f504ca174207ac3b70c4600840ab824d0d420d2c1a380970122110c07a4157876e018c0338ef481eb10ac1db83b90362188c07a802082ab00241dc83b5076e0a4c59c40f5877200341da83b70226046407a84cb02862ce400d8b94829f06143b388368297093c394824b06e20ff20a1c9eb13a207244ec4141801207aa097c009033d0496183830509690436070800b068e040c4898c890279040e186830b096903c600580f081ff00245ac40f186f20dec06640db801201941a240d7801a0ed41db816d104216bc24d846281ab187c31181ff08bd030e19e8bea816f002467f40b580122ef2058c00910d902ae02a894881531d0416784fd07ba0bec11f40a780120bfa052c0090c310276004887e811b04ec046809d006e3b8204fc009052102760548ef5011a0ee4001842b013e1b2c04e841d14463bcc1068ef8813f00240548ef5000610ac0468f0119ce338c77e878d013e0bfc47a8bbd21fe215c4a190a110e237f40528443087e10f469890ab014e154c2378527134e09440008aa307d20f9477981d3039e0c6c18e851307da113c15c8582814b0024001842b01523bd404682ff177a42844828f011dfa027c87f878d19c602941d8868f04a209542a9824b224e09ac237909b0dd20f9416c829e814f0024001842b05fe215c5de90a110e237f469889a7014e010a054c08d00ce3c042b480a9003e3b843f080051de502a60468f0100063b84359859f1cd1027604e801f1dc20014053c42b00363bca042c00904ae0212050c01b0085027604680b6812b002417a408d81420274368863f0e260234004809d003e1b4405a83c71e2602543598e70811b028404e86d10c7e1c4c00f808d015603c2050c09d003e24fc31983c70142154c7848f03003e15c43598e6a8143002400f893f0c661b4405a8f070c7e089c7858713038a2f8c786850117da2a1c16991091bfd02760378ee0811b00244e3406f800601e4215406d843a077a021c00902c900ce04c8fb2801300cc021815f00da002422f808d008501b6004845f00da02cc30d804300fe086c1cf828300e626da036c00908be010c015d14500fd00260048033004a1c9c04e800900de00ac01980251fba01b400987f511c610aa036c02b00de010c0198fdd128a01544a48fe1158a001c7f48a5f0d9a25a43dc810300da1404319918319be0c8c1fa874f0ba10276021802b00663b84031815f1e9501be019806f022220e40198009004a05d2037c043005600cc00480250e4e057c0378ee71ea2018c0cb406f8066010c00485851746459a021c02b0066) (q (ReplayFast.packedGroup 6 0x243c1b98b62812301dc00f800d01f2008c3ea82c3007e474c2f285e10bfa0c841af804b09fa117c0e4807b01220b440ee8b8a8123012c011892707a601dc27e800d003e03e43ea803f06420ed40c083a7064a1bdc18787310da60154639898280f701dc011800d003e03e43ea82c3007e097c590404b81f2008c3ea85bb21460c34025893703ba047c51582651139012e2dd90a3061a01dc1588321064e04f40e6825f09b6012c03d40778046007c006818101f2014c03b809302d202444fb84f922a1024e00f800d01f2008c3ea8077007e0c8408f818101ee069405c860f22222272048c0910046003403b801f01f2060407b81690b1a175c2ec80d301c62c42048c01f001a03e401187d500ee00fc12284ea80ef03e401187d501320cb406282b08047007c0068181004616ec5c5807705860264343832d092e214c15882c90aee02fc27f80930c16118a03bc023171616ec00f818101f2024404a807706420c9c06386030b6a16b427d8093124e07340b487d3048a04f4060830f0176020408740c7803e077c00f80230b76025403b8327064203e43d881c9171600340c0825f048a04f418782c909fe182c2fd853d13ee118c0b480930172030400786230c4a0bc435740958122008c2dd801f001a060407c865d0782073a048c023171616ec00f800d030203e40058053001e04ac01f83270122075427f82c901c102462fc85ad1479008e00f800d01f2008c0058053001e012c09882c30256072c01f4023803e00340c080f900460b0c1e08a3d0b1a27dc32e9150810326e46268a2680ef003442982b10b5a2a9a011cc5301f2020412f801f001a060401189f7012a4542011c0f90122008c040825f047209944b1818110a605a41938245034a04f41868135214601dc063809301ca03044dc810e818f2b7c626810e80ef02ec04980771126067425286708177039405c840f001e188c30f866e812b16b42c685fd0bb6175c2ec8b210561020600f818101f2249c08080808123007c0c080f904c6249c080804b0103118c03bc6030b6a4542011c18101f2117c3d8841704c6012c192401f830203e403b801f10a605a4893837523b5007e03b8581003e058c48a824e803f03e403b88390102092c131801f00460ac419380f9131a0204125825f027a01dc131842b0c0e094418c85810aa620e40c086f702620adc0dd82c90b76024421e809301da136404a81588123306c422805a81030ac4193831901f226342c0855300ee181c12284db124e0a9c221845d0a360d4c09e81330dee0b2415e85bb0856132c0a5815880ef03e43038839001a06042118ae50102264404882b100ee02ec8cc4091818a46a4127400d830203e4633800d0b0e08d4040c169018e449a006c10710a6060407c8c67001a13a4271808103e6024c04881a5033a129406280c7065a043e356871d0d55041e040809123522842048c18101f2319c00684e909c602040f9809301220ac40b48aab048a034a040c00d09c613a40c080f90952041c0f0808101260734076819d0afa1d5c429816906c617945904081801a041c27484ed03c2306c04084630bfa078c68b408189de138c0c080f9056205a41a4857d037e097c37b810f0101078e0f182450561078e48a85fd08c5078600684e909da077e493810108c5041e083802318cd072e12f8612820f0ee407c872b003e003427184e909da06041e0819d04c6040626d84a7124d00366338107039600340c085bb12fa262c08080f90d962b3c1b790a3061a24dc2ea8523091e012c12f812b068604f2083c18104c6444408389271a5615cc12941dd8302136c02580b9064a44ec1cc8a8a83ab180c2fd81cf8b1a28f20e6c18101260ab4493403f830203e442982b10bb6163430185ad0b5e16ec049803f22a1072e85185bb061a0ee45608229113a453c1a389ac809703e426d803f0095003644e80f90302428c1ca8347001907260c080f9043e0b8c1838303171507160338b028013002448841c380122daa0c7c009031d0706004825a837b00245434039801200e20d7c009146906b600484b2834f00240d341ab80120b5a0d4c0090db5068e0048532834300241a6419f8012085a0cdc0090e35065e00487cc832b00243794191801206420c9c0091709063600489ba8313002450c418780121c020c2c0090c9d060e0048c2c82ff00241ab417d801221da0bdc0090d1905de0048ba682eb00246b941738012344a0b8c00903dd05be004889a80530024014416d801226fa051c009014505ae004876482cf0024464406b801201aa082c00902090596004850682bf002459d41578012281a0aac009121105460048194829f0024514414d80122f5a0a5c0090ab1050e0048b088273002488c4137801223d2094c009104504960048692823b002421a411b801210da086c0090d21040e004876c81eb00243b740f18c3a0532075c0090e79035e0048b26809f002402740d5827210f2054c62d023602a2065c0090915030e085826880df00243e440598012032a029c00b2159012e005800e801b05b48eb81668017187c525804b02620034029804b001601bc02c83b9076a2e2c2dd82c90a8a16b427f406f80a6035c025400d80de014c02583b9001a0ed40988b8b0b7606041648a3d0bf217ec27f406f80960e9c1cb83b5076e2844144810d03c1) (ReplayFast.packedGroup 6 0x311c0218143107611c40438ee0805f003405180171fce00e40248095001e00ac7ef8e7f1d2605e431989c110f600bc7f580c90ac602043c684cb145627b42868c62805f3f9c00b8039009202541da8e7f0c6605cc74b802f00960222051c0171fce00e40248095076a003473f892105ca00bc26583eb0112059c74b80811fd6012e3d2804a810300ac35d8fde809300ac7ef86f9009243744998fea807304ec7f3802b1fbe02040488095002a023c0448039046618b462e8e88811f1354052889f02be08b40b84081811e02047f5408f876a005c0178089009618ac32581731655012e09d80390a1a06f2017c0171336028c215401780563f7c0e3802f0026005c02580910112266c770850d034102260068de2810300ac6dc8fde8097071c022c02b009601c2017c02b02a23f7a007c00f008a3f72007c02f004a00ac7ef80b7017a02043688bf109ca0a244a8819916f20ee404487bb12de003a044ca4f0f01020636881470512254450885530efa15ec0608501097612140958067018e11bc357808f0102186c2498089015d031e1f490b502350206144895114221ab404782af0101030636880ce817b00ac7ef802f016e0a245088025014a43fc27680bd0c421874367918707d60f941f3846f0a021abc19a8d28817b13b48688413114a05740ad408f8d5a0ce48d480d2805f00ac7ef808f016e023c770802b1fbe00bc0478ee100563f7c022847101e2029450490ff21ca3fca05bc1ab1dc101160158fdf008a3b8450889510632094405e83f3002a04dc037804f023202dc0c3894310c2106c36886cb0092074c7f58fe70dba040a05ec0451dc2023e0f88e28809300ac7ef84470ac2098c7cf40458056036c7ef40399d2200347a9403181f23b82017cfeb0da2049a015c02b009200c4063802f1fba3a247f280391c5100be0158031009207c40608259011e3b8406383c71fd6054c69880bd08ee294c2528553005e282431e91bd008a1aac3d5850918f2174410a80d9049a21cc07284cb1d123f9442d8fdc81b30c6407a87ed128d00be0248031011e054c69880bd14a6154c22181f10182031c01583c71fd6047c7f380d9049609343508279042a0d2c01780e50856132c1d8814b1fe1036601580490062031c047811f1fce0f1c0a98d31017a294c2a9844301823fac12880a5076204247f8875d1d2502f605e819d0a46043a060c1f1018e038c0a4408f83e2031c2fd814901e500c602483c70056003401880d903e2053c0b1808f0d9613bc4be811f0262041c076853f0d42097c345805b018208ea047c16300920f1c06c81f1001a059427180ed01ee0d44350868b011e10f43e9846f00b60fac6a080a482cb0564024416380920364099815982a6146c698411f823e14144be414f81de012206cc727009200ac06c404981d600ac7f0400b8092002a078c04901e105160248144826b01241b2413180920b32095c04915f9049e024819e823f0124264411d8092064208cc0490319045e024828e822b01240bb411380923512088c0490f6d043e02487a6820f01245be410180922d5a07dc0492281014e024805281f3012485640f78092045a076c049022903960248118801f012400740e38bf217f42c08dbe817701243058952811b250c07a40839e4e0234761402b88be00ac05d80828057117c535802a81c3024402140298032019401440d58efe159471780111d1d032e0d48fde818f01244488629153a13b454a857913fa22cc5d280d4806300340184097812e0d82062c4dd08bd00d6001803481830edc51140bf800601c205dc973008902ae5bc80aa8173106409340a38c66032a025c50d0306028c2a9856508de449c7ef4049814a02e42868111017602fc7d284af03fa012c03c8049205102fe05c81fd000612bc0cb804a8093234c3f780488177065c05cc0fb017101ce2b0807281731a1405c806700c640ac4f78ef6817307f47f080031f52001429a80428167433c05340b182ca2ec4058409f99b6029204cc0a5031e1fb204bc261048d00ae015845e812b003474540939dc205fc7f984710122019420c816102fa049c7fa4091801a142203dc50b02ca292c039cc471fe100de2868567030500ae01b802b008b011401b804500fe086c1cf80b30c3626dc359828300e50116049809100f6000c3188fe707e2029444f83c509aa070402280310fd63a3a049c09100f6000c3188fe70c5a400c7a98093008a4042049c56702bd0246001862d1fc601ec059861d07e202940ca90ff189e0f1203dc63300063f72022c003078e18cc02280eb1fdd0116001862d0c623f9c1e380450002027c2f59002808b000c1e38fe10326010a017c24d049600bc1cf821513820d2c0ed80b3048220e40228112806300c413186a080ef010c12c81c5047a3f7a025cfe102223f7201fd01f205640dc224814e8053112460480288047000c0658e2e803f2854770400b80161caa006c00d030203e400f802300ee012c27c803f056205a419683270b1a17f40498023009613f401f82b1065a060407c81690aa60c6403b8005003e117c7ef8ee11fce019403d8443023a22e44248fe506d23faa03dc18101f200fc0b4801f0046012c27c800d05620cb42c685d90bae17f403d8096807f01dc07c80230faa007c0068181058600fc19391d30bfa0244049d1110c66))) (q (q (ReplayFast.packedGroup 6 0x409481183b1088602ec698400f816a4284000801f001e2efc813400f802e002c4b68001003600640078e0d02ae37f2007c001002e25b400d8019004a029423283eb003e05040a9806f10c2029c482863700ea008c10180471832003c01386f502b2138c09980ed00b6062c2df86a0804f39a45508e76804b3d940ab8efa803f000400b815300de218405389050c6e01d40118207040a02d4854896d008e09ac0f2824b049e1ca4128898501fa1aa423786b107d20f94295801f003600641f6884b065e0d6c0128f6515423bea012c0a7120a02d44928139021a049419f85a7004a3604288904e804b0cfc3c686d91b1a0db4829401fa052409400f90228047000402380cd04d6092c1278251130a33843549029204a408c358801f8f1a043200cc0b5215211046e4858708de110c1f4806b0a02132c69240178002005c00c801b0365006600b806f00020064322902c803300040d980010032188430e86cf034e40ca00cc017205e046471d806f0002000c1dc8a232062003c74e80f9001a3bd45508070802f00040018fa6802700140004011801a01c2007c01b014e215c12b845102f6074c36e814c80170274000c00f0002105c008800b04c6003414683250316004c162807f0d41004e00782630002076c8b08218802300040078017002218c459888f880230004007801714d6004c0088017003e003c00088c30032098414181e7004e47c41cb87c7186a17f44dc401f801e008c319801e80470004535800e803f0004320800f1186105c30e801904c20b7c29d803b01ed0066007800103b6086c50940178002003c0088017073e086c8a281010c36007a00bc011001e000400b861b138201b40a24017801e00044aa8001002203ec0a2834b018900460098001001e105c16282cb027a09fc31f805f085a334400b80110c4d005e00782cf058a000403f86d28027000400784170026039c007800100260eac30d8017003201fc1cf821b0202007e1838d228033005c00080130715005e007800100260eac30e861b082e022c4748027050604f410c824f15aa07ec19a919717c9004e000827f0496003c0008397075a009a008c097049607640a2400f88be0002003c1231ebe018c77a400180563f7c0088017003e0064003800f000201840328ee100a6045c745809918a628444a88e911fd60c8464180c31d2d003e0038019003e003c0158fdf002611bc2388ee1003a014c508828912a2015435580d10642037415784ad2321004e0038011002618bc05580251fd5004e00c801f0122005c008802b1fbe05840be8feb0aa61b24629832d0f120d7c41940078032007c00b801100563f7c0118ee1085601942388029005a004c0038596805b38d4097839d1c5602ac7f54029802e00640158fdf00463b842388065002204fc3a4816102fa02e47f540079dc211c4032842b0026001c0b0817d11423fac25880ab1aca024a011c01f002e003c0158fdf00aa314c50882891fd60c642b1850d159a04a200cc02300320044318801f00563f7c525802d1dc207e423881e7008220ec017802900563f7c238801f001e38ac08e8189065a33ca014c02b1fbe006401180110c62292c0168ee108e2007c0fc81e7008200a4017c83b1d16330c6f1402d802218c452580230032007c00b802b1fbe314c1448feb012e158c020883b1841008e00c80110c62007c0158fdf00c201947708a4b0512025c0208e8b1d2619cc6f140198032004200fc01700460044018801f1fd600ac7ef80ab036e00ba011c023002200c400c802b1fbe005c00880310c62007c7f58a4b107601340164031808a005a011c02b0195007e00f80110046006400880230c62292c007800100561d640d88fdf002e158c018876b0d8e44b42338073143500c6097807b1e99009600b802b1fbe0ed401c40238046005c008802b1fbe01c401280310a120ed4317803981f20c247704031802e00ac7ef8053005b20ac77040258e9218bc09f8e350a1602c2011c025003e004c7cb801115d6006441d401f802200ac7ef804300ce07145758070803302a402840118022005e0078fe08023008c00b802b1fbe006400881c507ee1ada00cc02b1fbe3cdc2b2850d030500460118fe7002200b40188a4b00723d3473a8019003d00e6525802b1fbe00e42b081548073292c7f88e8b0056037c7ef403180563f7c30f862d005e159407f8ff11c561f64018402f81d23d32016c01100463f9c0158fdf005a18b40178f4d011e3d4a017c02500563f7c2b281a9107600541318ff112a21f64770402d804a0044525883b0085007e03b8f4c8023008c0158fdf076a18cc00f802d002206147aa81b5152e3d648b18fea805b18cc525802b005a3f7a00fc6331496008c0158fdf003e00b60d68e74803f0ed4319802300563f7c01681851eaa382c22580f9003d00b63198a4b0046003c0158fdf005a3b8408b8e3101aa112c2868104805b18cc01581a31fbd008e017802d002200e400b80490c66003c0158fdf073609840f3804b015a3b844cd802280970bbc718402d80720ed400b802f009218cc0158fdf00c2012c77084710fc605840da87e51fd600b48b19014809700ac7ef806118a60b047f5404980563f7c030842b1336314c70c8feb00220b0201cc02b1fbe00bc03080e1005e00ac7ef806100d201640158fdf1fe2) (ReplayFast.packedGroup 5 0x346f240178002002403c80531d4610bc754400f8016001c4a88a11069225b4000800f000638ec815902d00a63a74134902f021606bc8184007802e006400380eb1de9001e050801901d6001c0068b688033002c00d8ef70032035c74f40198016010c031800d1ec1005e005801b02a2027c77b401580123a02008c00b0002000c1f98011002e09cc2158fbb051201544a8804f08de1aac15f800b0d62094400a800302de3f1a00bc0b507e6000410480152152200485083e7007a04840f4401187e600540c380010022082426583f3002a02940598803056e00f409680f680230004001842b12da0fcc00880ff017e0004001842b0512143402b803280230004001842b12da3e9a007c00b001e000c4b6809b1c7a3ea48158053022e01e457c8e9f203e00fc030816b002211bc038805512a22844144832101b9004600580a5113e04dc46c87e5101606e428780852105003e001896d002e004400c801d1c923ed46ca8d9300a600d4007401d8006045c64d8c971c3e0174007c0a50386003a00cc011002e000c00c801d022e07447d2401d8006386c03c8e468033002c2858563073a11bc25c805514220a2435788cf06321eac046401192da005c00c8053003a000c07f8010803b000c70f80791caa05b4008401992da005c00c8e3b0006386c03c801c8033006400b401d9906002475440198a16007403780a5105a1fc487f8ca6802f25b400b8117204e014c81980091d4d005e4b68e53000638940028e4d00360542007c50b21fe234c61e83e921d612e429884890b8a16645fd400b803e1b3c00c8001002e003c20c8003077201bc09386bf00e2002c08c8115001a39a46908de480170004001800f0832006403786bf00e2007c3678127002e002c00283b91de6348471c401f8032005c00784190002000c1dc801f00ca019c03080710046003475340238a2a000416e81c3016a066c0a0817521521eac135813521ca18dc635401f8086006600b801b0772006407c80131de6003c0d081270a2a1b3c81340198002001400080030ea1005e00b81d70001005e1dd8001000610ac1dc80f9002e15740078e1b00fa3a0200bc001000610ac1dc80f90776003c20c800d00e2019c70d87511f5a0fcc15d400f8002000c00b82730002001400b8001016a01bc850800f00324084105864515f203bc1214019801e005c4b68001003600641068f6302ae020a007c0a5113e005c0a98001008e000c31b8075001e1b3c52d81130ade007c00d846507d6008c08881591a6232743608c79088646f435583cd04d6132c06688a5040612643384023802e02ec007401f8226154c00080472052)) (q (ReplayFast.packedGroup 2 0x1e400190291eba158c00685711d35001e000800500060a1400040038022000400180070856386c4b68053002a3e9a003c00b000e254450883490512000400d80550006029403788bb0c8a003c0048e3d206e014c74f80dd08fe40e2004c00b0002001c00d806f0c8a003c4b680550006002407f8021002e) (ReplayFast.packedGroup 1 0x50012000c000800700f2004c01b9028800b0004002800b0006407a004c00b0026000c80f80130006408c00480eb203900260098001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43918 : (runProg 6 (evenMask 217) (s43918,get4 s43918 0) p43918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4485 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6511 := (m.poolC false [24, 51] [63] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6521 := (m.poolC false [24, 57] [15] 0 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6523 := (m.poolC false [24, 57] [63] 0 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 53] [63] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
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
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h11 h25 h35 h50 h51 h57 h66 h69 h74 h75 h85 h89 h99 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s43918 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3352,Z7611,(R u1 Z4 1)⟩,⟨(R Z988 u81 81),Z4533,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1857,Z5681,Z1857,Z1857⟩,⟨(R u112 Z2476 112),Z6741,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z267,Z3564,Z7822,Z267⟩,⟨(R u85 Z1186 85),Z4848,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u119 Z2019 119),Z5951,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2742,(R (R Z6948 u25 25) u89 89),Z2742,Z2742⟩⟩,⟨⟨(R u74 Z488 74),Z3799,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u32 Z1432 32),Z5122,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2189,(R Z6151 u118 118),Z2189,Z2189⟩,⟨Z2994,(R (R Z7127 u25 25) u89 89),Z2994,Z2994⟩⟩,⟨⟨(R u74 Z702 74),Z4025,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1607 96),Z5287,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2336,(R (R Z6521 u25 25) u89 89),Z2336,Z2336⟩,⟨(R Z3152 u117 117),Z7472,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3395,(R (R Z7691 u25 25) u89 89),(R u65 Z126 65)⟩,⟨Z1021,Z4613,Z1021,Z1021⟩,⟨Z1879,Z5720,Z1879,Z1879⟩,⟨(R u113 Z2512 113),Z6799,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z304,Z3641,Z304,Z304⟩,⟨(R u32 Z1221 32),Z4921,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2065 112),Z6008,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u119 Z2831 119),(R (R Z6986 u25 25) u89 89),(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨(R u11 Z522 11),Z3847,(R u11 Z522 11),(R u11 Z522 11)⟩,⟨(R u85 Z1500 85),Z5164,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R (R Z2239 u75 75) u99 99),Z6328,(R (R Z2239 u75 75) u99 99),(R (R Z2239 u75 75) u99 99)⟩,⟨Z3035,Z7155,Z3035,Z3035⟩⟩,⟨⟨Z748,Z4136,Z748,Z748⟩,⟨(R u96 Z1649 96),Z5368,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2359 48),Z6560,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3190,Z7498,Z3190,Z3190⟩⟩⟩,⟨⟨⟨Z173,Z3447,(R (R (R Z7718 u25 25) u89 89) u118 118),Z173⟩,⟨Z1040,Z4705,Z1040,Z1040⟩,⟨(R (R Z1923 u69 69) u117 117),Z5784,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u113 Z2616 113),(R (R (R Z6834 u25 25) u89 89) u118 118),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z335,Z3675,Z335,Z335⟩,⟨(R (R Z1330 u10 10) u25 25),Z5001,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨Z2130,Z6064,Z2130,Z2130⟩,⟨(R u119 Z2872 119),Z7075,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨Z622,Z3868,Z622,Z622⟩,⟨(R u32 Z1533 32),Z5216,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2274 112),Z6396,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3074,Z7405,Z3074,Z3074⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4225,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1727,Z5448,Z1727,Z1727⟩,⟨Z2401,Z6646,Z2401,Z2401⟩,⟨(R u119 Z3254 119),Z7544,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3496,(R Z7754 u118 118),(R u1 Z201 1)⟩,⟨(R u85 Z1126 85),Z4762,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1963,Z5852,Z1963,Z1963⟩,⟨Z2671,(R Z6877 u118 118),Z2671,Z2671⟩⟩,⟨⟨Z380,Z3756,Z380,Z380⟩,⟨Z1404,Z5065,Z1404,Z1404⟩,⟨Z2164,Z6120,Z2164,Z2164⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7096 u25 25) u89 89),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z657,Z3886,Z657,Z657⟩,⟨(R u32 Z1575 32),Z5260,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2311,Z6446,Z2311,Z2311⟩,⟨Z3115,(R (R Z7437 u25 25) u89 89),Z3115,Z3115⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4389,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u51 51),Z5558,(R (R u35 (R Z1786 u33 33) 35) u51 51),(R (R u35 (R Z1786 u33 33) 35) u51 51)⟩,⟨(R u112 Z2434 112),Z6717,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3320,(R (R Z7581 u25 25) u89 89),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3373,Z7617,(R u65 Z25 65)⟩,⟨Z992,Z4553,Z992,Z992⟩,⟨Z1863,Z5694,Z1863,Z1863⟩,⟨(R u112 Z2480 112),Z6779,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z287,Z3614,Z7832,Z287⟩,⟨(R u119 (R u85 Z1190 85) 119),Z4875,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R u48 Z2035 48),Z5960,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2749,(R (R Z6960 u25 25) u89 89),Z2749,Z2749⟩⟩,⟨⟨(R u74 Z495 74),Z3813,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u96 Z1446 96),Z5137,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u35 Z2200 35),Z6164,(R u35 Z2200 35),(R u35 Z2200 35)⟩,⟨Z2998,(R Z7132 u118 118),Z2998,Z2998⟩⟩,⟨⟨Z707,Z4044,Z707,Z707⟩,⟨(R u32 Z1628 32),Z5303,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2340,(R (R Z6526 u25 25) u89 89),Z2340,Z2340⟩,⟨(R Z3157 u117 117),Z7477,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩⟩,⟨⟨⟨Z154,Z3427,(R (R Z7696 u25 25) u89 89),Z154⟩,⟨Z1025,Z4629,Z1025,Z1025⟩,⟨Z1886,Z5743,Z1886,Z1886⟩,⟨(R u113 Z2550 113),(R (R Z6807 u25 25) u89 89),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z314,Z3647,Z314,Z314⟩,⟨(R u96 Z1236 96),Z4928,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2073 112),Z6022,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u119 (R Z2835 u117 117) 119),(R (R Z6991 u25 25) u89 89),(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨(R u11 (R Z537 u3 3) 11),Z3855,(R u11 (R Z537 u3 3) 11),(R u11 (R Z537 u3 3) 11)⟩,⟨(R u85 Z1507 85),Z5183,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2243 48),Z6350,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3044,Z7161,Z3044,Z3044⟩⟩,⟨⟨(R Z772 u75 75),Z4161,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u96 Z1653 96),Z5381,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2363 48),Z6602,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R Z3210 u118 118),(R (R Z7515 u25 25) u89 89),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩,⟨⟨⟨Z177,Z3454,(R (R (R Z7724 u25 25) u89 89) u118 118),Z177⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z4720,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1931,Z5790,Z1931,Z1931⟩,⟨Z2647,Z6840,Z2647,Z2647⟩⟩,⟨⟨Z345,Z3684,Z345,Z345⟩,⟨(R u74 Z1349 74),Z5028,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2135,Z6078,Z2135,Z2135⟩,⟨(R u113 Z2924 113),Z7080,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z632,Z3874,Z632,Z632⟩,⟨(R u96 Z1547 96),Z5230,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2281 112),(R (R Z6407 u25 25) u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3080,Z7410,Z3080,Z3080⟩⟩,⟨⟨Z894,Z4236,Z894,Z894⟩,⟨(R (R Z1735 u33 33) u50 50),Z5485,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2405 48),Z6664,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3264,Z7549,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z247,Z3505,Z7797,Z247⟩,⟨(R Z1147 u118 118),Z4773,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R Z1974 u118 118),Z5860,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2675,(R (R Z6890 u25 25) u89 89),Z2675,Z2675⟩⟩,⟨⟨Z386,Z3761,Z386,Z386⟩,⟨(R (R Z1410 u75 75) u89 89),Z5069,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨(R u74 Z2169 74),(R (R Z6128 u25 25) u89 89),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2978,Z7101,Z2978,Z2978⟩⟩,⟨⟨(R Z666 u69 69),Z3938,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u32 Z1579 32),Z5264,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2315,(R (R Z6502 u25 25) u89 89),Z2315,Z2315⟩,⟨(R Z3127 u57 57),(R (R Z7442 u25 25) u89 89),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4437,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51),Z5603,(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51)⟩,⟨Z2453,Z6723,Z2453,Z2453⟩,⟨Z3324,(R (R Z7586 u25 25) u89 89),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3382,Z7622,(R u1 Z36 1)⟩,⟨Z1005,Z4577,Z1005,Z1005⟩,⟨(R Z1867 u99 99),Z5699,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u112 Z2484 112),Z6786,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z3618,Z7840,(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1206 32),Z4900,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2044 48),Z5980,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2756 u50 50),Z6965,(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨(R u74 Z504 74),Z3823,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1456 96),Z5143,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u35 Z2206 35),Z6300,(R u35 Z2206 35),(R u35 Z2206 35)⟩,⟨Z3009,Z7145,Z3009,Z3009⟩⟩,⟨⟨Z724,Z4089,Z724,Z724⟩,⟨(R u32 Z1636 32),Z5309,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2344,(R (R Z6532 u25 25) u89 89),Z2344,Z2344⟩,⟨Z3165,(R Z7482 u118 118),Z3165,Z3165⟩⟩⟩,⟨⟨⟨Z158,Z3433,(R (R Z7709 u25 25) u89 89),Z158⟩,⟨Z1030,Z4653,Z1030,Z1030⟩,⟨(R Z1893 u33 33),Z5747,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u113 Z2557 113),(R Z6813 u118 118),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z321 u3 3),Z3660,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u96 Z1244 96),Z4942,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2084,Z6042,Z2084,Z2084⟩,⟨Z2840,Z7015,Z2840,Z2840⟩⟩,⟨⟨(R u74 Z605 74),Z3859,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1519,Z5189,Z1519,Z1519⟩,⟨(R u48 Z2253 48),Z6362,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3048,Z7170,Z3048,Z3048⟩⟩,⟨⟨Z777,Z4192,Z777,Z777⟩,⟨(R u96 Z1657 96),Z5394,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2377 112),Z6618,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R Z3233 u55 55),(R (R Z7520 u25 25) u89 89),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩⟩,⟨⟨⟨Z187,Z3460,(R (R Z7731 u25 25) u89 89),Z187⟩,⟨Z1095,Z4733,Z1095,Z1095⟩,⟨Z1943,Z5815,Z1943,Z1943⟩,⟨(R (R Z2652 u50 50) u51 51),Z6857,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R Z349 u69 69),Z3703,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R Z1355 u89 89),Z5056,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2141,Z6092,Z2141,Z2141⟩,⟨(R u113 Z2936 113),Z7085,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z639 u9 9),Z3878,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1557 96),Z5248,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2292,Z6420,Z2292,Z2292⟩,⟨Z3099,Z7416,Z3099,Z3099⟩⟩,⟨⟨(R Z907 u50 50),Z4296,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨Z1750,Z5507,Z1750,Z1750⟩,⟨(R u48 Z2410 48),(R Z6680 u118 118),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7555,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z257,Z3514,Z7805,Z257⟩,⟨(R (R Z1172 u21 21) u55 55),Z4779,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R u35 Z1990 35),Z5869,(R u35 Z1990 35),(R u35 Z1990 35)⟩,⟨Z2679,Z6895,Z2679,Z2679⟩⟩,⟨⟨Z400,Z3765,Z400,Z400⟩,⟨(R u32 Z1414 32),Z5077,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2176,Z6138,Z2176,Z2176⟩,⟨Z2985,Z7106,Z2985,Z2985⟩⟩,⟨⟨Z671,Z3981,Z671,Z671⟩,⟨(R u96 Z1599 96),Z5269,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2327,(R (R Z6506 u25 25) u89 89),Z2327,Z2327⟩,⟨Z3132,(R Z7448 u118 118),Z3132,Z3132⟩⟩,⟨⟨Z969,Z4481,Z969,Z969⟩,⟨(R u35 Z1821 35),Z5657,(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R u48 Z2462 48),Z6728,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3328,(R Z7592 u118 118),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3390,Z7630,(R u1 Z42 1)⟩,⟨Z1016,Z4597,Z1016,Z1016⟩,⟨Z1871,Z5706,Z1871,Z1871⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z6793,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨(R Z299 u66 66),Z3633,Z7852,(R Z299 u66 66)⟩,⟨(R u32 Z1215 32),Z4910,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2050 48),Z5998,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u119 Z2821 119),Z6970,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z3830,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨Z1466,Z5147,Z1466,Z1466⟩,⟨Z2227,Z6318,Z2227,Z2227⟩,⟨(R (R Z3023 u51 51) u57 57),Z7150,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z739,Z4121,Z739,Z739⟩,⟨(R u96 Z1645 96),Z5359,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2349 48),Z6548,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3180,Z7491,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3439,(R (R (R Z7713 u25 25) u89 89) u118 118),(R Z162 u3 3)⟩,⟨Z1036,Z4677,Z1036,Z1036⟩,⟨Z1899,Z5760,Z1899,Z1899⟩,⟨(R u113 Z2603 113),(R (R Z6829 u25 25) u89 89),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z331,Z3666,Z331,Z331⟩,⟨Z1322,Z4957,Z1322,Z1322⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6052,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R Z2862 u55 55),Z7068,(R Z2862 u55 55),(R Z2862 u55 55)⟩⟩,⟨⟨(R Z616 u75 75),Z3863,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1523 32),Z5202,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2260 48),Z6380,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3052,(R (R Z7400 u25 25) u89 89),Z3052,Z3052⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4212,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5414,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2387 112),Z6626,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u119 Z3248 119),Z7529,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3489,Z7747,(R Z191 u66 66)⟩,⟨(R Z1116 u21 21),Z4745,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1954,Z5837,Z1954,Z1954⟩,⟨Z2665,Z6868,Z2665,Z2665⟩⟩,⟨⟨Z354,Z3710,Z354,Z354⟩,⟨(R u11 Z1377 11),Z5060,(R u11 Z1377 11),(R u11 Z1377 11)⟩,⟨Z2153,Z6116,Z2153,Z2153⟩,⟨Z2959,(R Z7090 u118 118),Z2959,Z2959⟩⟩,⟨⟨Z647,Z3882,Z647,Z647⟩,⟨(R u96 Z1561 96),Z5255,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2305,(R Z6430 u118 118),Z2305,Z2305⟩,⟨Z3105,Z7421,Z3105,Z3105⟩⟩,⟨⟨Z927,Z4352,Z927,Z927⟩,⟨(R Z1761 u66 66),Z5540,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u112 Z2430 112),(R Z6688 u118 118),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7564,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z261,Z3534,Z7815,Z261⟩,⟨(R u119 (R u85 Z1178 85) 119),Z4839,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨Z2007,Z5883,Z2007,Z2007⟩,⟨(R u49 Z2698 49),Z6936,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3773,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u32 Z1425 32),Z5097,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u74 Z2180 74),Z6146,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z2990,(R (R Z7122 u25 25) u89 89),Z2990,Z2990⟩⟩,⟨⟨(R Z693 u10 10),Z4001,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u96 Z1603 96),Z5280,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2332,(R (R Z6511 u25 25) u89 89),Z2332,Z2332⟩,⟨Z3143,Z7465,Z3143,Z3143⟩⟩,⟨⟨(R Z983 u81 81),Z4496,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u35 Z1828 35),Z5669,(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨(R u112 Z2472 112),Z6734,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3337,Z7606,Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3357,Z7612,(R u1 Z6 1)⟩,⟨Z989,Z4536,Z989,Z989⟩,⟨Z1858,Z5684,Z1858,Z1858⟩,⟨(R u112 Z2477 112),Z6742,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z269,Z3566,(R Z7826 u118 118),Z269⟩,⟨(R u119 (R u85 Z1187 85) 119),Z4854,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R Z2025 u99 99),Z5954,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨Z2743,Z6949,Z2743,Z2743⟩⟩,⟨⟨(R u74 Z489 74),Z3800,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u96 Z1440 96),Z5127,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u35 Z2191 35),Z6158,(R u35 Z2191 35),(R u35 Z2191 35)⟩,⟨Z2995,Z7129,Z2995,Z2995⟩⟩,⟨⟨(R u74 Z703 74),Z4033,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1608 96),Z5293,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2337,(R (R Z6522 u25 25) u89 89),Z2337,Z2337⟩,⟨(R Z3153 u117 117),Z7473,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩⟩,⟨⟨⟨(R (R Z139 u75 75) u99 99),Z3397,(R (R (R Z7692 u25 25) u89 89) u118 118),(R (R Z139 u75 75) u99 99)⟩,⟨Z1022,Z4617,Z1022,Z1022⟩,⟨Z1880,Z5727,Z1880,Z1880⟩,⟨(R u113 Z2513 113),Z6800,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z308,Z3642,Z308,Z308⟩,⟨(R u96 Z1229 96),Z4925,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2067 112),(R Z6010 u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u119 Z2832 119),(R (R (R Z6987 u25 25) u89 89) u118 118),(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨(R u11 Z531 11),Z3848,(R u11 Z531 11),(R u11 Z531 11)⟩,⟨(R u85 Z1501 85),Z5167,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R (R Z2240 u75 75) u99 99),(R Z6330 u118 118),(R (R Z2240 u75 75) u99 99),(R (R Z2240 u75 75) u99 99)⟩,⟨Z3037,Z7156,Z3037,Z3037⟩⟩,⟨⟨Z764,Z4144,Z764,Z764⟩,⟨(R u96 Z1650 96),Z5369,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2360 48),Z6562,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R Z3206 u118 118),Z7499,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩⟩,⟨⟨⟨Z174,Z3449,(R (R Z7720 u25 25) u89 89),Z174⟩,⟨Z1041,Z4713,Z1041,Z1041⟩,⟨Z1924,Z5785,Z1924,Z1924⟩,⟨Z2628,(R (R Z6836 u25 25) u89 89),Z2628,Z2628⟩⟩,⟨⟨Z336,Z3679,Z336,Z336⟩,⟨(R Z1333 u10 10),Z5007,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2131,Z6070,Z2131,Z2131⟩,⟨(R u119 Z2873 119),Z7076,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨Z626,Z3869,Z626,Z626⟩,⟨(R u32 Z1534 32),Z5217,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2275 112),Z6398,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3075,(R Z7406 u118 118),Z3075,Z3075⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4229,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1730,Z5453,Z1730,Z1730⟩,⟨(R u48 Z2402 48),Z6648,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u119 Z3255 119),Z7545,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3498,Z7758,(R u1 Z205 1)⟩,⟨(R u85 Z1127 85),Z4763,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R Z1971 u118 118),Z5855,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2672,Z6886,Z2672,Z2672⟩⟩,⟨⟨Z382,Z3758,Z382,Z382⟩,⟨(R (R Z1407 u75 75) u89 89),Z5066,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R u74 Z2166 74),(R (R Z6125 u25 25) u89 89),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7097,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z660,Z3894,Z660,Z660⟩,⟨(R u32 Z1576 32),Z5261,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2312,(R (R Z6494 u25 25) u89 89),Z2312,Z2312⟩,⟨Z3119,(R (R Z7438 u25 25) u89 89),Z3119,Z3119⟩⟩,⟨⟨Z936,Z4397,Z936,Z936⟩,⟨(R u35 (R (R Z1787 u3 3) u33 33) 35),Z5583,(R u35 (R (R Z1787 u3 3) u33 33) 35),(R u35 (R (R Z1787 u3 3) u33 33) 35)⟩,⟨(R u112 Z2435 112),Z6718,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3321,(R (R Z7582 u25 25) u89 89),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3375,(R Z7618 u118 118),(R u65 Z27 65)⟩,⟨Z993,Z4557,Z993,Z993⟩,⟨Z1864,Z5695,Z1864,Z1864⟩,⟨(R u112 Z2481 112),Z6780,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z288,Z3615,(R Z7834 u118 118),Z288⟩,⟨Z1191,Z4877,Z1191,Z1191⟩,⟨(R u48 Z2038 48),Z5970,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2750,Z6961,Z2750,Z2750⟩⟩,⟨⟨(R u74 Z497 74),Z3814,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1450 96),Z5138,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u35 Z2203 35),Z6166,(R u35 Z2203 35),(R u35 Z2203 35)⟩,⟨Z2999,Z7134,Z2999,Z2999⟩⟩,⟨⟨(R u74 Z714 74),Z4045,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1629 32),Z5304,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2341,(R (R Z6528 u25 25) u89 89),Z2341,Z2341⟩,⟨Z3158,Z7478,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z155,Z3428,(R (R Z7705 u25 25) u89 89),Z155⟩,⟨Z1027,Z4633,Z1027,Z1027⟩,⟨Z1887,Z5744,Z1887,Z1887⟩,⟨(R u113 Z2551 113),Z6808,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z315,Z3649,Z315,Z315⟩,⟨(R u96 Z1238 96),Z4929,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2074 112),Z6026,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u119 (R Z2836 u117 117) 119),Z6993,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨(R u11 (R (R Z538 u3 3) u9 9) 11),Z3856,(R u11 (R (R Z538 u3 3) u9 9) 11),(R u11 (R (R Z538 u3 3) u9 9) 11)⟩,⟨Z1508,Z5184,Z1508,Z1508⟩,⟨(R u48 Z2247 48),(R (R Z6357 u25 25) u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3045,(R Z7164 u118 118),Z3045,Z3045⟩⟩,⟨⟨(R Z773 u75 75),Z4172,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u96 Z1654 96),Z5389,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2364 48),Z6606,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3211,(R (R Z7516 u25 25) u89 89),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z184,Z3455,(R (R (R Z7725 u25 25) u89 89) u118 118),Z184⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4721,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1934,Z5801,Z1934,Z1934⟩,⟨Z2648,Z6841,Z2648,Z2648⟩⟩,⟨⟨Z346,Z3697,Z346,Z346⟩,⟨(R u74 Z1350 74),Z5030,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2136,Z6080,Z2136,Z2136⟩,⟨(R u113 Z2927 113),Z7081,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z633,Z3875,Z633,Z633⟩,⟨(R u96 Z1548 96),Z5236,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2285 112),(R (R Z6408 u25 25) u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3086,(R (R Z7412 u25 25) u89 89),Z3086,Z3086⟩⟩,⟨⟨Z897,Z4277,Z897,Z897⟩,⟨(R (R Z1736 u33 33) u50 50),Z5488,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2407 48),Z6668,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7550,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z249,Z3506,(R Z7798 u118 118),Z249⟩,⟨Z1148,Z4775,Z1148,Z1148⟩,⟨(R Z1975 u118 118),Z5862,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2676,Z6891,Z2676,Z2676⟩⟩,⟨⟨Z391,Z3762,Z391,Z391⟩,⟨(R Z1411 u75 75),Z5070,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2170,Z6130,Z2170,Z2170⟩,⟨Z2979,(R Z7102 u118 118),Z2979,Z2979⟩⟩,⟨⟨(R Z668 u69 69),Z3942,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1580 32),Z5265,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2317,(R (R Z6503 u25 25) u89 89),Z2317,Z2317⟩,⟨(R Z3128 u57 57),(R (R Z7443 u25 25) u89 89),(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4452,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1818,Z5624,Z1818,Z1818⟩,⟨(R u48 Z2457 48),Z6724,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3325,(R (R Z7587 u25 25) u89 89),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3384,(R Z7624 u118 118),(R u1 Z38 1)⟩,⟨Z1010,Z4581,Z1010,Z1010⟩,⟨(R Z1868 u99 99),Z5702,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u112 Z2485 112),Z6787,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z3619,Z7841,(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1209 32),Z4903,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2045 48),(R (R Z5986 u25 25) u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2757 u50 50),(R Z6966 u118 118),(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z3827,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u96 Z1457 96),Z5144,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u35 (R u11 Z2207 11) 35),(R (R Z6306 u25 25) u89 89),(R u35 (R u11 Z2207 11) 35),(R u35 (R u11 Z2207 11) 35)⟩,⟨Z3018,Z7146,Z3018,Z3018⟩⟩,⟨⟨(R u11 Z735 11),Z4100,(R u11 Z735 11),(R u11 Z735 11)⟩,⟨(R u32 Z1642 32),Z5312,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2345,Z6537,Z2345,Z2345⟩,⟨Z3166,Z7487,Z3166,Z3166⟩⟩⟩,⟨⟨⟨Z159,Z3434,(R (R Z7710 u25 25) u89 89),Z159⟩,⟨Z1031,Z4661,Z1031,Z1031⟩,⟨(R Z1894 u33 33),Z5749,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R u113 Z2558 113),Z6815,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z322 u3 3),Z3661,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u96 Z1245 96),Z4943,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6046,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2852,(R Z7028 u118 118),Z2852,Z2852⟩⟩,⟨⟨(R u74 Z606 74),Z3860,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1520 32),Z5192,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2254 48),Z6370,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3049,Z7171,Z3049,Z3049⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4197,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1658 96),Z5395,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2378 112),Z6620,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3234,(R (R Z7521 u25 25) u89 89),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3465,(R (R Z7732 u25 25) u89 89),(R Z188 u66 66)⟩,⟨Z1108,Z4734,Z1108,Z1108⟩,⟨Z1948,Z5816,Z1948,Z1948⟩,⟨Z2660,Z6861,Z2660,Z2660⟩⟩,⟨⟨(R Z350 u69 69),Z3704,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1360,Z5057,Z1360,Z1360⟩,⟨Z2142,Z6094,Z2142,Z2142⟩,⟨(R Z2942 u89 89),Z7087,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨(R Z640 u9 9),Z3879,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1558 96),Z5250,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2295,Z6422,Z2295,Z2295⟩,⟨Z3101,Z7417,Z3101,Z3101⟩⟩,⟨⟨(R Z908 u50 50),Z4333,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨Z1755,Z5508,Z1755,Z1755⟩,⟨(R u48 Z2411 48),(R Z6682 u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7556,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z258,Z3515,Z7806,Z258⟩,⟨(R Z1173 u55 55),Z4793,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u35 Z1995 35),Z5870,(R u35 Z1995 35),(R u35 Z1995 35)⟩,⟨Z2680,(R Z6896 u118 118),Z2680,Z2680⟩⟩,⟨⟨Z403,Z3767,Z403,Z403⟩,⟨(R u32 Z1418 32),Z5083,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u74 Z2177 74),Z6139,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z2987,(R (R Z7118 u25 25) u89 89),Z2987,Z2987⟩⟩,⟨⟨Z679,Z3985,Z679,Z679⟩,⟨(R u96 Z1600 96),Z5271,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2328,(R (R Z6507 u25 25) u89 89),Z2328,Z2328⟩,⟨Z3135,Z7451,Z3135,Z3135⟩⟩,⟨⟨Z971,Z4485,Z971,Z971⟩,⟨(R u35 Z1822 35),Z5658,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R u48 Z2465 48),Z6729,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3331,Z7595,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3392,Z7632,(R u1 Z45 1)⟩,⟨Z1017,Z4604,Z1017,Z1017⟩,⟨Z1873,Z5707,Z1873,Z1873⟩,⟨(R u113 Z2506 113),(R (R Z6795 u25 25) u89 89),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z300,Z3635,Z300,Z300⟩,⟨(R u32 Z1216 32),Z4912,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2058 112),Z5999,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u119 Z2822 119),(R (R Z6982 u25 25) u89 89),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3831,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1476,Z5152,Z1476,Z1476⟩,⟨(R Z2236 u99 99),Z6322,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7151,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u11 Z741 11),Z4124,(R u11 Z741 11),(R u11 Z741 11)⟩,⟨(R u96 Z1646 96),Z5360,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2350 48),(R Z6550 u118 118),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3181,Z7493,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3443,(R (R Z7715 u25 25) u89 89),(R Z164 u3 3)⟩,⟨Z1037,Z4689,Z1037,Z1037⟩,⟨(R Z1919 u69 69),Z5764,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u113 Z2605 113),(R (R Z6831 u25 25) u89 89),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z332,Z3668,Z332,Z332⟩,⟨Z1325,Z4992,Z1325,Z1325⟩,⟨Z2110,(R (R Z6058 u25 25) u89 89),Z2110,Z2110⟩,⟨(R Z2864 u55 55),Z7069,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z618,Z3864,Z618,Z618⟩,⟨(R u32 Z1530 32),Z5203,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2261 48),(R Z6382 u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3054,Z7401,Z3054,Z3054⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4213,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1712,Z5415,Z1712,Z1712⟩,⟨(R u112 Z2388 112),Z6632,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u119 Z3251 119),Z7539,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3491,(R Z7749 u118 118),(R Z193 u66 66)⟩,⟨(R Z1119 u21 21),Z4751,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1955,Z5839,Z1955,Z1955⟩,⟨Z2666,(R Z6869 u118 118),Z2666,Z2666⟩⟩,⟨⟨Z377,Z3715,Z377,Z377⟩,⟨(R u11 Z1379 11),Z5062,(R u11 Z1379 11),(R u11 Z1379 11)⟩,⟨(R Z2158 u10 10),Z6117,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z2962,Z7092,Z2962,Z2962⟩⟩,⟨⟨Z651,Z3883,Z651,Z651⟩,⟨Z1572,Z5257,Z1572,Z1572⟩,⟨Z2306,Z6440,Z2306,Z2306⟩,⟨Z3107,Z7422,Z3107,Z3107⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4353,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R Z1762 u66 66),Z5541,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u112 Z2431 112),Z6710,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3317,Z7565,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z262,Z3536,Z7817,Z262⟩,⟨(R u119 Z1181 119),Z4841,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u119 Z2013 119),Z5926,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z2736,(R Z6941 u118 118),Z2736,Z2736⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3774,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u32 Z1426 32),Z5104,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u74 Z2181 74),Z6148,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z2991,(R (R (R Z7123 u25 25) u89 89) u118 118),Z2991,Z2991⟩⟩,⟨⟨(R Z694 u10 10),Z4009,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1604 96),Z5282,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2333,(R (R Z6512 u25 25) u89 89),Z2333,Z2333⟩,⟨Z3144,Z7466,Z3144,Z3144⟩⟩,⟨⟨(R Z984 u81 81),Z4497,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1834,Z5671,Z1834,Z1834⟩,⟨(R u112 Z2473 112),Z6735,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3339,(R Z7607 u118 118),Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3359,(R Z7613 u118 118),(R u1 Z13 1)⟩,⟨Z990,Z4545,Z990,Z990⟩,⟨Z1859,Z5692,Z1859,Z1859⟩,⟨(R u112 Z2478 112),(R Z6743 u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z270,Z3589,Z7830,Z270⟩,⟨(R u85 Z1188 85),Z4862,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2030,Z5956,Z2030,Z2030⟩,⟨Z2744,Z6951,Z2744,Z2744⟩⟩,⟨⟨(R u74 Z491 74),Z3810,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u96 Z1444 96),Z5132,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u35 Z2197 35),Z6160,(R u35 Z2197 35),(R u35 Z2197 35)⟩,⟨Z2996,Z7130,Z2996,Z2996⟩⟩,⟨⟨Z705,Z4037,Z705,Z705⟩,⟨Z1624,Z5298,Z1624,Z1624⟩,⟨Z2338,(R (R Z6523 u25 25) u89 89),Z2338,Z2338⟩,⟨(R Z3155 u117 117),(R Z7474 u118 118),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩⟩,⟨⟨⟨Z141,Z3399,(R (R Z7694 u25 25) u89 89),Z141⟩,⟨Z1023,Z4620,Z1023,Z1023⟩,⟨Z1881,Z5733,Z1881,Z1881⟩,⟨(R u113 Z2518 113),Z6804,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z309,Z3644,Z309,Z309⟩,⟨(R u96 Z1232 96),Z4926,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2070 112),(R Z6012 u118 118),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u119 Z2833 119),(R (R Z6989 u25 25) u89 89),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R u11 (R (R Z534 u3 3) u9 9) 11),Z3852,(R u11 (R (R Z534 u3 3) u9 9) 11),(R u11 (R (R Z534 u3 3) u9 9) 11)⟩,⟨Z1502,Z5173,Z1502,Z1502⟩,⟨(R (R Z2241 u75 75) u99 99),Z6340,(R (R Z2241 u75 75) u99 99),(R (R Z2241 u75 75) u99 99)⟩,⟨Z3038,Z7157,Z3038,Z3038⟩⟩,⟨⟨Z765,Z4148,Z765,Z765⟩,⟨(R u96 Z1651 96),Z5370,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2361 48),Z6564,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3207,(R (R Z7512 u25 25) u89 89),Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z175,Z3451,(R (R Z7721 u25 25) u89 89),Z175⟩,⟨(R u85 Z1070 85),Z4716,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1927,Z5787,Z1927,Z1927⟩,⟨Z2645,(R (R Z6837 u25 25) u89 89),Z2645,Z2645⟩⟩,⟨⟨Z343,Z3680,Z343,Z343⟩,⟨(R u74 Z1347 74),Z5015,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2133,Z6074,Z2133,Z2133⟩,⟨(R Z2892 u118 118),(R Z7077 u118 118),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z627,Z3870,Z627,Z627⟩,⟨(R u32 Z1535 32),Z5224,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2279 112),(R (R Z6405 u25 25) u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3077,Z7408,Z3077,Z3077⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4232,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5459,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2403 48),(R Z6654 u118 118),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3256,Z7546,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3500,(R Z7761 u118 118),(R u1 Z207 1)⟩,⟨(R u85 Z1129 85),Z4769,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1972,Z5857,Z1972,Z1972⟩,⟨Z2673,Z6887,Z2673,Z2673⟩⟩,⟨⟨Z383,Z3759,Z383,Z383⟩,⟨(R Z1408 u89 89),Z5067,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2167,(R (R Z6126 u25 25) u89 89),Z2167,Z2167⟩,⟨(R (R Z2971 u50 50) u57 57),Z7099,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z663,Z3902,Z663,Z663⟩,⟨(R u32 Z1577 32),Z5262,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2313,(R (R Z6496 u25 25) u89 89),Z2313,Z2313⟩,⟨Z3121,(R (R (R Z7439 u25 25) u89 89) u118 118),Z3121,Z3121⟩⟩,⟨⟨Z941,Z4401,Z941,Z941⟩,⟨(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51),Z5586,(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51)⟩,⟨(R u112 Z2436 112),(R (R Z6720 u25 25) u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3322,(R (R (R Z7583 u25 25) u89 89) u118 118),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3378,Z7620,(R u65 Z32 65)⟩,⟨Z998,Z4561,Z998,Z998⟩,⟨(R Z1865 u99 99),Z5696,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u112 Z2482 112),(R (R Z6782 u25 25) u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z289,Z3616,(R Z7835 u118 118),Z289⟩,⟨(R u119 Z1193 119),Z4889,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u48 Z2039 48),Z5974,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2754,Z6963,Z2754,Z2754⟩⟩,⟨⟨(R u74 Z498 74),Z3816,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1451 96),Z5140,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u35 (R u11 Z2204 11) 35),Z6294,(R u35 (R u11 Z2204 11) 35),(R u35 (R u11 Z2204 11) 35)⟩,⟨Z3005,Z7135,Z3005,Z3005⟩⟩,⟨⟨(R u74 Z715 74),Z4065,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u32 Z1631 32),Z5305,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2342,(R (R Z6529 u25 25) u89 89),Z2342,Z2342⟩,⟨Z3163,(R Z7480 u118 118),Z3163,Z3163⟩⟩⟩,⟨⟨⟨Z156,Z3430,(R (R Z7706 u25 25) u89 89),Z156⟩,⟨Z1028,Z4637,Z1028,Z1028⟩,⟨Z1891,Z5745,Z1891,Z1891⟩,⟨(R u113 Z2552 113),Z6810,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z316,Z3651,Z316,Z316⟩,⟨(R u96 Z1241 96),Z4931,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2076 112),Z6030,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u119 (R Z2837 u117 117) 119),Z6994,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨Z565,Z3857,Z565,Z565⟩,⟨(R u85 Z1512 85),Z5185,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u48 Z2248 48),(R (R Z6358 u25 25) u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3046,(R Z7165 u118 118),Z3046,Z3046⟩⟩,⟨⟨Z774,Z4173,Z774,Z774⟩,⟨(R u96 Z1655 96),Z5391,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2375 112),(R Z6610 u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3224,(R (R (R Z7517 u25 25) u89 89) u118 118),Z3224,Z3224⟩⟩⟩,⟨⟨⟨Z185,Z3456,(R (R (R Z7726 u25 25) u89 89) u118 118),Z185⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z4729,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1937,Z5806,Z1937,Z1937⟩,⟨(R (R Z2649 u50 50) u51 51),Z6846,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨(R Z347 u69 69),Z3699,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u74 Z1352 74),Z5053,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2138,(R Z6084 u118 118),Z2138,Z2138⟩,⟨(R u113 Z2930 113),Z7082,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z634,Z3876,Z634,Z634⟩,⟨(R u96 Z1549 96),Z5242,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2286 112),Z6410,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3087,Z7413,Z3087,Z3087⟩⟩,⟨⟨(R Z905 u50 50),Z4281,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R (R Z1737 u33 33) u50 50),Z5496,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2408 48),Z6670,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7551,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z251,Z3510,Z7800,Z251⟩,⟨(R Z1169 u21 21),Z4776,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R Z1976 u118 118),Z5865,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2677,Z6893,Z2677,Z2677⟩⟩,⟨⟨Z392,Z3763,Z392,Z392⟩,⟨(R (R Z1412 u75 75) u89 89),Z5071,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨(R u74 Z2171 74),Z6132,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z2982,Z7104,Z2982,Z2982⟩⟩,⟨⟨(R Z669 u69 69),Z3973,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u32 Z1581 32),Z5266,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2319,(R (R Z6504 u25 25) u89 89),Z2319,Z2319⟩,⟨(R Z3130 u57 57),Z7446,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z967,Z4473,Z967,Z967⟩,⟨(R u35 Z1819 35),Z5649,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u48 Z2458 48),Z6725,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3326,Z7589,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3385,(R Z7625 u118 118),(R u1 Z39 1)⟩,⟨Z1014,Z4585,Z1014,Z1014⟩,⟨(R Z1869 u99 99),Z5704,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u112 Z2487 112),(R Z6788 u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z3620,Z7842,(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1210 32),Z4904,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2047 48),Z5992,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2759 u50 50),Z6968,(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z3828,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u96 Z1458 96),Z5145,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u35 (R u11 Z2209 11) 35),(R (R Z6308 u25 25) u89 89),(R u35 (R u11 Z2209 11) 35),(R u35 (R u11 Z2209 11) 35)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7147 u118 118),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u11 Z736 11),Z4104,(R u11 Z736 11),(R u11 Z736 11)⟩,⟨(R u96 Z1643 96),Z5353,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2346,Z6539,Z2346,Z2346⟩,⟨Z3175,Z7488,Z3175,Z3175⟩⟩⟩,⟨⟨⟨Z160,Z3436,(R (R Z7711 u25 25) u89 89),Z160⟩,⟨Z1034,Z4665,Z1034,Z1034⟩,⟨(R Z1896 u33 33),Z5752,(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨(R Z2574 u118 118),Z6816,(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨(R Z323 u3 3),Z3663,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u96 Z1247 96),Z4946,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6048,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2853,(R Z7030 u118 118),Z2853,Z2853⟩⟩,⟨⟨(R u74 Z607 74),Z3861,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u32 Z1521 32),Z5197,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2255 48),Z6374,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3050,Z7172,Z3050,Z3050⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4204,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5410,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2385 112),Z6622,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R Z3235 u55 55),Z7523,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3467,Z7741,(R Z189 u66 66)⟩,⟨Z1113,Z4739,Z1113,Z1113⟩,⟨Z1950,Z5832,Z1950,Z1950⟩,⟨Z2663,Z6862,Z2663,Z2663⟩⟩,⟨⟨(R Z352 u69 69),Z3706,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u11 Z1368 11),Z5058,(R u11 Z1368 11),(R u11 Z1368 11)⟩,⟨Z2144,Z6110,Z2144,Z2144⟩,⟨Z2946,Z7088,Z2946,Z2946⟩⟩,⟨⟨(R Z643 u9 9),Z3880,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1559 96),Z5252,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2302,Z6426,Z2302,Z2302⟩,⟨Z3103,(R Z7418 u118 118),Z3103,Z3103⟩⟩,⟨⟨Z920,Z4337,Z920,Z920⟩,⟨Z1759,Z5526,Z1759,Z1759⟩,⟨(R u112 Z2428 112),(R Z6684 u118 118),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7559 u118 118),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z259,Z3528,Z7807,Z259⟩,⟨(R u85 Z1175 85),Z4797,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z2001 u55 55),Z5871,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u49 Z2686 49),Z6933,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z404,Z3769,Z404,Z404⟩,⟨(R u32 Z1419 32),Z5087,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u74 Z2178 74),Z6140,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z2988,(R (R Z7120 u25 25) u89 89),Z2988,Z2988⟩⟩,⟨⟨Z680,Z3989,Z680,Z680⟩,⟨(R u96 Z1601 96),Z5272,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2329,(R (R Z6508 u25 25) u89 89),Z2329,Z2329⟩,⟨Z3138,Z7452,Z3138,Z3138⟩⟩,⟨⟨Z972,Z4492,Z972,Z972⟩,⟨(R u35 Z1824 35),Z5666,(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R u48 Z2466 48),Z6730,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3333,Z7596,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3393,(R (R Z7689 u25 25) u89 89),(R u65 Z115 65)⟩,⟨Z1018,Z4605,Z1018,Z1018⟩,⟨Z1874,Z5712,Z1874,Z1874⟩,⟨(R u113 Z2508 113),Z6796,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z302,Z3637,Z302,Z302⟩,⟨(R u32 Z1218 32),Z4915,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2061 112),Z6002,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u119 Z2823 119),(R (R Z6984 u25 25) u89 89),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R u11 Z518 11),Z3832,(R u11 Z518 11),(R u11 Z518 11)⟩,⟨Z1482,Z5156,Z1482,Z1482⟩,⟨(R (R Z2237 u75 75) u99 99),Z6324,(R (R Z2237 u75 75) u99 99),(R (R Z2237 u75 75) u99 99)⟩,⟨Z3031,Z7152,Z3031,Z3031⟩⟩,⟨⟨(R u11 Z742 11),Z4128,(R u11 Z742 11),(R u11 Z742 11)⟩,⟨(R u96 Z1647 96),Z5362,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2351 48),(R Z6551 u118 118),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3182,Z7494,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3445,(R (R Z7716 u25 25) u89 89),(R Z165 u3 3)⟩,⟨Z1038,Z4701,Z1038,Z1038⟩,⟨(R (R Z1920 u69 69) u117 117),Z5765,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u119 (R u113 Z2612 113) 119),(R (R Z6832 u25 25) u89 89),(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨Z333,Z3670,Z333,Z333⟩,⟨(R (R Z1328 u10 10) u25 25),Z4994,(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨Z2116,(R (R Z6060 u25 25) u89 89),Z2116,Z2116⟩,⟨(R Z2865 u55 55),(R (R Z7071 u25 25) u89 89),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z620,Z3865,Z620,Z620⟩,⟨(R u32 Z1531 32),Z5211,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2269 112),Z6392,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3055,Z7403,Z3055,Z3055⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4217,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1723,Z5416,Z1723,Z1723⟩,⟨(R u112 Z2389 112),(R Z6636 u118 118),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u119 Z3252 119),(R Z7541 u118 118),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3493,Z7752,(R u1 Z195 1)⟩,⟨(R u85 Z1122 85),Z4756,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1957,Z5842,Z1957,Z1957⟩,⟨Z2669,Z6873,Z2669,Z2669⟩⟩,⟨⟨Z378,Z3733,Z378,Z378⟩,⟨(R u11 Z1380 11),Z5063,(R u11 Z1380 11),(R u11 Z1380 11)⟩,⟨(R Z2159 u10 10),Z6118,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2965,Z7093,Z2965,Z2965⟩⟩,⟨⟨Z654,Z3884,Z654,Z654⟩,⟨(R u32 Z1573 32),Z5258,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2308,Z6442,Z2308,Z2308⟩,⟨Z3108,(R (R Z7434 u25 25) u89 89),Z3108,Z3108⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4361,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R Z1763 u66 66),Z5543,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u112 Z2432 112),Z6713,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3318,(R (R Z7578 u25 25) u89 89),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z263,Z3540,(R Z7818 u118 118),Z263⟩,⟨(R u119 Z1184 119),Z4843,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u119 Z2017 119),Z5930,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2737,Z6945,Z2737,Z2737⟩⟩,⟨⟨(R u65 Z450 65),Z3793,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1430 32),Z5110,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u74 Z2182 74),(R Z6149 u118 118),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z2992,(R (R Z7125 u25 25) u89 89),Z2992,Z2992⟩⟩,⟨⟨Z695,Z4013,Z695,Z695⟩,⟨(R u96 Z1605 96),Z5284,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2334,(R (R (R Z6514 u25 25) u89 89) u118 118),Z2334,Z2334⟩,⟨Z3147,Z7468,Z3147,Z3147⟩⟩,⟨⟨(R Z985 u81 81),Z4505,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1844,Z5674,Z1844,Z1844⟩,⟨(R u112 Z2474 112),(R (R Z6737 u25 25) u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3341,Z7609,Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33),Z3372,Z7616,(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33)⟩,⟨Z991,Z4549,Z991,Z991⟩,⟨Z1860,Z5693,Z1860,Z1860⟩,⟨(R u112 Z2479 112),Z6747,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z272,Z3613,Z7831,Z272⟩,⟨(R u119 (R u85 Z1189 85) 119),Z4865,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u48 Z2032 48),Z5958,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2748,Z6952,Z2748,Z2748⟩⟩,⟨⟨(R u74 Z492 74),Z3811,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u96 Z1445 96),Z5133,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u35 (R u11 Z2198 11) 35),Z6162,(R u35 (R u11 Z2198 11) 35),(R u35 (R u11 Z2198 11) 35)⟩,⟨Z2997,Z7131,Z2997,Z2997⟩⟩,⟨⟨Z706,Z4041,Z706,Z706⟩,⟨(R u32 Z1627 32),Z5301,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2339,(R (R Z6524 u25 25) u89 89),Z2339,Z2339⟩,⟨(R Z3156 u117 117),Z7476,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩⟩,⟨⟨⟨Z152,Z3424,(R (R Z7695 u25 25) u89 89),Z152⟩,⟨Z1024,Z4625,Z1024,Z1024⟩,⟨Z1885,Z5738,Z1885,Z1885⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),Z6805,(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩⟩,⟨⟨Z310,Z3645,Z310,Z310⟩,⟨(R u96 Z1235 96),Z4927,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2071 112),Z6020,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u119 (R Z2834 u117 117) 119),(R (R Z6990 u25 25) u89 89),(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨(R u11 (R (R Z536 u3 3) u9 9) 11),Z3854,(R u11 (R (R Z536 u3 3) u9 9) 11),(R u11 (R (R Z536 u3 3) u9 9) 11)⟩,⟨(R u85 Z1506 85),Z5178,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2242,Z6342,Z2242,Z2242⟩,⟨Z3041,(R Z7158 u118 118),Z3041,Z3041⟩⟩,⟨⟨(R Z771 u75 75),Z4153,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u96 Z1652 96),Z5374,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2362 48),Z6566,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R Z3208 u118 118),(R (R Z7514 u25 25) u89 89),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨Z176,Z3452,(R (R Z7722 u25 25) u89 89),Z176⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4717,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1930,Z5788,Z1930,Z1930⟩,⟨Z2646,(R (R Z6838 u25 25) u89 89),Z2646,Z2646⟩⟩,⟨⟨Z344,Z3683,Z344,Z344⟩,⟨Z1348,Z5020,Z1348,Z1348⟩,⟨Z2134,Z6076,Z2134,Z2134⟩,⟨(R u113 Z2921 113),Z7079,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z628,Z3871,Z628,Z628⟩,⟨(R u96 Z1546 96),Z5225,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2280 112),(R (R Z6406 u25 25) u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3078,Z7409,Z3078,Z3078⟩⟩,⟨⟨Z883,Z4233,Z883,Z883⟩,⟨(R Z1734 u33 33),Z5480,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u48 Z2404 48),(R Z6656 u118 118),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3260,(R Z7547 u118 118),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3503,(R Z7762 u118 118),(R u1 Z212 1)⟩,⟨Z1138,Z4772,Z1138,Z1138⟩,⟨(R Z1973 u118 118),Z5859,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2674,Z6888,Z2674,Z2674⟩⟩,⟨⟨Z385,Z3760,Z385,Z385⟩,⟨(R (R Z1409 u75 75) u89 89),Z5068,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2168,(R (R Z6127 u25 25) u89 89),Z2168,Z2168⟩,⟨Z2976,Z7100,Z2976,Z2976⟩⟩,⟨⟨(R Z665 u69 69),Z3906,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u32 Z1578 32),Z5263,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2314,(R (R Z6501 u25 25) u89 89),Z2314,Z2314⟩,⟨(R Z3126 u57 57),(R (R Z7441 u25 25) u89 89),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4404,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51),Z5597,(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51)⟩,⟨(R u112 Z2437 112),Z6721,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3323,(R (R Z7585 u25 25) u89 89),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z3380,Z7621,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨Z999,Z4572,Z999,Z999⟩,⟨(R Z1866 u99 99),Z5697,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u112 Z2483 112),Z6783,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z293,Z3617,(R Z7836 u118 118),Z293⟩,⟨(R u32 Z1203 32),Z4892,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2041 48),Z5978,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2755 u50 50),Z6964,(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨(R u74 Z501 74),Z3817,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1452 96),Z5141,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u11 Z2205 11),Z6298,(R u11 Z2205 11),(R u11 Z2205 11)⟩,⟨Z3006,Z7136,Z3006,Z3006⟩⟩,⟨⟨Z721,Z4085,Z721,Z721⟩,⟨(R u32 Z1633 32),Z5306,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2343,(R (R Z6530 u25 25) u89 89),Z2343,Z2343⟩,⟨Z3164,(R Z7481 u118 118),Z3164,Z3164⟩⟩⟩,⟨⟨⟨Z157,Z3432,(R (R (R Z7707 u25 25) u89 89) u118 118),Z157⟩,⟨Z1029,Z4641,Z1029,Z1029⟩,⟨(R Z1892 u33 33),Z5746,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u113 Z2556 113),Z6811,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z320,Z3656,Z320,Z320⟩,⟨(R u96 Z1242 96),Z4932,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2083,Z6032,Z2083,Z2083⟩,⟨(R u119 (R Z2839 u117 117) 119),Z7000,(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨(R Z591 u10 10),Z3858,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R Z1515 u89 89),Z5186,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2249 48),(R (R Z6359 u25 25) u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3047,(R Z7166 u118 118),Z3047,Z3047⟩⟩,⟨⟨(R Z775 u75 75),Z4181,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1656 96),Z5393,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2376 112),(R Z6612 u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R Z3232 u55 55),(R (R Z7519 u25 25) u89 89),(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩⟩,⟨⟨⟨Z186,Z3458,(R (R Z7730 u25 25) u89 89),Z186⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z4732,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1941,Z5813,Z1941,Z1941⟩,⟨(R (R Z2651 u50 50) u51 51),Z6847,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R Z348 u69 69),Z3701,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u74 Z1353 74),Z5055,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2139,Z6090,Z2139,Z2139⟩,⟨(R u113 Z2933 113),(R (R Z7084 u25 25) u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z638,Z3877,Z638,Z638⟩,⟨(R u96 Z1556 96),Z5247,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2287 112),Z6418,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3088,Z7415,Z3088,Z3088⟩⟩,⟨⟨(R Z906 u50 50),Z4285,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨Z1749,Z5505,Z1749,Z1749⟩,⟨(R u48 Z2409 48),(R Z6678 u118 118),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7554,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z256,Z3512,Z7801,Z256⟩,⟨(R (R Z1170 u21 21) u55 55),Z4778,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨Z1977,Z5868,Z1977,Z1977⟩,⟨Z2678,Z6894,Z2678,Z2678⟩⟩,⟨⟨Z398,Z3764,Z398,Z398⟩,⟨Z1413,Z5072,Z1413,Z1413⟩,⟨(R u74 Z2172 74),Z6137,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z2984,Z7105,Z2984,Z2984⟩⟩,⟨⟨(R Z670 u69 69),Z3977,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u32 Z1582 32),Z5267,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2326,(R (R Z6505 u25 25) u89 89),Z2326,Z2326⟩,⟨(R Z3131 u57 57),Z7447,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z968,Z4477,Z968,Z968⟩,⟨(R u35 Z1820 35),Z5652,(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨(R u48 Z2461 48),(R Z6726 u118 118),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3327,Z7590,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3388,(R Z7626 u118 118),(R u1 Z41 1)⟩,⟨Z1015,Z4589,Z1015,Z1015⟩,⟨Z1870,Z5705,Z1870,Z1870⟩,⟨(R u49 Z2501 49),Z6791,(R u49 Z2501 49),(R u49 Z2501 49)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z3632,(R Z7848 u118 118),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1212 32),Z4909,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2048 48),Z5997,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u119 Z2818 119),Z6969,(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z3829,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨Z1463,Z5146,Z1463,Z1463⟩,⟨Z2218,Z6310,Z2218,Z2218⟩,⟨(R (R Z3021 u51 51) u57 57),Z7149,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u11 Z737 11),Z4113,(R u11 Z737 11),(R u11 Z737 11)⟩,⟨(R u96 Z1644 96),Z5357,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2347,Z6546,Z2347,Z2347⟩,⟨Z3176,(R (R Z7490 u25 25) u89 89),Z3176,Z3176⟩⟩⟩,⟨⟨⟨Z161,Z3437,(R (R Z7712 u25 25) u89 89),Z161⟩,⟨Z1035,Z4669,Z1035,Z1035⟩,⟨(R Z1897 u33 33),Z5753,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u119 (R u113 Z2602 113) 119),Z6817,(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩⟩,⟨⟨(R Z326 u3 3),Z3665,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1307,Z4951,Z1307,Z1307⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6050,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R Z2861 u55 55),Z7035,(R Z2861 u55 55),(R Z2861 u55 55)⟩⟩,⟨⟨Z611,Z3862,Z611,Z611⟩,⟨(R u32 Z1522 32),Z5198,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2259 48),Z6378,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3051,Z7398,Z3051,Z3051⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4209,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5413,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2386 112),Z6624,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R Z3236 u55 55),Z7524,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3488,(R Z7743 u118 118),(R Z190 u66 66)⟩,⟨Z1114,Z4742,Z1114,Z1114⟩,⟨Z1951,Z5834,Z1951,Z1951⟩,⟨Z2664,Z6863,Z2664,Z2664⟩⟩,⟨⟨Z353,Z3708,Z353,Z353⟩,⟨(R u11 Z1370 11),Z5059,(R u11 Z1370 11),(R u11 Z1370 11)⟩,⟨Z2150,Z6114,Z2150,Z2150⟩,⟨Z2958,Z7089,Z2958,Z2958⟩⟩,⟨⟨(R Z644 u9 9),Z3881,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1560 96),Z5253,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2304,Z6428,Z2304,Z2304⟩,⟨Z3104,Z7420,Z3104,Z3104⟩⟩,⟨⟨Z922,Z4349,Z922,Z922⟩,⟨(R Z1760 u66 66),Z5537,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u112 Z2429 112),(R Z6686 u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7560 u118 118),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z260,Z3530,(R Z7810 u118 118),Z260⟩,⟨(R u85 Z1177 85),Z4820,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u119 Z2006 119),Z5872,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u49 Z2687 49),(R (R Z6935 u25 25) u89 89),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z405,Z3771,Z405,Z405⟩,⟨(R u32 Z1420 32),Z5096,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2179,Z6142,Z2179,Z2179⟩,⟨Z2989,(R (R Z7121 u25 25) u89 89),Z2989,Z2989⟩⟩,⟨⟨(R Z692 u10 10),Z3993,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1602 96),Z5274,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2331,(R (R Z6510 u25 25) u89 89),Z2331,Z2331⟩,⟨Z3141,Z7462,Z3141,Z3141⟩⟩,⟨⟨Z979,Z4493,Z979,Z979⟩,⟨(R u35 Z1826 35),Z5668,(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨(R u48 Z2471 48),Z6733,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3335,Z7605,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3394,(R (R Z7690 u25 25) u89 89),(R u65 Z117 65)⟩,⟨Z1019,Z4609,Z1019,Z1019⟩,⟨Z1875,Z5713,Z1875,Z1875⟩,⟨(R u113 Z2509 113),Z6798,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z303,Z3639,Z303,Z303⟩,⟨(R u32 Z1219 32),Z4916,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2064 112),Z6004,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u119 Z2830 119),(R (R Z6985 u25 25) u89 89),(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨(R u11 Z519 11),Z3842,(R u11 Z519 11),(R u11 Z519 11)⟩,⟨(R (R Z1488 u21 21) u25 25),Z5160,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨(R Z2238 u75 75),Z6326,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3032,(R Z7153 u118 118),Z3032,Z3032⟩⟩,⟨⟨(R u11 Z743 11),Z4129,(R u11 Z743 11),(R u11 Z743 11)⟩,⟨(R u96 Z1648 96),Z5363,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2352 48),(R Z6552 u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3184,(R Z7496 u118 118),Z3184,Z3184⟩⟩⟩,⟨⟨⟨Z172,Z3446,(R (R Z7717 u25 25) u89 89),Z172⟩,⟨Z1039,Z4704,Z1039,Z1039⟩,⟨(R (R Z1922 u69 69) u117 117),Z5778,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u119 (R u113 Z2614 113) 119),(R (R Z6833 u25 25) u89 89),(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨Z334,Z3672,Z334,Z334⟩,⟨(R Z1329 u25 25),Z4996,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2122,Z6062,Z2122,Z2122⟩,⟨Z2866,Z7072,Z2866,Z2866⟩⟩,⟨⟨Z621,Z3866,Z621,Z621⟩,⟨(R u32 Z1532 32),Z5213,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2273 112),Z6394,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3056,Z7404,Z3056,Z3056⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4221,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1725,Z5417,Z1725,Z1725⟩,⟨(R u112 Z2390 112),Z6644,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3253,Z7543,Z3253,Z3253⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3495,Z7753,(R u1 Z199 1)⟩,⟨(R u85 Z1124 85),Z4757,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1959,Z5849,Z1959,Z1959⟩,⟨Z2670,(R Z6875 u118 118),Z2670,Z2670⟩⟩,⟨⟨Z379,Z3741,Z379,Z379⟩,⟨Z1395,Z5064,Z1395,Z1395⟩,⟨(R Z2162 u10 10),Z6119,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7094,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z656,Z3885,Z656,Z656⟩,⟨(R u32 Z1574 32),Z5259,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2310,Z6444,Z2310,Z2310⟩,⟨Z3109,(R (R Z7436 u25 25) u89 89),Z3109,Z3109⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4365,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u35 Z1770 35),Z5548,(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u112 Z2433 112),Z6716,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3319,(R (R Z7580 u25 25) u89 89),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z265,Z3542,Z7820,Z265⟩,⟨(R u85 Z1185 85),Z4846,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2018,Z5942,Z2018,Z2018⟩,⟨Z2738,Z6946,Z2738,Z2738⟩⟩,⟨⟨(R u74 Z486 74),Z3794,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u32 Z1431 32),Z5116,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2183,(R Z6150 u118 118),Z2183,Z2183⟩,⟨Z2993,(R (R Z7126 u25 25) u89 89),Z2993,Z2993⟩⟩,⟨⟨(R Z697 u10 10),Z4017,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1606 96),Z5286,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2335,(R (R (R Z6516 u25 25) u89 89) u118 118),Z2335,Z2335⟩,⟨Z3150,(R Z7469 u118 118),Z3150,Z3150⟩⟩,⟨⟨(R Z986 u81 81),Z4512,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1856,Z5679,Z1856,Z1856⟩,⟨(R u112 Z2475 112),Z6738,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3351,Z7610,Z3351,Z3351⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43918 ok43918)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s19504 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 7453160222693544607756) (lf 548875) (lf 548875)) (node (lf 16174686383) (lf 9224317903835385970762) (lf 16174686383) (lf 16174686383)) (lf 876579) (lf 3277175)) (node (node (lf 918828891648401540) (lf 7453376396575170412558) (lf 918828891648401540) (lf 918828891648401540)) (lf 16711622837) (lf 68727329169461) (lf 819741997224189982)) (node (node (lf 12349284488) (lf 1126015363751493652) (lf 12349284488) (lf 12349284488)) (lf 14295834757) (lf 2089087) (lf 954876376337989667)) (node (node (lf 128104447402149) (lf 9224317882944665042980) (lf 128104447402149) (lf 128104447402149)) (lf 12470404365078758056002) (lf 3359023) (lf 8559928836122088685576))) (node (node (node (lf 10134610055) (lf 7453376395475658784780) (lf 10134610055) (lf 10134610055)) (node (lf 102266796671122) (lf 129756465823826) (lf 102266796671122) (lf 102266796671122)) (lf 1621361844068098088) (lf 711647908310794256)) (node (node (lf 927837190414786694) (lf 9224317870850037137422) (lf 927837190414786694) (lf 927837190414786694)) (lf 4094124061) (lf 69827109511255) (lf 774711499381112872)) (node (node (lf 1302559) (lf 9224110709665224228886) (lf 1302559) (lf 1302559)) (lf 1035941177416278150) (lf 3326211) (lf 1144031961552699427)) (node (node (lf 12483674284) (lf 9002920926362240368678) (lf 12483674284) (lf 12483674284)) (lf 16443416787) (lf 3440961) (lf 90169080578056))) (node (node (node (lf 92919001391241) (lf 115458116829196) (lf 92919001391241) (lf 92919001391241)) (node (lf 1499191) (lf 137455329034356) (lf 1499191) (lf 1499191)) (lf 68726792478765) (lf 1143993478645571600)) (node (node (lf 1728659) (lf 1107967979624251412) (lf 1728659) (lf 1728659)) (lf 16980091053) (lf 2039929) (lf 963865983540641827)) (node (node (lf 99517413499013) (lf 9076707893861119770646) (lf 99517413499013) (lf 99517413499013)) (lf 99740291233316286277107722) (lf 3490065) (lf 8043600158137004769310)) (node (node (lf 15906349229) (lf 137450094542886) (lf 15906349229) (lf 15906349229)) (lf 14430036119) (lf 3277139) (lf 9224281838754483224584))) (node (node (node (lf 15944059559947) (lf 1044913185855012878) (lf 15944059559947) (lf 15944059559947)) (lf 105015642742935) (lf 16175169768) (lf 783712101566103580)) (node (node (lf 1252047979033067543) (lf 1062958370958917652) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 17114325175) (lf 13946297033705294348346) (lf 927843783054671907)) (node (node (lf 1035927981531660455) (lf 91270471270436) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 44535523139655) (lf 3195173) (lf 747687706754334756)) (node (node (lf 12819226767) (lf 9224416980828165046342) (lf 12819226767) (lf 12819226767)) (lf 137453652033738) (lf 3309929) (lf 9224479997138087886856)))) (node (node (node (node (lf 1204359) (lf 6125057699778824273932) (lf 1204359) (lf 1204359)) (node (lf 11879653521) (lf 9224416983027188301898) (lf 11879653521) (lf 11879653521)) (lf 16577798375) (lf 3187075)) (node (node (lf 43431850270731) (lf 9076689875064563744782) (lf 43431850270731) (lf 43431850270731)) (lf 1531963) (lf 136905641320629) (lf 954849988058570782)) (node (node (lf 1270046982769180682) (lf 1099008059235991572) (lf 1270046982769180682) (lf 1270046982769180682)) (lf 14228717700) (lf 1056895) (lf 981897974504865827)) (node (node (lf 97318121808009) (lf 135250937036836) (lf 97318121808009) (lf 97318121808009)) (lf 120410953392339) (lf 3506479) (lf 9224011622776840503304))) (node (node (node (lf 13355901063) (lf 108861046964236) (lf 13355901063) (lf 13355901063)) (node (lf 133053390700690) (lf 9076897078030818508882) (lf 133053390700690) (lf 133053390700690)) (lf 136904835915977) (lf 810727102260609040)) (node (node (lf 9346855575561) (lf 129751902421006) (lf 9346855575561) (lf 9346855575561)) (lf 8389107765) (lf 1684415537923154006) (lf 918826688061136936)) (node (node (lf 104464276177038) (lf 9076545764274534137878) (lf 104464276177038) (lf 104464276177038)) (lf 57729259986953) (lf 3547567) (lf 1135026961187029027)) (node (node (lf 1523886) (lf 8707809049979369701414) (lf 1523886) (lf 1523886)) (lf 47834326425623) (lf 3260743) (lf 9224119709167897591816))) (node (node (node (lf 7379382255801213173892) (lf 129751768203276) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11437512784544570728486) (lf 68726792233005) (lf 756688304778575896)) (node (node (lf 46732801187861) (lf 11006148628) (lf 46732801187861) (lf 46732801187861)) (lf 8523341883) (lf 136905641238713) (lf 963869282075574307)) (node (node (lf 98967590576260) (lf 9002956946363166375958) (lf 98967590576260) (lf 98967590576260)) (lf 13826097355) (lf 3293461) (lf 7896161313535881281566)) (node (node (lf 103915460010125) (lf 8560199086184591867974) (lf 103915460010125) (lf 103915460010125)) (lf 5973401673) (lf 3318163) (lf 9002956938666584981512))) (node (node (node (lf 9887797112474236461066) (lf 7453160223793056235534) (lf 9887797112474236461066) (lf 9887797112474236461066)) (lf 3825655849) (lf 16846332147) (lf 927827290380328988)) (node (node (lf 7895918115861830975622) (lf 1126008766681628692) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1564861) (lf 1135045111048782010) (lf 1144016568389681187)) (node (node (lf 1384489) (lf 7453376408669798318116) (lf 1384489) (lf 1384489)) (lf 1504246261309030414) (lf 3326245) (lf 909835985037639750)) (node (node (lf 3288719401) (lf 9224434995226674561094) (lf 3288719401) (lf 3288719401)) (lf 1794263) (lf 3260781) (lf 7453124193896525578252)))) (node (node (node (node (lf 1122437) (lf 90169349013516) (lf 1122437) (lf 1122437)) (node (lf 16308953269) (lf 137452510462026) (lf 16308953269) (lf 16308953269)) (lf 16577781927) (lf 3416479)) (node (node (lf 43433863667727) (lf 111060204470286) (lf 43433863667727) (lf 43433863667727)) (lf 16845873339) (lf 136905641074869) (lf 981871586225446942)) (node (node (lf 1286173) (lf 6125057705276382412822) (lf 1286173) (lf 1286173)) (lf 1468216364308684866) (lf 3162371) (lf 1144027563506122819)) (node (node (lf 128104447385737) (lf 7453376409769309945894) (lf 128104447385737) (lf 128104447385737)) (lf 1089990970954121427) (lf 3424567) (lf 7305586267904576503816))) (node (node (node (lf 22541666230281) (lf 7748542315054057996300) (lf 22541666230281) (lf 22541666230281)) (node (lf 11363716799950966136868) (lf 9224435013918372233320) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 1117024664621465800) (lf 954842291477176336)) (node (node (lf 79724190736521) (lf 137448483930126) (lf 79724190736521) (lf 79724190736521)) (lf 12685107381) (lf 136905775440055) (lf 1116985074618228776)) (node (node (lf 270353) (lf 8560181045397803286550) (lf 270353) (lf 270353)) (lf 13490512009) (lf 3326217) (lf 1144046255204073539)) (node (node (lf 11068532865974057410596) (lf 9224317884044176670758) (lf 11068532865974057410596) (lf 11068532865974057410596)) (lf 12617969311018801217558) (lf 3244363) (lf 9002902895471056437256))) (node (node (node (lf 7379454317793767399556) (lf 137448349712396) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 16577405111) (lf 132507057627309) (lf 981868287690563608)) (node (node (lf 1243039680132513813) (lf 909818389160312852) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 4228243487) (lf 136905708339384) (lf 1144013269854748707)) (node (node (lf 1324087980348203042) (lf 9224416954439885979670) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 51132458688525) (lf 3293463) (lf 7896161328929044070458)) (node (node (lf 26941189316623) (lf 9076707920249398837318) (lf 26941189316623) (lf 26941189316623)) (lf 67626072694859) (lf 3514795) (lf 9224416946743304585224))) (node (node (node (lf 95118293082253) (lf 7748371179367729233934) (lf 95118293082253) (lf 95118293082253)) (lf 3825541145) (lf 16577880275) (lf 1116978477548199964)) (node (node (lf 7896026205551422750854) (lf 13556596756) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1548465) (lf 114852675792889672121417788) (lf 1135017065582231619)) (node (node (lf 57727112241161) (lf 9002902910864219226148) (lf 57727112241161) (lf 57727112241161)) (lf 13893165199) (lf 3309863) (lf 7453115184498247565320)) (node (node (lf 3288702993) (lf 9076897071433748742214) (lf 3288702993) (lf 3288702993)) (lf 1761487) (lf 3482023) (lf 9076437672385918910476)))) (node (node (node (node (lf 9597689991) (lf 8560036924712169029644) (lf 9597689991) (lf 9597689991)) (node (lf 12550856851) (lf 127557442535506) (lf 12550856851) (lf 12550856851)) (lf 66528037642313) (lf 3506559)) (node (node (lf 96217938927759) (lf 8560235084195285319694) (lf 96217938927759) (lf 96217938927759)) (lf 2056379) (lf 1117027414004367540) (lf 1134993975837745182)) (node (node (lf 1286284) (lf 8560027923010472411158) (lf 1286284) (lf 1286284)) (lf 127007486189767) (lf 3252619) (lf 981902372551442467)) (node (node (lf 8560118005452542083208) (lf 9224263840848648126502) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1089990970954113170) (lf 3506491) (lf 6125057697579801018376))) (node (node (node (lf 1188989885655154697) (lf 9076707888363561631756) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 16443220149) (lf 9224480049914646020200) (lf 16443220149) (lf 16443220149)) (lf 8255283307) (lf 981863889644052496)) (node (node (lf 96766755192968) (lf 891795194289242132) (lf 96766755192968) (lf 96766755192968)) (lf 12685058221) (lf 9372063017957968232630) (lf 1080958476085461027)) (node (node (lf 1315075283132653602) (lf 7748542320551616135190) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 1663051) (lf 3293453) (lf 1144052852273938467)) (node (node (lf 12684992677) (lf 129753513033766) (lf 12684992677) (lf 12684992677)) (lf 135804116164807) (lf 3490127) (lf 8560199052099731406856))) (node (node (node (lf 122891) (lf 738668406630416398) (lf 122891) (lf 122891)) (lf 16577454263) (lf 131957301805228) (lf 1134990677303123992)) (node (node (lf 47832447000599) (lf 1107976775717404692) (lf 47832447000599) (lf 47832447000599)) (lf 12819325103) (lf 69827377979483) (lf 981884780365135907)) (node (node (lf 100617059360903) (lf 137449020801046) (lf 100617059360903) (lf 100617059360903)) (lf 130305886871693) (lf 3277083) (lf 738668412871671822)) (node (node (lf 11879702695) (lf 9002956972751445442630) (lf 11879702695) (lf 11879702695)) (lf 14698569931) (lf 3260771) (lf 135249057988616))) (node (node (node (lf 112711552835717) (lf 9224110705267177717774) (lf 112711552835717) (lf 112711552835717)) (lf 12416639129) (lf 1990867) (lf 1144000075715338268)) (node (node (lf 101165338640520) (lf 1044950569250865172) (lf 101165338640520) (lf 101165338640520)) (lf 614467) (lf 1139548161054703804) (lf 1080976068271767587)) (node (node (lf 89464347790445215167578120) (lf 111061680865316) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 5436465169) (lf 3457321) (lf 5534662808028219293704)) (node (node (lf 7583703057) (lf 8707809069770579001418) (lf 7583703057) (lf 7583703057)) (lf 1695903) (lf 3342709) (lf 1098955282677137420))))) (node (node (node (node (node (lf 141841429446666) (lf 8559964867118130970636) (lf 141841429446666) (lf 141841429446666)) (node (lf 11879686313) (lf 127556905664586) (lf 11879686313) (lf 11879686313)) (lf 194620672196642) (lf 3309943)) (node (node (lf 918828892453732493) (lf 7748524301755060109326) (lf 918828892453732493) (lf 918828892453732493)) (lf 12416524441) (lf 1675407239156768820) (lf 837756396002107422)) (node (node (lf 3959676957) (lf 15570108436) (lf 3959676957) (lf 3959676957)) (lf 14295867525) (lf 1720445434923532350) (lf 954876376337989699)) (node (node (lf 101716168335497) (lf 127554355527716) (lf 101716168335497) (lf 101716168335497)) (lf 1522263958689046594) (lf 3408175) (lf 8707502788712033533960))) (node (node (node (lf 11208351879) (lf 7748524300655548481548) (lf 11208351879) (lf 11208351879)) (node (lf 133053390700724) (lf 134154512400466) (lf 133053390700724) (lf 133053390700724)) (lf 1621361843598065704) (lf 711647910458277904)) (node (node (lf 927837191354318991) (lf 8707908115977032499214) (lf 927837191354318991) (lf 927837191354318991)) (lf 8389107771) (lf 69827109511223) (lf 783718698635870248)) (node (node (lf 2080563215) (lf 7453232285785140805654) (lf 2080563215) (lf 2080563215)) (lf 1035945575462789254) (lf 3350935) (lf 1144031961552699459)) (node (node (lf 12483674284) (lf 9076707902657212792870) (lf 12483674284) (lf 12483674284)) (lf 16376307922) (lf 3473729) (lf 9076536749378697986056))) (node (node (node (lf 110512261177481) (lf 9224317869750525509644) (lf 110512261177481) (lf 110512261177481)) (node (lf 31339772698647) (lf 137455463252086) (lf 31339772698647) (lf 31339772698647)) (lf 68727060930637) (lf 702645109250031640)) (node (node (lf 29139004497941) (lf 747687700647411732) (lf 29139004497941) (lf 29139004497941)) (lf 16980091037) (lf 66528440393833) (lf 981880382318559267)) (node (node (lf 98967590600869) (lf 9224281846451064619030) (lf 98967590600869) (lf 98967590600869)) (lf 99740291233317385788735498) (lf 3178773) (lf 7896134291938117009438)) (node (node (lf 15906218125) (lf 9224471006431507546150) (lf 15906218125) (lf 15906218125)) (lf 135804116066455) (lf 3293523) (lf 8560235080896750436360))) (node (node (node (lf 24740957921293) (lf 9529622542) (lf 24740957921293) (lf 24740957921293)) (lf 9076653869361651826838) (lf 16175169712) (lf 819740897712562204)) (node (node (lf 1252047979033116695) (lf 13288128532) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 12819226783) (lf 139105067229371) (lf 954865381221548067)) (node (node (lf 1035923583082487942) (lf 9002758795676143108132) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 43435743043599) (lf 3227941) (lf 11006910500)) (node (node (lf 855780697969049742) (lf 129755660517446) (lf 855780697969049742) (lf 855780697969049742)) (lf 6241869909) (lf 3342697) (lf 6051171644292049518604)))) (node (node (node (node (lf 9798992004) (lf 7305649320498383061004) (lf 9798992004) (lf 9798992004)) (node (lf 16174686377) (lf 129755928952906) (lf 16174686377) (lf 16174686377)) (lf 15638257863) (lf 3219847)) (node (node (lf 25840603766799) (lf 9224263827654508593166) (lf 25840603766799) (lf 25840603766799)) (lf 8254906427) (lf 139104664576213) (lf 954849988058832926)) (node (node (lf 1270064574955225098) (lf 16509747220) (lf 1270064574955225098) (lf 1270064574955225098)) (lf 14228750468) (lf 1056893) (lf 1080977167783411779)) (node (node (lf 128104984289445) (lf 137449960325156) (lf 128104984289445) (lf 128104984289445)) (lf 133605092925651) (lf 3391797) (lf 891787497707831304))) (node (node (node (lf 13356032135) (lf 9002902897670079692812) (lf 13356032135) (lf 13356032135)) (node (lf 1482805) (lf 9224471030620763357266) (lf 1482805) (lf 1482805)) (lf 136904835915945) (lf 837748699420712976)) (node (node (lf 26939175854093) (lf 9076861011850404134926) (lf 26939175854093) (lf 26939175854093)) (lf 4094009373) (lf 1684412239320891446) (lf 963862685005709347)) (node (node (lf 270367) (lf 9224119716864478986262) (lf 270367) (lf 270367)) (lf 57729796874249) (lf 3178761) (lf 1144034160575987747)) (node (node (lf 1417261) (lf 115459861659686) (lf 1417261) (lf 1417261)) (lf 65426781003799) (lf 3293511) (lf 7453376393276635529224))) (node (node (node (lf 7379454313395251101828) (lf 9003074034455920082956) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11437512784544503480342) (lf 13429788193594314408012) (lf 783709902542848024)) (node (node (lf 1243022086335823893) (lf 1107975676205760532) (lf 1243022086335823893) (lf 1243022086335823893)) (lf 4228309039) (lf 136905708437736) (lf 981883680853491747)) (node (node (lf 1368103) (lf 9224317875248083648534) (lf 1368103) (lf 1368103)) (lf 14631403723) (lf 3326229) (lf 8043744273325080887326)) (node (node (lf 130304812884133) (lf 8707773038774536716358) (lf 130304812884133) (lf 130304812884133)) (lf 5973385289) (lf 3375457) (lf 9224317867551502254088))) (node (node (node (lf 9887797121270329483274) (lf 82472901722126) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 3825655833) (lf 16443662547) (lf 954848888546943004)) (node (node (lf 7896026205551489900690) (lf 945866977925742612) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 1564857) (lf 1144052310303523002) (lf 981894675969933379)) (node (node (lf 31338833174565) (lf 7748524313849688014884) (lf 31338833174565) (lf 31338833174565)) (lf 13893198023) (lf 3162407) (lf 16778215457)) (node (node (lf 3288719377) (lf 134153707094086) (lf 3288719377) (lf 3288719377)) (lf 1794255) (lf 3309933) (lf 7748272099076415275020)))) (node (node (node (node (lf 11074117765) (lf 9076536751577721241612) (lf 11074117765) (lf 11074117765)) (node (lf 12550840467) (lf 9076897073632771997770) (lf 12550840467) (lf 12550840467)) (lf 15503777959) (lf 3473789)) (node (node (lf 9961593105863934074890) (lf 9002920913168100835342) (lf 9961593105863934074890) (lf 9961593105863934074890)) (lf 16845873339) (lf 139104664330421) (lf 1080950779504255006)) (node (node (lf 1946329101) (lf 7305649325995941199894) (lf 1946329101) (lf 1946329101)) (lf 1468220762355195970) (lf 3195139) (lf 1135023662652096547)) (node (node (lf 6789194545579406164104) (lf 7748524314949199642662) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 981902380739747986) (lf 3473719) (lf 7453160220494521352200))) (node (node (node (lf 40133852274697) (lf 8707773006888699510796) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416622757) (lf 134155988795496) (lf 12416622757) (lf 12416622757)) (lf 1117024664621465768) (lf 954842291477438480)) (node (node (lf 792713258540826760) (lf 9224480000436622770190) (lf 792713258540826760) (lf 792713258540826760)) (lf 12685107373) (lf 140204310323383) (lf 918828887084204067)) (node (node (lf 303139) (lf 108861718052886) (lf 303139) (lf 303139)) (lf 128106595147913) (lf 3178765) (lf 1135043453861691427)) (node (node (lf 11068532865974057410572) (lf 8707908129171172032550) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 14430134471) (lf 3293515) (lf 9076689871766028861448))) (node (node (node (lf 1006739467) (lf 9076897039547911536652) (lf 1006739467) (lf 1006739467)) (lf 101717107859607) (lf 139104127393965) (lf 981868287690825752)) (node (node (lf 1237015) (lf 945847186716147732) (lf 1237015) (lf 1237015)) (lf 8523341871) (lf 136905574121656) (lf 900819985864613942)) (node (node (lf 100617059377319) (lf 129752439291926) (lf 100617059377319) (lf 100617059377319)) (lf 59928551710733) (lf 3326231) (lf 909801896485855240)) (node (node (lf 34637770711055) (lf 9224281872839343685702) (lf 34637770711055) (lf 34637770711055)) (lf 6107586635) (lf 3162467) (lf 129751499767816))) (node (node (node (lf 112710479126669) (lf 90169483231246) (lf 112710479126669) (lf 112710479126669)) (lf 8120639529) (lf 2023667) (lf 1134992876326117404)) (node (node (lf 1253401) (lf 1098989367538040852) (lf 1253401) (lf 1253401)) (lf 1515697) (lf 139105067245805) (lf 1144024264971190339)) (node (node (lf 57727112224777) (lf 9076689887159191650340) (lf 57727112224777) (lf 57727112224777)) (lf 113813011087502) (lf 3326247) (lf 7748263089678137262088)) (node (node (lf 7583703085) (lf 9224471024023693590598) (lf 7583703085) (lf 7583703085)) (lf 2089175) (lf 3178869) (lf 747674506507747340)))) (node (node (node (node (lf 10134560903) (lf 91268860657676) (lf 10134560903) (lf 10134560903)) (node (lf 16308986039) (lf 9003056058540317540434) (lf 16308986039) (lf 16308986039)) (lf 66528037642281) (lf 3539327)) (node (node (lf 113811198713999) (lf 8707809036785230168078) (lf 113811198713999) (lf 113811198713999)) (lf 1548349) (lf 1135041812513849524) (lf 1134993975838007326)) (node (node (lf 1540253) (lf 90170020102166) (lf 1540253) (lf 1540253)) (lf 127007083520135) (lf 3260675) (lf 1117010363385823267)) (node (node (lf 8560118009301034123400) (lf 7748542329347709157414) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1744981) (lf 3350935) (lf 7305649318299359805448))) (node (node (node (lf 1188989886728896521) (lf 9224281840953506480140) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 16443154597) (lf 135255768875116) (lf 16443154597) (lf 16443154597)) (lf 7315742795) (lf 981863889644314640)) (node (node (lf 96766755176584) (lf 909809593067159572) (lf 96766755176584) (lf 96766755176584)) (lf 12685058205) (lf 9150697582724241866934) (lf 1135001672419213347)) (node (node (lf 1315079681179164706) (lf 8560199059796312801302) (lf 1315079681179164706) (lf 1315079681179164706)) (lf 58829979639883) (lf 3326221) (lf 1144052852273938499)) (node (node (lf 11611185293) (lf 9224434977634488516646) (lf 11611185293) (lf 11611185293)) (lf 118211661586583) (lf 3162451) (lf 8707773004689676255240))) (node (node (node (lf 5033287691) (lf 747675606019375118) (lf 5033287691) (lf 5033287691)) (lf 12282290327) (lf 138554371571884) (lf 1143997876692082712)) (node (node (lf 47832447049751) (lf 1125991174495322132) (lf 47832447049751) (lf 47832447049751)) (lf 12819325087) (lf 69827377979451) (lf 1080963973643788342)) (node (node (lf 127005875364007) (lf 7453232293481722200100) (lf 127005875364007) (lf 127005875364007)) (lf 15906480269) (lf 3359007) (lf 747675612126429198)) (node (node (lf 11879702671) (lf 9224317901636362715206) (lf 11879702671) (lf 11879702671)) (lf 16846119123) (lf 3309923) (lf 137448081276936))) (node (node (node (lf 112711552966797) (lf 7453232281387094294542) (lf 112711552966797) (lf 112711552966797)) (lf 16711622839) (lf 68727597867093) (lf 756691601501478942)) (node (node (lf 10268885128) (lf 14093533204) (lf 10268885128) (lf 10268885128)) (lf 680003) (lf 139105000128700) (lf 1117004865827602467)) (node (node (lf 97318121824421) (lf 9224281854147646013476) (lf 97318121824421) (lf 97318121824421)) (lf 7583965261) (lf 3391789) (lf 6051171642093026263048)) (node (node (lf 11879702701) (lf 115462277578826) (lf 11879702701) (lf 11879702701)) (lf 2089119) (lf 3211639) (lf 6051207673089068548108))))) (node (node (node (node (node (lf 1106053) (lf 82472767504396) (lf 1106053) (lf 1106053)) (node (lf 11879686289) (lf 9003056054142271029322) (lf 11879686289) (lf 11879686289)) (lf 1990887) (lf 3342711)) (node (node (lf 918828892453707908) (lf 8560181040999756775438) (lf 918828892453707908) (lf 918828892453707908)) (lf 16711622825) (lf 1675405039931916340) (lf 927828389891694622)) (node (node (lf 6107144203) (lf 1126027458379579412) (lf 6107144203) (lf 6107144203)) (lf 14228750536) (lf 1720445434923499582) (lf 963883575726948387)) (node (node (lf 128105521160359) (lf 129753378816036) (lf 128105521160359) (lf 128105521160359)) (lf 1522266157712302146) (lf 3440943) (lf 78074452492296))) (node (node (node (lf 13355835527) (lf 8560181039900245147660) (lf 13355835527) (lf 13355835527)) (node (lf 133053122248850) (lf 135254024044626) (lf 133053122248850) (lf 133053122248850)) (lf 132506789404873) (lf 756683906732064784)) (node (node (lf 927837191354310790) (lf 127552879132686) (lf 927837191354310790) (lf 927837191354310790)) (lf 4094074925) (lf 66528440148023) (lf 819747495654899752)) (node (node (lf 4228112407) (lf 7748380190965030502422) (lf 4228112407) (lf 4228112407)) (lf 1035945575865442438) (lf 3416479) (lf 1080983764853276707)) (node (node (lf 1425580) (lf 9224281855247157641254) (lf 1425580) (lf 1425580)) (lf 1761367) (lf 3211591) (lf 7748380183268449107976))) (node (node (node (lf 110512261243017) (lf 9003056020057410568204) (lf 110512261243017) (lf 110512261243017)) (lf 65424633159703) (lf 68727060930605) (lf 711652306357305368)) (node (node (lf 46731190542357) (lf 891802890870751252) (lf 46731190542357) (lf 46731190542357)) (lf 4228341815) (lf 136905775554793) (lf 1080959575597277230)) (node (node (lf 94569275629700) (lf 8560235088593331830806) (lf 94569275629700) (lf 94569275629700)) (lf 120410416455883) (lf 3227925) (lf 9150512888952648220702)) (node (node (lf 97318390243469) (lf 9224480013630762303526) (lf 97318390243469) (lf 97318390243469)) (lf 1108003719927611542) (lf 3342675) (lf 8707809033486695284744))) (node (node (node (lf 42334217707533) (lf 1107963581577723918) (lf 42334217707533) (lf 42334217707533)) (lf 1515577) (lf 16175136944) (lf 837755296490479644)) (node (node (lf 100615582834835) (lf 1098987168514752532) (lf 100615582834835) (lf 100615582834835)) (lf 17114325167) (lf 1144052860663513274) (lf 981886979388424227)) (node (node (lf 1035927981128999046) (lf 9076545771971115532324) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 1504246261309063238) (lf 3260709) (lf 11140382753)) (node (node (lf 1450033) (lf 9003074066341757288518) (lf 1450033) (lf 1450033)) (lf 8389369941) (lf 3178861) (lf 6124958620587021942796)))) (node (node (node (node (lf 9463472261) (lf 7453223273088327909388) (lf 9463472261) (lf 9463472261)) (node (lf 16174686353) (lf 134153975529546) (lf 16174686353) (lf 16174686353)) (lf 15638257831) (lf 3244411)) (node (node (lf 43432789811215) (lf 7748542316153569624078) (lf 43432789811215) (lf 43432789811215)) (lf 1414197357364871227) (lf 139104664576181) (lf 963857187447529502)) (node (node (lf 1270064576834273290) (lf 16778215444) (lf 1270064576834273290) (lf 1270064576834273290)) (lf 1630279) (lf 1056889) (lf 1117005965339246659)) (node (node (lf 101716168319113) (lf 9224471005331995918372) (lf 101716168319113) (lf 101716168319113)) (lf 118211795902611) (lf 3359031) (lf 9126969352))) (node (node (node (lf 7305658333200028598407) (lf 9076689873965052117004) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 64324987297813) (lf 129757942218856) (lf 64324987297813) (lf 64324987297813)) (lf 132506789159081) (lf 927820693310300176)) (node (node (lf 82209907429036952849072140) (lf 134149948997646) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 8389107757) (lf 1684415537855774774) (lf 981877083783626787)) (node (node (lf 270365) (lf 7453376400973216923670) (lf 270365) (lf 270365)) (lf 12101532535098593320968) (lf 3211529) (lf 1117024657037197379)) (node (node (lf 59926403915789) (lf 9002956955159259398182) (lf 59926403915789) (lf 59926403915789)) (lf 65426780905495) (lf 3342663) (lf 8707754990291166740488))) (node (node (node (lf 7379454317793297612932) (lf 9076861010750892507148) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 12416639143) (lf 13429734148749316948012) (lf 927825091357073432)) (node (node (lf 1243039678521868309) (lf 1125990074983677972) (lf 1243039678521868309) (lf 1243039678521868309)) (lf 4228309023) (lf 1121531563521933496) (lf 1116991671687872547)) (node (node (lf 1324083581899038754) (lf 127553416003606) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 14631420107) (lf 3211543) (lf 9150566932148176764958)) (node (node (lf 8707709976289488437388) (lf 111063962566726) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 5973385241) (lf 3473761) (lf 127552476479496))) (node (node (node (lf 9887797121271134789642) (lf 9076473702282449567758) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 8120639543) (lf 2007283) (lf 963856087935901724)) (node (node (lf 7896026202252887867526) (lf 1044946171204288532) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1564849) (lf 2072701) (lf 1080973869248479299)) (node (node (lf 22542605918217) (lf 8560181053094384680996) (lf 22542605918217) (lf 22542605918217)) (lf 113813078204559) (lf 3211559) (lf 6051162634893771505672)) (node (node (lf 7583703087) (lf 135253218738246) (lf 7583703087) (lf 7583703087)) (lf 2089179) (lf 3285391) (lf 8559928838321111941132)))) (node (node (node (node (lf 1155205) (lf 7453232280287582666764) (lf 1155205) (lf 1155205)) (node (lf 16308986037) (lf 9224480033421971603530) (lf 16308986037) (lf 16308986037)) (lf 1108013067185733798) (lf 3383707)) (node (node (lf 9961593105864873598986) (lf 9076707889463073259534) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 1564859) (lf 1135043461982863572) (lf 1116979577059827742)) (node (node (lf 6241361941) (lf 7453223278585886048278) (lf 6241361941) (lf 6241361941)) (lf 1468220762757849154) (lf 3219847) (lf 1144030862041055267)) (node (node (lf 8560118009301034123428) (lf 108862791794726) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1089988771796639890) (lf 3359035) (lf 82472499068936))) (node (node (node (lf 40134926082057) (lf 111060070252556) (lf 40134926082057) (lf 40134926082057)) (node (lf 16443187381) (lf 135255500439656) (lf 16443187381) (lf 16443187381)) (lf 1080992019110232232) (lf 963849490866135056)) (node (node (lf 79724123619464) (lf 738672804676943892) (lf 79724123619464) (lf 79724123619464)) (lf 12685107357) (lf 9372063017957968363734) (lf 963864884028997667)) (node (node (lf 319523) (lf 9076689879462610255894) (lf 319523) (lf 319523)) (lf 15638012041) (lf 3244301) (lf 1135043453861691459)) (node (node (lf 11879686309) (lf 127554489745446) (lf 11879686309) (lf 11879686309)) (lf 16577650899) (lf 3342667) (lf 9224263824355973709832))) (node (node (node (lf 106507) (lf 9224470992137856385036) (lf 106507) (lf 106507)) (lf 12819292327) (lf 138554573168844) (lf 1116976278525206552)) (node (node (lf 30238650343447) (lf 1044926379994693652) (lf 30238650343447) (lf 30238650343447)) (lf 8523341855) (lf 2056315) (lf 927841584031490102)) (node (node (lf 96218610196615) (lf 134150485868566) (lf 96218610196615) (lf 96218610196615)) (lf 15906480331) (lf 3522841) (lf 909801900177178632)) (node (node (lf 11142112670088899641358) (lf 8707809067571555745862) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 8255135827) (lf 3195235) (lf 9076861008551869251592))) (node (node (node (lf 112711552868493) (lf 9002749776382260445198) (lf 112711552868493) (lf 112711552868493)) (lf 12416639157) (lf 16846315731) (lf 1134992876326379548)) (node (node (lf 13745439023113) (lf 1107996566926999572) (lf 13745439023113) (lf 13745439023113)) (lf 104466222612656) (lf 139105067245757) (lf 963882476215304227)) (node (node (lf 89462576903014139050622984) (lf 7748542328248197529636) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 5436465225) (lf 3375401) (lf 76974940848136)) (node (node (lf 3288670225) (lf 9224480031222948347974) (lf 3288670225) (lf 3288670225)) (lf 1761439) (lf 3277173) (lf 909804095509004300)))) (node (node (node (node (lf 11208302727) (lf 9076545758776975998988) (lf 11208302727) (lf 11208302727)) (node (lf 16308953235) (lf 9076843034835289964626) (lf 16308953235) (lf 16308953235)) (lf 62129453998121) (lf 684626312694005776)) (node (node (lf 783713206245908614) (lf 115458251046926) (lf 783713206245908614) (lf 783713206245908614)) (lf 4094124085) (lf 1135043461982617780) (lf 1144001175226703902)) (node (node (lf 12617752716) (lf 9002749780780306956310) (lf 12617752716) (lf 12617752716)) (lf 1035945575865450695) (lf 3293443) (lf 1117010363385823299)) (node (node (lf 8560118009301034107016) (lf 8560199068592405823526) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 64327403610195) (lf 3375425) (lf 7453223270889304653832))) (node (node (node (lf 1188989886728962057) (lf 8560235083095773691916) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 134702591025317) (lf 137454792163436) (lf 134702591025317) (lf 134702591025317)) (lf 8255266891) (lf 1080943082922860560)) (node (node (lf 1237139) (lf 945838390622994452) (lf 1237139) (lf 1237139)) (lf 16980091061) (lf 9372063017957162926262) (lf 1135001672419401772)) (node (node (lf 1315079681447600162) (lf 111060741341206) (lf 1315079681447600162) (lf 1315079681447600162)) (lf 50033081278475) (lf 3211535) (lf 8043537106642709839900)) (node (node (lf 15906218149) (lf 134151559610406) (lf 15906218149) (lf 15906218149)) (lf 135804116164759) (lf 3195219) (lf 111059801817096))) (node (node (node (lf 614411) (lf 909805195020632078) (lf 614411) (lf 614411)) (lf 16577388711) (lf 1974385) (lf 711654505380560924)) (node (node (lf 1252030385236410391) (lf 909835981346619412) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 17114325179) (lf 69827243630683) (lf 1116992771199516707)) (node (node (lf 127005875298439) (lf 7748380198661611896868) (lf 127005875298439) (lf 127005875298439)) (lf 129756131049612) (lf 3490079) (lf 738672810918182934)) (node (node (lf 12819226791) (lf 127556637229126) (lf 12819226791) (lf 12819226791)) (lf 16846119115) (lf 3342691) (lf 9076897037348888281096))) (node (node (node (lf 774704907479523460) (lf 91268994875406) (lf 774704907479523460) (lf 774704907479523460)) (lf 12416622761) (lf 68727597867061) (lf 783713199668355102)) (node (node (lf 12349284502) (lf 1098993765584617492) (lf 12349284502) (lf 12349284502)) (lf 14295867593) (lf 139105000063164) (lf 1135019264605519907)) (node (node (lf 101716168335525) (lf 115459727441956) (lf 101716168335525) (lf 101716168335525)) (lf 7583965201) (lf 3457325) (lf 7305550239107557474312)) (node (node (lf 11879702697) (lf 9002956974950468698186) (lf 11879702697) (lf 11879702697)) (lf 12987084339227268874272) (lf 3228023) (lf 6124994649384040972300))))) (node (node (node (node (node (lf 1204357) (lf 9076473701182937939980) (lf 1204357) (lf 1204357)) (node (lf 16174686381) (lf 9076843030437243453514) (lf 16174686381) (lf 16174686381)) (lf 1982694) (lf 3449251)) (node (node (lf 1171471) (lf 108861181181966) (lf 1171471) (lf 1171471)) (lf 16711622809) (lf 1675407238955171892) (lf 927828389891956766)) (node (node (lf 6107160587) (lf 15838576660) (lf 6107160587) (lf 6107160587)) (lf 13691846788) (lf 140204511772862) (lf 963883575726948419)) (node (node (lf 128104447402121) (lf 134151425392676) (lf 128104447402121) (lf 128104447402121)) (lf 1522266157846519874) (lf 3457327) (lf 9076437670186895654920))) (node (node (node (lf 11208417415) (lf 8707754992490189996044) (lf 11208417415) (lf 11208417415)) (node (lf 133053390684306) (lf 137453047332946) (lf 133053390684306) (lf 133053390684306)) (lf 132506789404841) (lf 783705503086960656)) (node (node (lf 1187857) (lf 9224416950041839468558) (lf 1187857) (lf 1187857)) (lf 4094074909) (lf 69826975031351) (lf 900812289283219496)) (node (node (lf 10551816850933027094542) (lf 91269531746326) (lf 10551816850933027094542) (lf 10551816850933027094542)) (lf 1646665) (lf 3514795) (lf 1117012562409111587)) (node (node (lf 1523884) (lf 8560235097389424853030) (lf 1523884) (lf 1523884)) (lf 65426781003847) (lf 3227975) (lf 91268592222216))) (node (node (node (lf 6198790635083801870468) (lf 9076842996352382992396) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11437260579666835849238) (lf 62129722466349) (lf 711652308504789016)) (node (node (lf 46732801155093) (lf 1044925280483049492) (lf 46732801155093) (lf 46732801155093)) (lf 4228341791) (lf 136905775456441) (lf 1116988373153112110)) (node (node (lf 98967322140804) (lf 115458787917846) (lf 98967322140804) (lf 98967322140804)) (lf 119860593524939) (lf 3277077) (lf 9371873817837565493278)) (node (node (lf 130304007577765) (lf 7748542346939895201862) (lf 130304007577765) (lf 130304007577765)) (lf 5973401685) (lf 3359063) (lf 115457848393736))) (node (node (node (lf 9887652997286160605194) (lf 6051207674188580175886) (lf 9887652997286160605194) (lf 9887652997286160605194)) (lf 3825655861) (lf 16577896691) (lf 837755297094647836)) (node (node (lf 6715326495144419672198) (lf 1107994367903711252) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 96718788214909369626001440) (lf 1144052860663316666) (lf 1135009369000722467)) (node (node (lf 1035927981531652230) (lf 9224119724561060380708) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 12322785372643846045710) (lf 3309861) (lf 909835981346619425)) (node (node (lf 3288719405) (lf 9076861042636729712710) (lf 3288719405) (lf 3288719405)) (lf 8389369885) (lf 3244397) (lf 7305550241306580729868)))) (node (node (node (node (lf 11074084997) (lf 8560027917512914272268) (lf 11074084997) (lf 11074084997)) (node (lf 12550856885) (lf 135253487173706) (lf 12550856885) (lf 12550856885)) (lf 16577781959) (lf 3277179)) (node (node (lf 43433863553039) (lf 8560199055398266290190) (lf 43433863553039) (lf 43433863553039)) (lf 1548475) (lf 139104933028021) (lf 963857187447791646)) (node (node (lf 1270064576834289674) (lf 1126034055449444372) (lf 1270064576834289674) (lf 1270064576834289674)) (lf 47834058006599) (lf 1056881) (lf 1135020364117164099)) (node (node (lf 128105521160357) (lf 9224480012531250675748) (lf 128105521160357) (lf 128105521160357)) (lf 133605361361107) (lf 3408183) (lf 1107960283042840584))) (node (node (node (lf 1122313) (lf 9224263826554996965388) (lf 1122313) (lf 1122313)) (node (lf 11363464596172608667668) (lf 9003074085033454960744) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 136904835670185) (lf 927820693310562320)) (node (node (lf 82209907429036952849055752) (lf 135249460641806) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8389107741) (lf 136905775538391) (lf 1080956277062393896)) (node (node (lf 270361) (lf 7748524306153106620438) (lf 270361) (lf 270361)) (lf 15638012103) (lf 3293449) (lf 1135039055815114787)) (node (node (lf 11068316686594672459788) (lf 9076743931454231822374) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 12618104419557713788998) (lf 3457353) (lf 108860778528776))) (node (node (node (lf 7379454317793767399558) (lf 9224434963340837355532) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 12416639127) (lf 13429788191944845393964) (lf 963853888912646168)) (node (node (lf 1243039680132481045) (lf 891803990382395412) (lf 1243039680132481045) (lf 1243039680132481045)) (lf 8523341879) (lf 136905708437688) (lf 1135006070465789987)) (node (node (lf 1324087979945549858) (lf 9076843001849941131286) (lf 1324087979945549858) (lf 1324087979945549858)) (lf 1679437) (lf 3277079) (lf 9371927861033094037534)) (node (node (lf 1433647) (lf 9002920943954426413126) (lf 1433647) (lf 1433647)) (lf 1794139) (lf 3490145) (lf 9003056017858387312648))) (node (node (node (lf 95117487743109) (lf 6125057700878335901710) (lf 95117487743109) (lf 95117487743109)) (lf 3825639465) (lf 16846348531) (lf 981870486713819164)) (node (node (lf 7896026205551489900678) (lf 1062960569982205972) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1548473) (lf 68727732084845) (lf 1117002666804314179)) (node (node (lf 57727112241189) (lf 108862657576996) (lf 57727112241189) (lf 57727112241189)) (lf 13893197967) (lf 3260711) (lf 7305541231908302716936)) (node (node (lf 3288703017) (lf 137452242026566) (lf 3288703017) (lf 3288703017)) (lf 1794207) (lf 3375473) (lf 78074720927756)))) (node (node (node (node (lf 1351813) (lf 7748380185467472363532) (lf 1351813) (lf 1351813)) (node (lf 16308936851) (lf 8707908153360427843666) (lf 16308936851) (lf 16308936851)) (lf 1908841) (lf 3473791)) (node (node (lf 113809185431687) (lf 9224281842053018107918) (lf 113809185431687) (lf 113809185431687)) (lf 16845889723) (lf 1135043461982863540) (lf 1116979577060089886)) (node (node (lf 12617752716) (lf 7748371183765775745046) (lf 12617752716) (lf 12617752716)) (lf 118211393167559) (lf 3227907) (lf 1144030862041055299)) (node (node (lf 8560081976655523119240) (lf 9076689888258703278118) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1089990970819895442) (lf 3391803) (lf 9076473698983914684424))) (node (node (node (lf 1188972293469110281) (lf 9002920912068589207564) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 12685058213) (lf 137454523727976) (lf 12685058213) (lf 12685058213)) (lf 1117020816129196200) (lf 963849490866397200)) (node (node (lf 96766755192972) (lf 747680004065902612) (lf 96766755192972) (lf 96766755192972)) (lf 16980091067) (lf 9372063017957968363702) (lf 981879282806915107)) (node (node (lf 1351717) (lf 9224263832052555104278) (lf 1351717) (lf 1351717)) (lf 127556839325832) (lf 3260685) (lf 1144050653250650147)) (node (node (lf 15906250925) (lf 9224416963235979001894) (lf 15906250925) (lf 15906250925)) (lf 14430134423) (lf 3457359) (lf 7748542312855034740744))) (node (node (node (lf 5033271307) (lf 9224479999337111142412) (lf 5033271307) (lf 5033271307)) (lf 12819292311) (lf 138554573168812) (lf 1134990677302861848)) (node (node (lf 47830836387863) (lf 11140382740) (lf 47830836387863) (lf 47830836387863)) (lf 12819325111) (lf 69827377979499) (lf 963870381587218467)) (node (node (lf 127005875314855) (lf 135249997512726) (lf 127005875314855) (lf 127005875314855)) (lf 13758980237) (lf 3244315) (lf 738668406630522894)) (node (node (lf 1360121175547961382) (lf 115462009143366) (lf 1360121175547961382) (lf 1360121175547961382)) (lf 8255135819) (lf 3228003) (lf 134149546344456))) (node (node (node (lf 112710479093893) (lf 9076536752677232869390) (lf 112710479093893) (lf 112710479093893)) (lf 12416639145) (lf 2056435) (lf 1144000075715076124)) (node (node (lf 84628054252200188107194376) (lf 1126010965704917012) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 581699) (lf 139105000128748) (lf 981896874993221667)) (node (node (lf 89464347826477860678582308) (lf 8560199067492894195748) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 7583965263) (lf 3424553) (lf 9076428662987640897544)) (node (node (lf 7583703081) (lf 8560235117180634153034) (lf 7583703081) (lf 7583703081)) (lf 2089167) (lf 3309941) (lf 1044912086343385100)))) (node (node (node (node (lf 13355786375) (lf 9224119711366920847372) (lf 13355786375) (lf 13355786375)) (node (lf 16308986003) (lf 9224416987425234813010) (lf 16308986003) (lf 16308986003)) (lf 66527500509225) (lf 702640711203520528)) (node (node (lf 927828394321764486) (lf 9002956941965119864846) (lf 927828394321764486) (lf 927828394321764486)) (lf 4094124077) (lf 2023543) (lf 1144001175226966046)) (node (node (lf 12617752716) (lf 9076536757075279380502) (lf 12617752716) (lf 12617752716)) (lf 963883583378350214) (lf 3318163) (lf 1135024762163740739)) (node (node (lf 12550791341) (lf 111061815083046) (lf 12550791341) (lf 12550791341)) (lf 64327135158293) (lf 3408193) (lf 7748371176069194350600))) (node (node (node (lf 92918464454789) (lf 8707809035685718540300) (lf 92918464454789) (lf 92918464454789)) (node (lf 1098981675520925860) (lf 9224480052113669275756) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 1941613) (lf 1134986279256612880)) (node (node (lf 14161207443) (lf 10066509844) (lf 14161207443) (lf 14161207443)) (lf 12684992669) (lf 9372058511608756486326) (lf 927837185984806947)) (node (node (lf 99517413531813) (lf 9002920917566147346454) (lf 99517413531813) (lf 99517413531813)) (lf 99740291179273090748661770) (lf 3244303) (lf 7896161312436369653788)) (node (node (lf 12684992653) (lf 135251071254566) (lf 12684992653) (lf 12684992653)) (lf 16577650887) (lf 3227987) (lf 9076707886164538376200))) (node (node (node (lf 1155085) (lf 945833992576466958) (lf 1155085) (lf 1155085)) (lf 16577388695) (lf 13577380161132188794928) (lf 711654507528044572)) (node (node (lf 1252047977422454807) (lf 945864778902454292) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 12819292335) (lf 69827243499579) (lf 1135007169977434147)) (node (node (lf 819750800968704134) (lf 8560036937906308562980) (lf 819750800968704134) (lf 819750800968704134)) (lf 1695823) (lf 3178789) (lf 747687700647411745)) (node (node (lf 11745419407) (lf 9003056051943247773766) (lf 11745419407) (lf 11745419407)) (lf 138003407855819) (lf 3211625) (lf 9224470989938833129480))) (node (node (node (lf 918820095555379332) (lf 9224119712466432475150) (lf 918820095555379332) (lf 918820095555379332)) (lf 12416622745) (lf 66528305913909) (lf 783713201077731358)) (node (node (lf 101165338640520) (lf 1108000964973576212) (lf 101165338640520) (lf 101165338640520)) (lf 13758963845) (lf 139104597409980) (lf 1144026463994478627)) (node (node (lf 92919941079177) (lf 9076743930354720194596) (lf 92919941079177) (lf 92919941079177)) (lf 1728595) (lf 3506477) (lf 7453124191697502322696)) (node (node (lf 11879702673) (lf 9076743951245441122378) (lf 11879702673) (lf 11879702673)) (lf 876611) (lf 3252619) (lf 7305586270103599759372))))))
set_option maxRecDepth 524288 in
private def p19504 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcd45884b3989d20fb42724b37857a13fa59ac27b099d2cce0608226867f0d8c19f8ade9663073c0a84b2f87420c22596c171029d2cae197830696530e8418545af879e0e9459143fd850a133a196c32d0b5e0ff2593c327060d17962f285d2964b0e841ca800706152c8e23a8398830b10340c2825302c92a6e54d8384964316ac1894b1f873e0e0a58ec30b07360e1258dc02b16192c6612280e2962f00441988308962b102c1978320962705b409c4b1180220c22586c40b16192c3e12281508ba318042e845b78b6e0ff2586c32f06452c2e1a78b0987360c2a583c3cf070d2c16193839b0611149e25584a90a120b3c293850296070ca41894b0189861212303c60708052bfe07a80e10a9e146a035c0a900d52bf61b18a4a95f70e9c1d5891295f305cc09c4af7874a0d7c1924ac386862a6c2f34a9d8b86159a30cc2c109fd18460548a590a6a01aa305c477017a096c11445278a4e1862304c0170615181e2e183828bff005c0a4433f867e0c9c1a783068beb144c52483128be711a420345f18662007c02445ed88ee02f411445e787a60e1a2efc3630629174625683870a020f3c27545cf84ee173a2e4c01115850abe28582ae8b7309f454e45038a12140a09cc13302710c4e17b8312827704cc09d40af826202ba056c131015903de09780f6867f0be419f434185f20d021a1c2f90685117e287845e8b3717442dc455d8ba21572001c59b0005154e2cd85528a97166c2a5453b8b3614ea298c59b0a6115462e485508a9317242a445398b9214e2297c5c90a5d16de2f885b68b0f17c42c3457d8be215f22c8c6070b21165e30885968bb717b42fa45598bda15622a3c5ed0a8d17362ff85e68a6b17fc29a45cb8c16177a296c60b0a59168e30485f28807176c20143fd8b9a0ff2290c5cb07f90b9e2d182e680071484001438385f60e0a1c3c2fb070d053e09a814e829b04d40a6431585ee0c52093c12b024d2bd600b8308959f04c45674aad82662ab2558c02915612aae13e8aaa951f004c547407b857e01ea2d0c2e70b4215de30385768b3b16741734a7581620202531c13514c5185617b83a714e9160630a858095e729242b04af18356069a577c1df0046029253ac3d114e92a2e0138a8a95db070c0d34aeb804e03c2574c1df0046059a573c1df0046101c10d816695cb11e420343118a2a0c42028c05900a129ee00e8a7a95c7130c2554ae1880a0bf41ca46018bda180209ec1330279183e2f6860e95bf0bdc1884add802e051256dc303072d2a2e12d80f094970bdc52545d98bb20e1a2b6c56d029d17762ee84028a7f006453d4517802a0c1a04ac1351515014609180950006145c29f404f80a20014027448b8916101a56cc205016d2b5e10680b895ab0b0c27e4493892613ea569c0f101d6006c55dc27f020113c60608398855f0abc278446f88de2b1a541c0111575156e1fe855b024d04260018a8302112ace00d8ab28ae715cc0a74ad183be06a22a0c5d10a812b3e0fc837d01592b36205858a959700340054ac988ce2b1e2048406958b0044198830695870cc40264ac186da0d322bcc5f10af12afe2d082e68b1b18542c64abd8046002a2adc5cb0c2a156a2fdc60b0bf52aee19a830695730304005458b88da101a292c5250b1608c22e9c5d3080516be2f885ae956f11b424b4ab5802206440a24ab3817a002a2aac029001514a6294855495030be402d833e8a57182429545738ae62a041894ab187760c92557c02906492ab6116813c9557080c09f819295530aec08d45cf85be054c2e7459f8b3e0b9a553c193033a2a8e2068166897b04fc0ce44b98972101425e45cf84c611cc113457b8c2215ea08ec2c5154501ee03d811c8a4f149c2e783fc8c2715f42f886128a9b182c2a6497b93020f4c4bd4aa3853a099c1738aa3045d2a96308858a9547162c308859e8aaf17fc2ab4aa188de101a54fc40d080d2a7615c820305e929ce539854c85b70b6c0944a9b8b6216fa54cc1cf152d165630a8594952f0a640d44a958816260a282c5090a092a4e2df860d8bfe1832548c32f06392a3e0dd807c951b11cc20343af87fa0ebc2e585c78c2a171a2f2c6090bc92a2e2b6814c8bab17542014a898ade153e2f6854e950f006c53d4a8587aa29da2d5c5c90b5515ae2af856a9507145c2ab45238a4615ca540c5230b5929fe17d8a748a7b182c29e4a7d8b5617242b8451b8a36000a53dc011001529de17d8a7694f3006405f800a94ef0e9c53ac315070e16962d28a738c1616f22d8c5ff0b61144628880028ad3148c2b44a7188ee101a537c01506ae0c2a1c2c2fb070929b602a806c94a3000c528813c8a8718242a1410d80aa044c0864a6b8036002a2e1c5c90b8517662ec840294d3100c1c285d98bb217062f685c094cf0cbc218456d880615b430585d494cb0d5422a4a6382de053a530c0150015297e08980d094bb1764201455f8c12157a299c6090a65145e2ff8516948f291c1a145b38b9216ca52dc025001514661a085b10a32296628b8002948f291c2d84a57818208a228fc4030bb6147628f851d0005295605e8a538042002a528c55f0c121442527c05d035a0d4c036c11300d9293600c800a94970c5428ac5a50a2a144e28980029493182c2d24a478a32175e2eb8402948b182c2b64151826a05421c0c2fb0701) (ReplayFast.packedGroup 6 0xaba63bc0bd18ed1bf620986fc9847102c6114b7988262de25e0c0c11781325e14380fc94af11e452b4185804e0612599c479166532561e783a50731324e0de81430292001c00781a5183e0892648c16502ce05f40bd8bfc991f0a3c11b8222991b0a0c07e4c8b858213f2644c3551589321e158823e990b0e841ca8c83800e0c22640c28f189531fe20282df03fa098c17a80bd051e089c63ec5b9034d31ee05e822498f30e7c5344c7788e6097c11244e3856e138c27d4c758826101a639c1bd034531c652f85430a2131be2d1848698db06f40d34c6b88e20ee41cc4c6986b20d2a633c4c5086110ce26284328bcb10e42f24c6588d213aa600c35718022dea631c27504c5318662785ad15bd317e0fd81cc90b3216445a4c5d851e069a62dc557021531660ef816298af0a0424884d298ab081405d4c5380b2000a628c3550695313e09a8002888304cc556822d080611042434c4d88ce101a5b3c33116cd312e0f081db05e9312624a82810935311e1138275045131161a28c0097a70b5c0a48bd3028d2c8e1f88b228acb151c2b24c43801a2932549c38515261382620cc01175130fe2348c3d89e62ce261dc251187308d41114a6985f629a221ac40b065e10d261bc1ad027130d611d81469867078c54b4a9188162a42618c409151930be012836d013d30b626284968bcb13bc2f24c2b88da0892148c47705221392614c27902c9309e13e827502c91ae60c682f503721ae2612c3d5070d308e199801f064112262198281091211cc2674c2195b2011a42cc12310b1307e13b81fd02a6066a60dc2db076e306a60ec47901820fd460dc3ef073130661ea8384982f104c01583e107d60ecc19241cb842e05220e4c1cb038e0bd20e2c1c503920bd2249c2bd092530561b68348982714ac01d4261804e09840b34c1187520e0a35fc17f001e00742068b41028e2dcc342c16505be09d45a4462d803a003c316827f028d19f60dd81a68c5b02dc02346278c4e1a1433e86208c4f1afc31380910c591afe045867d0d7d303e27e849a8e5f07640cf872e981b069c0d481b9036a2ff60ee82f48e5f06040d281a70e5e050c0ee827517f92e8e0dd8ba2981706f422c4ba3834a069c5d18bf0981307fc04d80b6980f136c26f872885bb0b9416e81a8978f0b7c5e34c05802e2fd235dcba70d7613f2601c34918030fac1a54bff869a0fa4192467d811e023433e4bf79746078a5f8c01303762ddc5f88bf702912ff615882f497f300145fac1a7034a05140a48bf505622fe25fbc2b117ed2fee0d381a517f30b645fbc1fd05e92fd60a4827d02892e465c88b0097e7003c0c6814697e306ec0098b7704fa05225ddc02b17751cde007817f0e6d2fbe26186dc8e6f051415c81468e5f06042068145000a059237ec02b06491be60dc81a68d770adc0d346b982921ace15881a6888f111c37c86b3088a1bf2223c6b9088e110c35d46b98d721124397471b8dba128c25086d68dbb1b7438d84a70e6d2fb614180e697d700740c1815e96a7104c5a94be981ea00f2561c3d115852f9e0ab81a517c62f2410282f497cb0f7c59146e98cee040c3744be383520acc0d24be1857e069a5efc133026a00c413885a18b4205d25eec20d17b702dc5b2846297b30a4c0d34bd78d32136c34e408383862bb40418bd5856a046a5e8c41300562f425e9c27717952f460b1827703520b5c5e6cbcd03512f3e0ee81a8979b06945e5c20305660bd22a5c3850a9617125e4c15f178f0b5c0d44bc5836a06925e1c3a914fd2f0623c83948ae70bdc2b94bbf88ae0af427d4bbd840211925ddc41306412ee62328456880310041ff8512976f038c18a85530b592ed60038005149214b45228313007a053c1d280f3048203b25d9c477044d0d0e21e83d70685291e17c8a46976308ec1114baf817607fc0d24bad8962101a5d5c1a9034a0acc10281cc97530d541a44ba78582114c27e4ba5850e04022f1c1710846178c0a740ef88da08e411140eb81d60024077451786b6145a5d1c1a505b2069a5d0c08500fe2e7e10280b8973b11942308201173706dc0d24b99834a058c0b381b7172f09dc17a4b9580a614725c9c487070a2e462e185f6971f2a741c24b8d802a0d7206ec54f01b92e2e05880488adb04d42b64b8982e205322b9c135075a09142b9453d87760e62049c53d012529d60068a74970f01741a14b85805605925c1c289079e13825c0c1cf0349029609081cf01492dfe01381628bb30eac2ec4b7d803a002a5bdc35706912de6015832296ef06ec00981448a070b542814b73801e2dca23ac475080d17962f2844e96eb05bc0a64b7382fe05125b8c22d027515ae0b781390ad605322f1c5230bc5146617c851896df09045b6c22b04492dae00f8aca960f2c1c1a644a9898612a25b4c0590a392d9e00f832296cb070c0d24141800e05041134b6387a20e1a035c05300d51846029861096c304e45afc561148a053a5aec35906912d6e00e816296b309ec2684b57802e0c1a5aac20108c52d4e0158166808b0114141810096a3029404f81ff01752d3e29d85b4969b0eac1c14b4b848a053a5a4c2b9168f07ec17a4b37966e13922ccc59b0b31120e2618482968b081c2314b41881a2d0258cc3ab16312d0e1d38312968306040b14b3f8476089259ecaf70bcd2cee11e81469623)) (q (ReplayFast.packedGroup 6 0x1f400683790f3102be35b86ad05e60bc40f28133023e19bc03182ab035e15fc2a080af005e0de601881010ca10da6178811a815b0de40f28133026a023c16981d70b12161c2a0859b0c2e02b41b4850500c60e9c35b81b510e1368632786d701aa1a326c8cbd3044d2e862358009012f36441ca407f80fe025c5d04d9f80520404073445588b211546cec2c109f5366e23583a1072936665f6839886230ca41884d9787ee0d326cac27504f6125a6c9c3e917d936461f483969b1f0d5c1834be789de31ba03bc077023d1ae60c486b882bb05745f34737803a1cda6a3c4051a8d363617b851c99670be46594c7f82b631fa630c2f718c12f7e0fa8bde998b0074662462d85e618b2663c471198d17c600885f0964b11ac592433388160cca1e1c40f0785012e00680b10032012a220c5f7088129fe1b18a7e8fcf01543f34d8b8a8e033267cc41119f1333e2068187199d36262a685bd070d34d60c8800f028d30b60128d348ea3119c6164749817a24b239fc7510e7e040c3a445658aca297a6c2c4ed0356116a39bc73702fe2dcc0da8d849b0f077c54b4d8597920bd26c1c32719d5360621b820b08c5356e1d3838292cb356c4b24685881a1a126bfc467098a125266ec43919b935f61ea89d29af710f44e64d79874e3092591ca450abe2c8a6afcd5f0a3935de09a8d75826625825c3c5c9186a0b7c13b826284b309642e44a7394e60e0a59ec3d30b8a16d459e8b869abf0eac2a885c31abd35ce279849a9ae303d40704d6f92ea10f44c04cc980ba01644464a0b941610f451e4a9b87a62a6c6644d6d887a23c26b5c00717eb06f45fa49a587a626926b4c959087a24f2550c40f1541359e05e89569acb02f44924d63817a25026b0c5230ad22c8a6afc1071631357602c81231ab2146a087c0590246043c28d4d5b9746207245bc0bd1245186e05e88b68a5314a430d4d598a9e038a6abc055107535562338d548fdf015402c87ee9aab131424c48bb817a22ea6a9c439142135460dd814899170f5c1a04b419916125a342cb410302051c34281449a9f309c5a44d4d83be2f426a5c28109a1344e09a8d129a9304d44d54d47801208740e581b91921251606089449a8b03044a34d43818224e2067c0f5019d350621d899e813f0fd404f4111814e044403f4b2382de2c8a69fc05510691fa602a87e88ad733fc2b58a969a7b33fc54b888f0ad706ac0e7856a9a7715c40a74d3982460fe43444d3782461a22087c559021d34d61b68bfe9a670eac30345b7869a34cc1a443658b6e0d92083c107070d34ce1a283e90df934c605e893c9a5f0ca407a8171007923ae06088ea999301746644d2581823492696c39f07092d3e1a98a4f169e0d02695c27b09a534a61d482f7080616ac2e18cf7070e0cf428f44218a1e14342104d2785ee0d8c028451585ee14546754945817a2512692c0bd122d348e1fc834c9a2f048c68b404d82d203cc193804c9a43044c1cf866a98e30154099822d18e1347e05e89189a3b06b45564d1b822e2f8615a8be09a330e7c6084d17875a038a68ac16d16bf2d7c09d4d1380b2147a5b4c2f716d134460b785670ae22c8e09c8b2316e932be1af8cae9a1f2c3c686ca891631342e17b8c52929b02f44a648b5817a22d2684c22b0275341e2d685c51955340e12080e28b4b0ea42d28cea8b9b261421c898a884705cc21145a58b4a0e1a225c5cd089532de116839f1a05326e64d8cb69a0b2a745b84d03819e15945b84d018ad22dc265ac3a905ee32d25c5c0b10012001c5c54cff8532069a53fc3a907a629fa5c5cb8b191b3234025404781fa011a67ec439144133ee21c89e299f309745744cf787520c52657c3a9195d33d608280d099e703044be4cf199420a6454b8bb1189533be05e891a99db13fc59c438187a632cc2e2838099d70ea41894ca399462a5a674c11b00f9339e103820d0101339614084d28bb7176c2434ce385e20aec15c8ce1817201f266fc25d02c11ace15c86b299bb13bc2704563827a113c2e6856299b70b7c52b4cd984ea295a66bc2df169133562d6831299a70b5c17a4cd1856e046a5f6c3f10699094e013825317da0592667c01d02c9222644484c31109333613c80fc999707fc05c4cc78182331a664c3d30681331e12e8224998b061c0264cc3850a134a660c25b18f532fe09985dd0ad205b45898b23012932f602e8c98997703041124cb985122cca65bc567027531a65ae83eb18d132d665985c50bcd32ce02e800299630a645764caf879e29fa656c5ab0b8632ae18a8b0786be2c1a654c299166529ae0068a6a970305b4589814d164706ac5c043df87be2c8c1a64333803e0ccc1914ca78b6a0d021e1c3c30beb00a4191447f80ba17d2211c13b08fe108a652cc990bb9328e0e78b74994306fc5ec4c9f87d20d3264ec5c518310cfe02d833e8d73003c35c460785f6181a63fc27718fd1226202848895fb016c57e4bdf82622f7a316c17f0c592fc616c8bf0993704cc28e4c8588d6321264cc2f7189d31061aa8c408803014c2004bc983ba2f225d7cc55175d2f465e88b5298cf07645e24b8b801a2e2a62cc40918cd10ce204843289e3008c62c419988f213c20cbc19905e6065a0e5c007039530ee0de8bf88a7b02fc29e4bb188da30ea1a1c05d068517262368bb087cf007c2e442af87ce) (ReplayFast.packedGroup 6 0xa3c37c4193851e06e464781cb044104a61118d47044101c601882df008201f417a823304ee01c4093c19f028501c634886e50cfa040c282405f85be04a2020c133026a017c437804103260fd412d825d03321c644338877075621c2020c133026a017c437804100fa1a440388867017a096c01381bf01ce0a3c17a825304fe04962028c7a80e3017c09986910eb204d44378757008200fc018807d024a01c417a8265049a1b6406a8651050e09fc14187270d961ab4093829d054a1b940cf86b6824f04cc09a82e70b3e2afc2bc8aa50b2205dc11884c3049102be09982a908fa14942cf40718d220a3c372810317c219ba02fc04100fa049c02f824d05ea1acc03e8041024e017c12682f50062054c356825d04b600fc365826f02520a3c372829b02661a4409582c700e2167c2cb8103051a19bc26a82c30a0e301c395407182461d7202fc127008200fc018807d02661b640c98691059a01c4147819f05ea1adc132826b0b26163c2bc857d154a02bc36582a5035e08bc02f81130a0902be13282cd026604d413f828104fa194439386ad01aa14340ba8177015e00bc20d863915ae1c92038c12703261a4436c8041007e01f40998a57037e002405e81d705ea01c40b284050826104411183c505021c6439380db094a247a0ebc6d903ae1cac0f581f18d66088a0f5c47308ee141a0ebc29b0d220b3409581350a12075c3658267157e1644091824683af1b940eb8690837f1b9436c82290442101423984770a0e1cac0df82f503af0aec081866e83271b64020807d01fe064c1148221080a11cc1fd872b037e1acc17a41bf826609fc1408c270ca21c9c013801d09461e8c48f80f51195064e02080ff0db201f4099828f05b60fd41fd82f5004e1c6439580ed094e0a1c25c8988824f0104018807d03c503fe05e812881571acc1104041806204cc09a82e9052a0b8c16f81dd05ca1b94348886f0e56048c08189110cde17b41398c0712cd00fe018807d026604d401f863903f207c439286b7008203fc0ee886f015620240e1846281ff00fc31c81f50d5a00c40f886b7033e010403886e500fa04cc09a85b905ea0afc0df866f01fe08840a9886f0156202207fc0bd025202b6081869080e304cc17582ef050609f413b86510d96088405e81290d2221640618270808300fc31c81f10d6e06f401881f916aa1c9201fc07d015a1c940f981f70d6e1ab401f81bb016d00fe018819f00fa04cc01f815303ba16e43658221017a04a43488859017201040c1865105ea030c15f866e807f01f40998135007e02cc0c98aab00e20a0c365866f0ca2030c461403f826604d44378031007e2acc48881230d220b8c09440ad80fa02dc0568aed08c502b656b807d016e00345598031026604d41478295033e0b6c17a86b70d2207bc356804104ee060c0c686510db2035448840318d8600c40f681eb0e4a03fc31c40318d8606c403e8133026a02b431c81d70d22022c0ea85850aee1644093828f052a0bd4132826b0db209dc13c86ad0ca200c40ba426b84ca04d4123824901b6035438c8651050e1c9c25183f30e55092e56a8b65023d049e3618135036202b431c81d70d22022c0ea8581026201f454b86e5020619bc12582730e52142c151859d04ca049c17a424b857e068a093c6c30362075c3488135015a18e404581d50dca040c33785850b2216040988a9705d2049c36c824b0dca09cc394850b05461674136826b053f1c9c64b865084e72b54576811e824f1b9436181b1015a18e40eb869101162a5c099813505c20954395886f10fe31cc0818127180d075e36181b1015a18e40eb81a884971b6409a80d3017a091c125822904da127c23684cf0e4d075e0d8807d026a0a3c14a82db05ea034c132824f07f21b643848247011e164c2c381d483630b4c16881798e560fec34840ad8d8604d405681d681ff01f45ed40ad952e01f40d280b716ca01d40df86f717ba1c942c085ef06f6117c22184fd0e5101f6099813505da0794178807d0d8602b431c820d040a082435681790d2204a41fd80bd06d20fe4395834d0e120b4c4cf887d12c21d940eb836301fe2654009855482f31adc3618133026a04ac16881d70b0603fc2bd805f16ca06bc67f82ad05561ca4093cad50cdd03fe392850f0d6e04cc2c185810af6047c33782ab0b3a06c41378273087e111436587270e52123c27f40ad80fa1b0c17881e5026a03fc356820304161adc39280ad0d22022c16881d50b121504567805f00c6141207fc2ed024e04a4179812701fe05a403e86c303ca04cc09a869101160b440ea85850aee0a7c437877b02f205d45ad841704e61044268872681ff00c407f8650853f01f4361813503ca1a4404582d103aa160409882f1036a1adc633875b0aba1b64134829f0b39157635b807d0d8604d40f2869101160b440ea858102621d6c2ae820f0d960a94137859c8abb01f40d0412780fa1b0c0f280ad024e1a421b4c02704b6057a056c07d0d8630741fd872b07f20fd41b487090e3202b4337412781a604d404582d103aa16242ae81268a0b045c3374379826604d42d040ff805e03fa14fc2ab04e3046c33740af826604d4018827117be05d4152829f0aea1b2c372858d041e091c36c407d83fe18e4100872506fa07f435681fb03b20bcc17880af023618e40998135151e))) (q (q (ReplayFast.packedGroup 6 0xb2428482a117bd02ae0d48031025e017c09381f514ae03bc0e080ab017a050423b81f0828304cc43c8981131a24841d181411199070607781c083eb1acc0fa424790e608c6091891a83ef07dc339422f82261fec08981230fc508765eb868283eb00c41f681f5052207e61608c5c83eb2ccc0d4803104ba096c120812f00be049c09981f5044e11b40e088791302263c49081230756362407141c1834e070409981f9130e13bc4c241f9834e0afc16086730d3207de08186e683eb06a40ad821d080d07ce09986990ce61c4c36781ed819221620f4c193037f120423d86cc83271b8c26d8714824f049c0ee81d9025206bc17a41298466093409441278326049c00380bd1ad61be427e81bf08da08ec2e48b87175a125a0dfc6f901820f8433e811f034e06d46b584fd026a06fc62280b707da07540f486830d32136c46d89b1073e270a0f4c13503ce07a4370862b0cca023442d81130fc907a626d81030ce5079e05e813510fe048c49541bf8df203041f0867d034e06d46b584fd026a311405b83ed07461c5434486e30e261c0431884db011a21fa093c193037e088416f81a7036a049c2e78178837f04d411b8233047606fc52b822908e619f408f81a7037a04fc5a482e507c2311464f8b5509120e8c26781d703ce07960f288d917de23520f3c1351379079609a839f135e2fbc4d341d78d1219ac08186e2832711dc0c98bb3045206fe119807d85be01f20c9c4771ad61be467f81b5032608cc11d8b3705ca0bd20c9c00708ee088c16f82f504ee051a0a0c39f1a6d017e0d4803103be064c0df81d700be1be462581cb0df2140405e80c1000e0f8433e811f028e09dc1428223080a11cc61683c50e36050202fc05f0351072e23b80bd000e077c37c8d6b1896072c67641d7806206a409781df1aee1be433e811f07da0756374869c83972ec45c341bf8352077c0df419383be064c0dfcd770df208cc62541b1849e09fc073419383b607840ef8193024e35da0c9c22103be173c6bb8179802e051a0bbcb33078a04d40a08927137a235c4d583ab02eb0e7c39f4141878a04cc09a8965125223644d7899702260ea4336412f87de00c2093c6f905ea08cc057c24f0441010609983eb0c4e21ca01fc3eb18aa028a018c0af035200c402080af0df200fc0ef81e1189608cc13d82770e4e069c0de81470d961b9409a800702822ecc23681eb09f21cac3948c0708fa270a08bcc6705e903e604e83f9014102be14a828f008200c40578c4b178a0bd2057c0f90d8606c401f82770d5a03e436181e904f21944097827b0e4e1434132820f0d960a641478031010e04d40ea80af0b021ca42ce824b054e19ba07cc03f04ee083c0938041808235da03ecb49034d010601881df035200c40ef8023007e096c126825519f204cc14782f51236262402083f5013a08240ae84f0808304cc0cc8719075625f201fc03102661b6401f804100fa2a5c05680f919f22d4c5748063080a06a40d28c7b052a2f2c1e2850705061c643958651094e036448f40f9807e35da056c479197501f601f803100bf04cc09a81df12c1010601f86d9006204cc09a807d03be1d7c3b080410dca295c162895d015a09f402f86ac815b01f401880998d66312a02fc133026a00c40ef8761045609fc11a865112c6230c1cf8b93070a0a8c2dd8bdf0a8618e4068809901590106018828f0532017c640819f04ca09fc11a827d0d6e1944356804103de16342ce82ad09f61ca2061c295035101f601f803100fa09f40d48295179901f636c86c30596021c09981350d5a07a413481d50b0a15dc2c88175048e018c061827f00f9030e069802f026604d407c807d918603d432840638046057a01fc6d90062021c0998135007e08dc119823b18961b0c165806303aa16142bb859100fa1ab4134817502ee091c124802f082e034c24f80f9099a194439380d5022d01f601882370466312c09f81a480c707a40f386ad027e1ada01fc6d90062021c0c9803f052a017c03e86510186161403186c31896067c141814280c704d40ea806303ca0bd2061c07d0ca21b6402f86cb04ce04d42c8824901860a1c1358727022f1a4425183fb0e55030e36c803f00be04d436582670b22091c069807d0ca20a540c982f5036a050c0c480f880fb1b6401f805f052a1b2c13381930062021c09a812f00fa312c17a86c303ca06d40ea86b702861604152820b0b3a143c392407d8db200fc02f86cb04ce00c404381330082164c2c78587154a018c361819f0d6e050c1528285045e08c439380c308fa19bc668872880c70bcc09a81d503d207b43568725031e119202fc2cf059a05e2020c13504d6091c34880d907ea1c6201fc1930d961b640188135044608840948473000e06a433e81471896078408b8283050a07ac33786510e4e1cac06184a311b100c6020805f006208dc0c94031808200c403e80630dca00fc11982f505c61a440818270823b11cc114403f80be1b6403186e5058a01042e4803f02661b2c111822104ce11dc6b580bd0cfa13e408b87290cde142c096811d015e030c14f4063808200c403e8295033e0bd4119814302fa0a0c328807d052a0bd40208031033e08cc0a1818d0d961adc09a8bf1016618e408b866f00c6030c3f94071800e089202fc07d00620b7c02081af05ea093c02f8070835f) (ReplayFast.packedGroup 6 0x25ac0c683ad0d190106099804107aa2482020c1331b422bec1d48972807f075c0388031079e0d3403c841307f2064c208805f049a056c0ae803f008101e60eb807100620f3c1a6807907f2064a045cae715a101e607f8031079e075c0388129069a017c1fc83f706de01e4147808b05ea07645e681610436101a045c1eb079e066412680b90502089423684e3074604cc08d808b03e6031c26c898112422634466839f1a71031e099869d0e2a1b440f6867681730f3c0cc8133023d01e60eb807100620f3c1a683f703d60dbc1fc80ff033204a41a5805f026606a40d381d900f62e9c03c8159003a05541148221017211b45a4828104fe05dc0e083a310b208bc06d80c680f300c41e7834b034e2e9c03d8071035207640eb834d07ee07ac1b5836f07f203fc0cc812900be04cc0058d4f03ca01e41138221016e11b40a98303199a07cc0e081d5045e263c4c081bf15f61cfa07fc031079e075c0cc807102520d2c1a6800902ea06a40d380ff174e353c1fb81eb03ca2adc1d14175843e101a07fc00900620f3c0eb819900e204a41a5834d00be04cc0d481a715a201ec5d38d4f01fe0fdc0f981eb03ca12740ea898f13022634466836b15f605d20f2c58b099e2cd4142816483af00c41e78bec83ab1274099821d03d208ba0c6c133048d047e0bb83d5122e25fc08f887082ef04cc4c7892110f2047e091811e82530a545e74125804e039a08fc6810d2a128c34e407180be00c41e78133026a259c1eb83d512b604bc4ae405f80be08cc092811f08da125c142827b00e22cea08fcc0500be045c0c6823305de00c40dd811f02f209dc09480ad026a05dc4d8881f1a42236a0bbc3d51a9104a602f823302f209dc05683a2822f045c094412580be0bbc27d805f05de13f42368233037a324c0c780d480bf017c092828f052a0bd40da84fd09f611b411d80d50316324a092c05f042a1be463684f880bf07c460681f1024a00c41e78135031a083c0fb834d0696069c0d48d970df22fb433e83f906de0dac604807b00be06d417a82df03ae02f40ea80fd074605dc111813f0382079c26f84d90dcd05de05e821708e605da0ebc13504520884239813f099e12241d181e503ad083e01883cf08f203041cc83f1069a04d41074125842a0a3c14a8124842b06a411d846d042a092411386f9000e0bd40da814884930854147819f05ea07f406a4215852a0b7c2e4420f93820f5c4cf41f783ee26c41eb899a83ef0f544d241b188f203041cb418d80620f3c09a89c307aa0f5c4d689a1025f11e40608d98824b0bd40da8bfb01ab08ec0a140a3849a02f4013825303620492045c13310e5017e2288b44808304cc34686c10c6a022c439403f82660502018c05f05320a54147803102660fac1f683ef07d200fc1ec80a3008202b406a8aef182e064c0f5824d05ea07640978141923626241d6896e81ab017c01883eb07da0fbc1f4803f07b2028c6bb404180be00c41f583ed07de0fa401f83d901460a5410780d5033e16e46bb8aef02be00745cf804081ab00c41f4805f01aa00fc23c80c1051e046c1f783ed05e60e5414c849307d60f640518d7715de06342318141088e0d741818b7d19c10636203840d1771035602f803107d60fb41f783e9007e0f640518295051e0bd40d281d91aed028e14a828f026a035411982f5036a319c00b814503fa0824051862710f9035614a828f026a02b406a814304ee0bd40fe82090146189c0bd887c81ab0a541478135036a06ec0de82f5022e0d74128827b137e206c4dc899f06a61bfc37d84a10de900fe01883ef07d6017c09a80d5022e07dc1198179031a08540cf81bb18aa189c01f887c842b301406a41f780be03540f8c295051e0bd40da8c04822f0a541478c6705ea093414a828f18ce0bd40be8233022e10141128007028d045e14a828f1922001408b821517f2051c0cf817d1799045e1478c9100120a541128233022d035601883e907da35dc06a81eb88e6097420884be81ab00c46bb83eb00be0a641f085b7026625f4099898900620fbc1f4819307d62bbc09980d515f604ba0c9c0bd151504be099868d0e0a1b04048887281ab00c41f483ef07da017c14a828f0266067c0ec82f504ca09340978afb070e1a3439086b50dae16f4095850905aa128c52486dd05020a1414386c90d56193c15281ef06f2035401a8313122504be05e8aea824f295c6318b3281572d2467f405f826a00c40d4812f00be049c0558d74828304cc4c240c782661ce436f86570e6603540f840ab835207740ec80ab05ea09340fa8a57006204bc02f81270266031c1148221080a11cc23b81eb0502309c12983a3028213ec10e802b10b208bc1e280db023607da06dca570266064a063c1a903ba076405582f5049a07d452b8031025e017c0938133001202f406d84d5074613ec0638c2715520a04208841307da0f1410e8859045e07dc0c9c193073e11ec36e897e818f09340fa8133044610140f58165043a0a141418859045e07a43678657018e1c4a117c875024624720fac46d1871036e05e8009000e06a40ee81d901560bd41268a57006204bc02f81270266050423b8cff0446309c2dc8aa904fe0a04208841307da0f1459b8aed184202cc0e0885902661ba411786630ce219b406d81f18946247a0e0c6830d3a197433d86450c42)) (q (ReplayFast.packedGroup 6 0x2e3c556404f809e09fc07e451980ba1462332caed17e22d92331c019016203e22f7c2410bdd10b6240842d1815058e015841302c50afe17b82be89cf069c30c84e68cbb0bdc1294657917223041d388bc8ae7195c2b987a68caf05b40b787cc857728cc481839f143101de15d80768ca30834231464f802e1a12315c0bf004e11e412d862b044917e61168b0102de34042fc45d59b1e1754537464588d235ca31cc3ed097118d617d81f88a0b0bec2824631815a18ae0df8a568c4f0f6409744bb85ee07ca25bc4bb07e612da0dfc1bf02ce309c2bd462187660e622c9c5931601185e1cf822d17250c4602a83108c270d743044611880a1262190c3f1064113fe1d0846b060a13fc18441618a6601a2096c12d02560582295c43d0a55181e0108a608c0b0eac5398b188bdf08ac61545ed95c6038c2f2c5530c09151612285448267030409940f180a603c22e3c2331691168623b85a08a43001c002840f07720e64192c3eb064903fe15880fe876314842e383b08bc70bec11745dd86660fc46114383865e102c1dc847106460c7400483eb07310b4e16983828bb30f4c1c2805d05f60b4a2ebc3c106d60c7a2eac2fd0ba70f741a540e5866a00440728b7c8b9f0d6c54145b78872083c3078cdc8b430a6403ec22700fa08a2247c0170bfe05141158169019e2fa41cd848e8137026c665407d84ea01f40d4459f887a0f5c1244221817a095c14a82208b1f163c0a6459b88262e12059c2090165135e5dd83f116f1120e24184d70951165e67e8a26890b12142c9c5a303f116462c88941077627422c8c3b9077a24b22c7c08f007516361fb83248b1331f4110458784b62d4a2c2c1ff016d160e58a83f11619160602e80550fe915fe15b82f4826704cc0f242b3856615f614b82f4885b082c21684648af70ac416c82f48af3005c015841302c62e140bc814505be353a1bdc2f706f62d0a2bbc245075a03822bac3a1174115ce4da817312c115761ad830a8aab0be4129454b87d61bf2078c113099903a6074827901e115160a88a8901c5150623583a1012d14ae1e8824c8a4b0164129451f804a327c18f451d86da2ea2052cb19014a2c3a072cccf198a0394666411d84be047228dc07518a9071e0e3820b028914661e9824884f309e4080451586620eec18f8513864610141f5853c8a1b0bdc286451186c62a02287c40f096914360018d068a0f11e401f450586f633da280c411151913fe0038ada89f303d410d84f18a8e032a275c43903e513a61d481ee859f0f4416744e387ae043a26fc3ab06f113360918c5b0439129621e8ac2893b0ea41bc448f864e2bd2240c1bd028911fe2058a7088fb07a4688447b837a2b7222fc05505a1114623b82990451111e14c8a56855f0bec15744458876282a221c55f16e110fe02a81e8880714ac10f43fb80b2036a1e2c00506110e5e0a88a7d06250e5617b8395029904362ac810c872b07a42b8438181b615c21bcc2fb06f10dee52481f086f30b4c1c34311821a155c10e42d185ee0b42173c3a504a10b861aa830685b705b464d42d5865e0c22169c0030b890b460018cd4859f000c65342cd875a07ba165c4c30bc50b265718601041d0b1656f80030b5904d60f48566806300c409a42c380622e5206dc03101b50afe0188310855f00c46af42ad80623292155c0311a650aa601885d8854f00c46ae42a5806234a214fc03118a50a760188a50853700c4693429180622da2143c0311a1509ce018851484e300c46c6426f80620e02136c031196509ae0188cb484d300c423f4267806231e2132c0310bc9094e018851e84a300c457e424f806229a2126c031148d092e0188606849300c428c424780622bfa117c0310a25087e0188510843b00c452c421b8062146a10ac0310bb9083e0188a5c83f300c42e941f78062175a0f9c031080507c601885d4800700c40014051806201420f7c031149504260188108821f00c408741ed806218420f5c40f151907a6018851c83cf11cc112419b8406066a0f2c46d167d075e198832f0335055e2028157044907561a085b10a89072e2088cde83831344663823b09a506fe0b281fd02cd06ce1f683f30331063610480ba83130084076417782ee35f44e3417787a60f5c4ed417585ae098a039c07306b905861e9810a82bb06ec0d04159836a06240a24135972a34ea099c46d0476364208fc171065215ca07fc27519a5036e17d851c818f0e7c2a58a5e817309d467f8cd7152d02ae1cf8b71155a297c068848703de0ab40d98613055d01e62368226807f102c2034031806200fc14c80b900f22b4454b8c4b018e02ac06d823303962eca055c03f08ee00c41e782991b2e13aa03cc0b9007e00c41e7829908ee13ac03c80ab04460b840d38b47035102ae01f8a9700f200fc01883cf053211dc27582e5015501e603c803f05d60bcc61940db826604d44ad83d312b9031e01f829919b232a203cc0b9007e11dc01883cf053213a403c81dd03b20bd412681f50452295c0038cff09fe114c1d1830a817300fc23b8031079e0a640fc84e880f32a5c01f405f92f60f5c1ea8974807f00fc02f8031026601c64c583d712f100fe01883cf069a0dbc01f4041849a2faa01fc031079e0d34038807907ee104c208840d03ae066402f813307f2064c01f80b909a20a1c020891712fe) (q (ReplayFast.packedGroup 6 0x27e17c82f7071624b2047c3b70e65010e0218733002229e439983b3076a0be417b809f104200441a3808f030e184c4b4409f8086006405883f1013d02ce17c82f706c901de1f481b080871ce41c480430e660d1c2b1807700222c44357835d165101de2b182f905ee010c4108881068e272c3ac89d307121ccc3d580b3015218cc064863f09de273c235849b092a23746a58ba5085e18741848305018a01dc30f40c98c661d641a382f905ee2b5430f88dd01920314314861d04fa04022b1c2f905ee010c4108881068e272c3ac89d307121ccc1d089cf09ee13bc0c387ab016602a431f418785f20bdc1a389cb0eb2274c39983a1139e13bc27b856305f20bdc4e789d1066a132c0c3456380220be417b834713961d644e987330742273c27788dd07fe1abc1838191069e25a40d6822d0ac515161ae830a871b048c32f40438e660ed4021438b85ee0be43d589cb0cb2274a1c4c3b50e65010e39982f905ee19fc358800d00860ecc4b483b7011d061e34389c8811f0bdc17c89d1068e272c3ac89d30e6624b4047833513920fa435383a10361023e3998b2f05ee0be44e881690d5e273c0c3899111ba09141168b5e808719fc358819102fe1ccc17c82f7074a0e24198804307e222044e8899107ea0edc4968123011e073c2a2438995ea0e841c4838d0716188435746b18e660be417b83b30f551abe17b82f9139227441a389cb0eb2274c353c4cb139e13bc26184f70e691a1e26187348cff1ccc39c82f705f20d1c4e5875913a600bc1f483b7125a06c41d0865981f613dc4e788dd09de03d432c441f8066190220cc4190e5a1bbc20e86b08833107c35384190d5d107e20f841b0dd9023e09186870c46023c33f47618502133a3afc2f9141910c6205832f08611d7617b82f911ba208408c865f8226197a3acc0b90eb11d6e62f81a88bab00542ea475987e21d5e1f482f905f60d344fd473f881617ca32ac4c301ea19521a3cc41068e1ce61d9873385f20bec4fd434785f20bdc17d83471882271a1a3c3470cb51cae1ec834a868f0d541ec83f1068d1ca617b89cc8cb70bdc17c89cc8bcb196426c865a81c303842f284aa8e4f092c582837a8e4b0eac116839f17222c7a390c1bd0bfd14f629e83bb080a2aba2aac43b0aa90ac611482b104491ae629d85c482f705ec0be82f489eb11a427a84968b7f0e8c184419584ee307c0fe82df0d7206522d3c5a70b7e1c6e6758b0518211c6605e85a087bf03041ef4715874e177a389c43b10691c262228d5314151c1617482ed052a07340d1470183b21bfe14782f48df708ac12080ac8def10f410a4127844e08a4093827505d208fa37acaf316051ba61478b9b05e91aae17c86aa858b016c1b182c48dcf048c5db46e5874e1b8e25d85c318491b861d3839f05a519ae1b186148aff0e9c68344f9887a28da229c24116da04ea1e4c5670ae22e0209ac135162506fe0df822487630b642bf407580ea2b62160c2c108a6317a187c30f07920ec222fc27704fa02b2214cc0119e619ac37283270dc20e6c373839f0852117c407805504e6347a22fc66b19e61b94370839b0dce0e7c21483270812103419a84f9075233ac22f85a9102620243b6854f048a35c227cc66b19e61b94370839b0dce0e7c2148409064e26241d3845f0dc510a617d896d101625c4214833500aa044c308879b045613e405e89128dcf19ac46286e5064e33cc4638409081a22d467585a90a9e034c2d283cf069a0dbc46188cb10b22c62370ccf30cd61b82372ccf30cd6001c184839b0dc325bc370898308122622370c3a70dc22042302c1230c091b8e05e87fa8dc3015416946df86de2dea335c4f3130509be17d826e8807100c01e444988760f4c2244617841203e2224c66b0c2e112454d46dd873e176236cc05d10f51b5e21e82528da32dc454e8b1e8d9f10e451b447d80ba0be423e46cd89de0f5430b46cb850630a230cccff0532186459c452585f61492364cd051a591b0e02e85548d830f4c6964105845a2dc42b385490b860e7c69680d1020a036a123c2f900ba091a35bc26d16791ad61a78a9a8d5b0be402e81e88d57016c0f444319b0210c20ffcb59092d06fe0df822883f707ec0ff8ce88d3b038454481508d3306a46508c4a8d2b089c5e981e68d2300ac209832196ce0cc419042c585ee0b12266c059099915ce09b85728d1b01742cf451f86da147a271c2f909c519ee33d85fe8cd70e7c335412d80ba04b2344c05d1915070608b81c0840709f410145d78052175a28ac01f0a29071e00b81c6888b0ce42224159801e0562290c4710a41047605e811c8883159c22042ad85ee0ab2134c2f904d11a0e2628467092a0af46aa4681977a058a33dc0170616124c22d4645817a009c12d80ec885b005c2168b5685a70bec16944f38012160a189c40918b213146c04035949200d418944bd80122d4201aca450a9a038401a814e859f0bec21c835300ae0b3a172c1ff17ed0a5e16c8b488407080c25e41b78c8a33fc23484f3092a0a040db4207840e11920dbc2b9036e0bd414b84e503520b945a442a985f60aa233bc93512820d8c4364673881e0ee418e4639964212ea223c25f077a0fb4056847903322f0431c84bf0812315a05cc447017232a211cc23504720bd2338c00907e20c8a337c471073119b630b8d850cd7) (ReplayFast.packedGroup 6 0xbb417882f3038e098c11f80ac816b010c1d980b5008502360008043158a01ce03983bb017e00a40744045808a000406482b7158a065c08c8042808b010c00080c9056e2c946618115158a023401982f9127a00cc00080c900862c943af827900022d5c021804501920adc5928cc3158a00cc00c845f183a075c06b81fd0c9509e6000804301922b145928b57011a0114019802b0826152c2c68475085a13dc13c42b7830e2caa151c7a50f8605bc3cf420d856e13f2042c0150109081e5328d9d08b1073615c823f05e6073204fc2f9133a23b44bb87b9127605b404f4163800a005c5868196803300040b1801905f60bdc39589d682c7006432d4091837a19ea00cc01900870be417d89fb00670004601401980860cc419380010e56006417c83b3164a02cc0488609011a06642a583ed071e143c5018a0d141e1ef44cf80331279024600c804306620ecc04881970233152c0cc40918002073c00c83b301661cac17c8091140502ce59284cb09a6103c238827b016612fa048c16300020ecc592872b05f201940488115881e11c425a80b387da1634004866e81230e6c4bc8a0d141e23c42fc899e811b02fc01480e900e70fe41f7853c80cb0ecc5e0404380021cac032801905f22d5c5628305060e0e8429084cb058e010c5bc819680cb00640328c4108c101960e7801900020be4230820708ca082c10681c7158a058c4bc85730d421aa43128065106a00546734033848a0b2a00cc001065e0c1c00285828003000417c82fb13f600cc1518033033200cc64280b307de0f6c00082f705f2274c00c83eb139e22043b4876705f62374048835b139613dc27786f10e3e1c3c34d8375011a048c187863f022a01cc33a409180020be417b88dd0032220441081190eba044c334808d0122187c2c2866081670ecc05942c78832280a06bc2f9057a035c261830281af035c38e42bd8f7203d4476410d928224ec261893e816702cc05ac3eb033102ce000810d05f22a44151831f190a19cc18e80b300121014265839901f60fbc15e80b5127a0be416383038f7e03d447a42c782461a3c34b84a103661a7a05ac0190c9a191c05a80910c3a332c32542bd8032000417c885d0efe223c44a88690caa224a151c2fd178104361dd80bf005204345588ae1063d043605f83bb05460bf408642a38052144a13cc2f9127a1ef4508831711e104361f5839281af035c34b401980320004399407b880a01ec26882ef0502303a03dc4050c2201ec24a409f81ea192200cc2a31572295401280190aea027c0868278813f00041a38759013d0a8e0008b8d06060d1c5e0427985f2000417b87ab125a06641ed809f11ba0d6c07a88210232044c321408f88f2023a098c025063d043623c80c1157609e411240c588f2030403e40b58c8e023432640b3803e0c7a000c3091b260d5c00080b305fa0c7c00f802500520d3405a83d907de0bec420889d128e03141ae40e195820fbc25e8a5a816700046c98309021a0cc41aa82fb152211841ab834d07b20fb41f783dd0d762ebc61782a3068a0af424f840f080e119c059889b114213bc44f40b38a120b1c05986330c5e18f431183e5078e0ddc07040b38a120bec17b813101661c2c381837d07ca0f1c1d742bd85f60af444e434585f618fc0628840857b0b1c15e8703016618ca15ec2c707ca0f1c15e40b382620234345869307ca0f1c05942c78c6e1c1c046868e857b0b1c385862f02620af2163c2c70c7a188c09580b2858f04c40468693057b0bec51280b30e0e129c25086d516b21c32059c50906ee02ca151c73b0e2e1c8c38887310d3e190428583c707ca0df4070410d878a0c7a081c8e111d213bc472407b857a13f2000c30907120d541ab82fb05ee2754411838b05f60bdc1a283cf06aa27541ab8309069e0ffc15184d50d760fb41f78001089e1af434d85e900f6183c33a810309c1000617d82f71046000446f8119022601b433c853709b60432151c2f705f60f3c41182f900020ffc4ed8719053224bc08c88df022601b433486670a6e14e42ac85eb0216113c22682c702460a8c1bb828d0b320d9a1a2c34d06130d5c620836b068a364c1b7811905f60bdc4eb882911c60e445f2811309ee0c2433a436f86ae0dbc1fc836b05f60bdc4eb882911c6221c05f8119071a24ca18bc0f5062d0e461d0846b07210e2e0d581ad180a25aa1aec1230c450c5e2f28652830f0014586403387d22fb4019818705ee0be417e83e905f606c44e3418780660bf41f481b100660c5c3ab40e1825602ca019c0c9068e0be417d83e907e200cc1ae835701c20ecc5dd83bf078227dc4cd89ff12720914230841916b21b6c369841d0d49038617c82fb05ee271c27f83b50d5d00ce1f983f107d20d3c0648759068e0e941c583b3177617742058435077e0f0421b845d0ca213041a682f905f60ffc50089f913361edc4ff8939048a03842558033030e17f426c844a87170fd41f480c90eb20d1c17c82fb05ee0d741ab89c713a6272c27f83b7013e13dc4e7892d009613bc44081230d350d761f883e9068e0d341ae438987b20d321b2c70517990c264f789e309de27aa019c63b00661baa0c3c41f0de503266c98042818b227405487c6811f030403e845f051e0a545e58bfa80ef04a417a40438e6601dc04780430e661d641a383a10766))))) (q (q (q (ReplayFast.packedGroup 6 0x2c7c2dd85c30a86157c2d183250155058605e8a7105322a5c150893e825b1d245388299152e0eac150404d8b42111c096846f0e7e058402688eb018202f454b87b713fe350c0e783ad048a03d434e404d888e1684096873f02c211bc0048007018202f454b8cff13fe350c0e781ab075a09145b0869d009a0e5a0b0c0c1138d04b622385a10536058407b85f308de0d74003812d079201542d585510b8610bc6b188f510720ea46b8829903ea1a621aec7bf017a0a6454b83a70f260a860e783c485370cd454185a108d203dc05e8b8b071105862d080f7088e058427987490f5605b446e82b902d50586004800709e62a0c19a8749069e034c5c5804911ba208405380550226058410f428d88761f4a121c1e90791074e21d89e283a30cd4189412d81b60f22087c381161d03de2d080c101ee1684223829b021e017409684ab058a0c9c26085d8825b0f1c452410f888e03dc14d805d021e12d402e83c7110a01742ec839b162e1062087c0f70956168407b84470536017410e85570d5617842b884d507a604b425684df06ba043c15084d902de2dd453181d303a2090c14685950842167226cc0f713ba2a8451a44ad87ca253214dcd3d00b207a42b88ca3140503de2d080c10b42111c07b84ad0536227402e83d3063a11bc45744c18736320a256c29b111a02f44348a99062e11bc44a4317855e0c5a14dc0bd00b2000c2d684ad05361c541e984d908de255a14dc0bd1a8a2a5c0e7829a895b016400185c50b5a001c4fd842f08de283a07bc47701ee00fc44340f78b42111c07b80bd095a05b423f805d000617144eb88e312660ae436089ed159227aa256c47f00ba000c2e280bd13ae0f4c3d788e3126603c426f83350d8213044f6831313d505ae23789d081ef00242c189cc81c72d2c12283ad0aee05ac25680e301ee14a4281450b9656001458a450982da2dc227fc3ad048a2eda27bc3ad048a17b2275c28909b70f3c08743eb874a0faa26cc3631785134e54187ae899b0d3c58e44c188fe1ebc2e78828897f16cc25d44b7887622a2040cccb010112d61e3889889570f9450c44a7958a2c5c1cd86b4893f0c9c01d40c7845a031a24ac2991765121602e80590fd111d6054832902e211ae609821e88cf12ec230c5c30b560e9c655445d881630b2227c35f0a09113664c857e888f300422341f5848207d2225ccf51a59111e23b83890ba50a760f485710539110606d857108ee0a6467f8a970356073c14ec15104820a74111443f98a22ea41e7835f14ed02860e780a0886f0a1c2bf443582de30da217cd5b160a2d0a216c39b1621107e02a80590fd910761d683ea8837091468b4419878e036c1e4878088070f7456043ff9696048c686438f878e27721c2c38f07090a76115829c87fb21041fe8a1887130a6467f8a9705822ce20a7c389029d0ff602a83c687d7091415343e580b20f1a1edc40502b6077411c8222878f07a468843c5848a2c3c2b784050b821742181c0bf0c0d0a96120830281f7004407d4281887a0a920e5c25d08e6079c114839105020a543808bcd03950f0e21e80c8833b1b2c0ce43c18e0216221dfc35b14e906fe01380bd037d0ef60118a6087730ee41c343bb8dea2be21dcc5c1041d0ed60f785af04990ebe01381df04c22f8c5cc40c980b600ca00cc0c9077211c463583ed00310e4e2d8821c872311cc25b438d88e60e321c7c5c104350e3612f84b6871711c4203438983d215c21bec1f1164607e2000c0010ded0dee0008592826b000409a43778002100a1b7c00119350b2600082c886230004188436b800216da078c00101e10d9e00084ea86bb00042664347800210fa018c00100610b0e00082c2821f000408742a780020a9a1a2c0011a250a7e000829e853b000414e4333800231c2132c00104c90c96000844086470004627422f800208ba10fc001043d0876000821c8437000410d421580020852107c001041d07e600081f883ef00040fb41f3800207ca0f8c00103e1000e000800283db00040f6405180020142084c001021104561de8114864310d41fe8a66863b0e9c1bc43178ae22c3a187c01f06410b6e00082da8613000410a856902da114c0764305800232fa064c3b301910c0e68480ac83d300040f441a39662068a17dc22b1971075e12281d685f305bc0eb40ed82da075a073c0e707ea03b217bc32906f50bb61d38726837f11cc12e81be8597000413284ef069e2c2424342c7881e0cc400f83bf06450af619783c285730eac1228d7115122d2a15bc09903510a5e6408279852a1ba2129c3a50665075e000856c81d30fbc0744115888e0662086c17f003a2dcc14b815e81f715d455c40d780021212064c575064a0e4205ac1bd19fd02ce0568bd31665029600086d6813f000421d820e812b2bdc1bc4049991a0122046c8a514060d8c4ee404580020252021c3ab001229242a68a45062a0d7c05240338002094a00cc4b51a5612fa000c00105f200cc3944001808600641dc8383000202cc08a401980860ecc0008043164a0adc26580b50dfa0114562808d01f6032400c809f15ba05e40cf8cdb0b8d027e0008043008a00cc562808d01f60adc59284cb016a1bf4064809f083211e40608bc10602101c18d800a803300cc00c82f90d461b1c362864b021a106c15e40c98002010c592846108ca) (ReplayFast.packedGroup 6 0x11441d7408b874e1c542d485c10bcd01fe03f89610b4214fc303898b0f4220441e88057045e0de41d3812d13120e344c1407f84b604dc2288989131619ac439860702ad00864be830d06720084439808b12360ea41b2896100fe30c468389890aa6106a1b2c5a1098e072c4c4408b804221cc4be8339061a022c4b0807f180230c4408898900a61132045c027026e29844c48811074e014c286402192fa16844c58339061a008448d836500fe30c426a8367131100862d0898b067225f4186808b004201fc1af8c31150a26221d7c97900b60d8c295898a86cf11841b38984872b310419c830d0dbe0e5403f8417085229c42c585cd089e1b7c1a683a307de2c4425e408b8252022c0ef825b080a06941b485b904490d961de827d98820e520abc36515a2077c1d7829706d209f40ab436584b6077c574836902ae09f41b244d598a232bc5d4439583be008c1ca44cf98ca139a040c01506b6070c0408b648043008454384ce85e30ba417881e317c5024e0298092899f0d3464f80e8898f10fc23085cd03e51316206862a847308e461543b5800616d41da8343131502ae0558982893f103453840938152024c11741d180220cd40e885be871b10241c68c77023a131c2628c86839710440e5407f92f2127c03f442f8b8a10ba260c3d500aa0c7225ac055043512b61aa872a89570ea402a850c893f111c62085cc87170f54133411b83e6170c1d48b070a09028609184f680ff25e44c18961014225bc223898b00fe0044559891b07521b8a03fc44713160f543d083290b4a246c67787a102e20ca423881cf17c601fc52a8607176a204402a822e80ff1e84439838b10220d5c5bd8a61023601fa1cacbab01f102864bc896f12fa2584060849f0142298443989831022002c008838b0f41028624f80c10a7e29844c187a110220ca40b8805518c211ac1ca835f014e028224fc4470aea31044c58987130a13bc107860f018a2e0c09743b386520b421b8c43d0fb5025604a824c816f017406d404980220cc400f80b700910c7e62581a8860310f4513406588762882000c001004a2ae4032830106e20ecc18f42d784762ccc06081e505ae0462238c171008910660098d5087d711d44bc43e784d2267a1ecc9b9087227021dfc3f30b190e0e4028311117d00061ec800080e7015401940018002224403980c1002e11e404b80b30172124c283820b0e120822150c83b087220ca093c7131065046608b841880e70f640398001112101ce1ec80010706283c0008119070601cc49e80c10542052c093828907d6136c0cc42a18766366a08cc00107b225e41ec8001061a0a841c189a3082604641df859087b30ecc1ec8198854311e401f8001054201cc1f3892288af02e44584445818a13ac09743e780b207a42b8899f048a298c501405197fe2f441af805084130a7c10a4127818211e409340fd9ab2083a05bc0b705e6082407e83e6870711c420784068337003c5fa400181720174000846f0065000605c80008193051c0cd8148800300040608479002e00fc04b80b309260324222820b802e06f424084570033082c232400181720304000840f00320e0c000437781ea0dda000c00108de1b0a000c00101920f6e21e8a4280030f6c283800100b60ce424f80731ad200ca000c26d0002262a24fc24504da0004355857114c628da23ac43d131511be21e88b088d309b400043db85420f6a20ccc6705ea08dc1478b3285930b244aa43db81720f6a039c51500e50f6e20c833907b501460e78050888315e426b8169093d10860de81a4883309a401943db80b61b621e2c533043d0efe01581190c620e941cbc241054d092621e82488717014c23a438983b20f6a103c355040d0e060fe861683f70bc40fd432188e61a520cac40b0641054e0a9819486bb077438041638022058a150c41315c901fe002807e853b10241c541bf887a1a2209bc411037d010e09b804285370e7c336412b8256156a137c40b064210c423182f3099d09a621e89c084930d0c344835f069e142a096c17106522ed452a40f7824613fa055c0ab088e010c4bc40ab808633bc07b80ab00860f4c02e804b09be25bc16389888157010c05587a081ef010c4be40ab80ba07a42b88a99171100de07a80368087111c2d0812d0156010c07b82490ad603044fb88f9152e20f402e8cff039e07a40d585670ae22ab45878a1b19e22872124c4470b4202ac021805503d2087c2b385330ad6030423b89f711f20a6467f8a4f0356285c5568c3d143504b60558043088e16844a2847d025902ae055805d088107d6003816a83b70f4c0b5c24f161609220b0c1c3077d02ae2b585a1008603dc22384d511da02f449d8a71152e073c18b8a07154227241d48161015628120b0ca9703b6078467f829908ee33c461e82390eb6088c25884f481c7146458585d88087010c23b8299152e33fc0e781ab00ba0a72026c3d300ba0932025c3a904d209bc19384c080871684237804d01ee111c021804b018227fa025c5a1088e03dc0268043025a23ac071822d048a34545af816901821edc23b8a83066a012c1c4412d817a350a071c0c113f9010e23784d50086284c6b188f5015613cc1d4816a80871354279812d074e058405580071176010c2de842f1ab616a42d685ab073a153c30085230792038a055c22d073e)) (q (ReplayFast.packedGroup 6 0x3004559808880771404028803b00da014c457840d14e20672029c051007601b4029840d14e20e4c1d381f30b860e1c2d5831500660cf4448405380a200ec036840d14e2014c00a80810e120bb2029c58b00a60e9c12881d880a70e9c12888350802014c5248a0d0dc209f20ecc261006501b62068a7100da30046208089811207644368361023507660ec811b0066014c40341d9863a014c0018d0703070ea44ab408983de30040ec403b80a202241048273115e1f6413c8081030607cc01986ab0076281a13cc7d9146a09e419482c5107109ce02882730726229417b878484e70e9c02c81cc84130a64305820904e6016402e889484e70c3414583a909d209cc143808d06521e1a104c3a70412016402e8cff0f0a0bfc4474209874e07343c283b311490736128835705a10226028815b180231040e688af0fb20824019805300760222104c343063907be1b0846683b315fc230800300a6093425d41cd8afe119c001814186c2014c126405180a20504443415b871231040ad414183a601440f7814102021a4444e81d9039a21aa0eccc41010212120e6c501115e0d841d5820f0b8206144588b631121061660087ee828305046208393006505061b0803280db04a420680bd004e096c036818507820592028c05113ae01440e6814113de27346bd81f300b6036a0a0c051039a275c62089ef19f61492028c1d30a0201440e68141048e08220a0c051039a05040cec059014b290c0528a0e8283040402881cd0d22104c2c58059028235a44ac893d12aa0f4413388be82830eac26f85e3000607a416985cb0bf6159c10a8141087a137450184a9141905061f18a370ed61f6c520842309860e741958526820300ac2098587017a096c0ec80e70b361a440ce4051839a0144209802b17fe05041da802b082602f412d8100876b31044a9805900660ebe21c895880a3104c0158050839b127c1d781ef0712275c5388411039a0a643058932839b0a7c2e289eb076a07344e443b58bce0eac4f641cd93a21c9446e415b88ee29c414c8c01152e33fc0e6815b04450ebe1d7838994e20a641c48a96875f310423b8618872b0ea4612424d849a21221c9c46f11210e0625b889086cb000c1b240b7816e07ca1b6c05d096e00ca1b4c35b03862e7422c4367875214321b2c5ad085d0d8645884391151022e1b1808a86af1ef41a8c32914050d0e13c8a34807707cc2d5852f00750c7618e84391802213218ecc0110ad05ce3f084390fa902266008846807705cc194803b01122b7a181c363141909e6194827885ff06ac1dd42e593f6289c15fc36306850ac602a87ea851b15242e1844a850f0a1c2d685df141d0a2e186894f0f2e19dc15f427d8bbe23c2080c0e70d960402085c7a10216204213cc17303eb014c0fa410b882600ac085426180a620d2085cbd102162ffa126c43910a1086621c87da840b00542ae41f5815211aa0e9c02b16360fc458a40c787a6031a0c6c00112dd019603289fa8307283c21d8a3a82ef074c4e6416b851a1ef209ccd870271055e1d481f3049616ac130413982ae01044be81df004604a40d481a517c603e410c81ab040a018c17a81690306093409c8b650abe165c0fc41579a9a055c020800719f206340fa817704f205ac15489d084f3001c0b5874883eb01040ab818d19f209e41ea81f50dca283a13cc1570082063467c8007006a0bb450a418d83be008c3848ad116ca09e410c80f900c62fac0c6416b80ba05aa0fac05d03e909861cd8d831905097e1d383a9100d09360ef8023031a03e2123c30113f50086010896e81bb03d406e821a847f0f4c02e831c84070ca431c41ef88ee31d20edc3930491072e14f8c9c82af1b7c13e401980321a020a0c413066219c453d41379a3604c6089873c81c30db460a8c9f02620bf453782ff01c104ae6bf868309f9042e0e7835f0125034e198851e80e3008406085a1028211d4038887306c6016c01080c1076901c601080c10a7e1e8409b814112c22324038891b01ea017410d822f0a9e14b42bb8d2f13120a744c140718042021c09b814108ea0ce44b0898b0ec6034c181881100e2015c188811306460a24145821b049a16d459985470ab20d841a0822b0196042c1a880d1079a04aa0a0c0210c4e25e209bc021061a04940e58979026e21cc051805b06c605040f7413780420304186853f02ae1e8409b891b0282232412082468397189c010415783be030455e8479198213140ab8369001a080c0d241258182072a051c0c108f2330412d8a570562306c0518125047e03ec08041378046077c0af845f07022a9a096c35b0177070c5768bd50109022e02d8251192a0932037c3f7099d01060948023157a077c0d28be301f2081403780bb00820bd203fc1c306b22d94172808280db06142068261179a2dfa010c97d004233bc03f8873024601b453f897880db21cc02c88c918060d3c1ab881102260874084853505122bc4036407f804233bc4be807f009625e203fc02119de0e544be403580ba001c0ed402192fa00844bc807f12360ea401a887306c6016c252898b08a2090437340358752168429f898b0f422d8c2de8a491606260c01a8c31131100d61d48b630b7a292458189830a9a18541af808b12c2091401a408b8046077c5778aa30242340a03fc97900fe21cc045898904be) (ReplayFast.packedGroup 6 0xf408f80e100e5047e4ed89d504ca276201ec1ab0b2e085401e80bd14a6042c191403d8b2e00f4004803301f2042a01ec597061a06cc0f3803d023e287c1328a1680d701d460281b50356300c1a781af04660bd414a81a9039e02642cb821508e214ec41e806b113106ce3e487c504ca1f2a016c415080e085c0058ad30059030e0da80c305e906265d18075002e027a06cc237002e061c0da8aab05ea0a5412b8229168a122201ec1f1149208542918531065205c45968b0315be00f412083a50b1e03cc06c889d0312251a0ccc00f066216fa0c6c23317e5061e119818f028d04ce19785be81cf0c9c2df409f8746151203ac0b900ea005c059822b08f2030404b839b0266061c0008627031a039c04f89f311ca20ac4e789e514be01541eb835303a9027e000862708f2030404b839b01ce027c0fc85430b46297c243882f09de209a03ac0b90c4e01d20c9c017040e0b8420381c7084a119203ac017016608ac23c80c1012e0e6c0998187031a01d40cc84790182025c1cd81c5087a064c3fc890906a612fc0df419380ba025c1cd81670aaa212a03ac18d002e02cc115818700ea243423c80170182025c1cd80b3045606cc02e818d02ce1554427418d802e02cc0998479037a101c2408bbf038e109c232407588f2030404b839b033a063403a8192833b13bc21c819c80eb11e40608097073601d4483418d88f2030404b839b02ce11a441982a1031907164798167106d06ce47b81671075067663781f88333243c0b38854832720cc477816782ce12d20c5c1b5031603520c8c2010af503460898bc103320e6c1e780d105f60c420c6cbe703f1061e009814b083203140dd81a50d6608cc14a8c4b03f6078a081c8b306f6229a06bc88901ad01d62778074813f239446e88e1020601d62ed809e809f064455a8d35066a2a0c03a804e830702fc5434175865e0c4a0b3c54714bd059667d89ee82c708643e9415f875e254a018c2450061056e4218439107d051614a86fe827306d40a281fd034104c62328bbe823f27643e489491452047c50d4129838a0512092c2b3063d039e073843b087a27a2085c0590561040602a82ac81fb1b3c51840f19ac22092073c9cb0872274a072c8a7147218144a840dd844a05d411340b782d20112055c1f10156083a056c3530d1902ae2e08a490e3502962e783688147024c15140958c5a0082049c13900410196439805112fa00844b0807112de0144045806500a200842368093131623244bc83d5012a30044084095862203c41448cef00f9024e02d88c913160f4423a833906f2024c1d28a9507c2038c253801502c61e8468d881102e204c2049c3d1000602542e285b5000a13341a040658126019422389788127232436e8986811711fc05585a080cb262c1e18979188230042e6806503e502162df84af030d0196161881080a70d8c049403b86b62bb40e1808508b60ad427d4021807614040104051800200aa01dc03b031a00ec038402180760084439402b80e225ba010c03b00e225bc63a803b00561a44010402b807601c44b7805308ee01441f0803b00be11b4202802b03a60efc37e83f90996064c03281230e9e1d344c484a10e95019648b80651229014e01d807100a6074c4b74053874a00ec23b805100be0fac0388053077225aa029c46d099611dc1f983a500a20f8401d805f00a60fd4080898904621d3c3a084a30e99014e23b83eb08da090412d8053024603f2029c9190592247a028c03b00e225bc01d8c01021500ee051808b0076310402880b90726017402940a3811601441b6408b80a22244313803a80a71974000888680a300ec02980a508f2030402880b9014624f46b4808a80a300ec02980a507be014409780c512b20f3c1448291097610e44a98c690705014e01d8125007602dc02980a501720a7c2da8a43057e283a029c0a5007600041d6805306720d8c2ef83730b52153c0d983ad183a048c68b87470e86090425183e9015a1d140d884910ec1014e01d8053016e02941d684790182016450888f1080e09c420682cd006617dc301854114060c0c116848280a7029401d80c100a502de222803a814b039401d80a5000204944f640a5807602dc052800113de10f4000812300b60304271826d051216d452b8b33037e0904115834f054e0e945e08d9b073627ac471837b01ba134c4ee40a5814a039601d800100a224ca05bc0b90075029601d8001088a2732029c3ad00a5022602e806d87a6137a032cd690d6d014e1cb845080a302f4013825b02520144202807d044a014c0d285b902bd014612d802702ce0594094858901ce1b2c1ae403b80a200ec0448065188202dc28082990c1622745128947053e16b41d685df13f5019644e806d02b622740328011053e16b42da833f13f5022601d8051011222742808c41014a02de12380b6814b0a6424f860b00b202944a340898076022403280b7999200ca029c25b004e02f402940a5839a0eb451240898076056c60080738b2e01b403987ea80db01642cb803280a70d7413f80e6807700ec00880e500a21404029806d01120da42428183072602dc05241838532182c0c1826b10d5060e1b28894814b2254372889681130e041b682ed112901b6008805900da0d94052406d80b20a64305836503060a1a029c05100761404008815b1882))) (q (q (ReplayFast.packedGroup 6 0x284620859682c331041ec40898142091c6b480a10e1202245078a1107560f540b08d3f06f1022604483da82a305440acc0a106e21ef20a8c0c10f8e028407082190fb21f4c21f87ae8143028414c8c0307ba026a07fc02d088d02860a8815902a2319c050815b181902860a8817d014203fc23d816a82b70a4c2be40ff8e6e2e8c04a40a182a2056c63381df15a206940de80a102d62fac07f8bf282b705440acc02d0282066c3d34151829e05640a8814112b60a6465880b919fe234440a8c3f133606ac4d08aad045a0e7c2b2415982a205040a6c14d12c1054605c8092829f010c0158001011505360218cb110360a6405c8c3f11ae26ac06389bc828335044dc404795b2011a07ec0930042030402040e5805a01c2069c0d300c2039402d8a1081cb018402e889681a700c4019407b81a60382030c031021e3004024830501c20d143c4403180c200c44864061829a00dc087816f00c2282464480fc806300c401b814d142230b40878c4106c20f9407e403181ca053401b8001081e043c018831b00f628243e08a01142a0ae41e38943017a29846ab407b80620c6408780e5006e2ea46008319064e103c0008597049a0d341a480e1079e0bf41b086c900f607d43ef4031821e103c20280e5029a00dc0a78c01188209340a8814101c202f41b0803102bd05460578a3e828303840a080e6829f043c50487090a2e355c1e340e5861e103c1988011029a00040728a0105c2165a072cb1707360cc40878011029a00dc5088c0101a60b845598141078e03920a6c037021e11f427c406182de05b43e84037959a2434520814d00c23104197810f02da102c000803716e217d42b483a50da2091c10a414d8bba1f6a042c08504dd018613782bd148200de087816d006e32dc07a8958806f00042ee810f120228ac3e5894b045a05b407a82db16e215842b3852d0a9200dc06780cb0736018416a80151085052602e843b169d04e6274833b093904a66028c0303560d3c03a40b1805a25b402189e081370d341aa806e810b103c6268001065e00fc042843081070e6c0db89a080ff2d941ac8b5d010601fc058809a824b06b403a41238c6a047e2af80c8823b23ec51185090f8d043e016898a81d700b44c340e7829e2dbc1b740d9829e17bc1b740c982de114c17c40c3872a284205bc02d005502d616d86fb029d02be21c8a4280930cc406985d7009102860dc8124813f306435c8a6c80f30e7c146407580aa0f14536402d805a02d40168299035e01d411d80790b922a5c00382df02722e5c61a4075805a01ce23b81af053233b2035c0130251013e11d87511aaa1024245402d829600b4236823b080e06bc02281bd192603540c78bfa808b08ec236804500e6001c61a814908562d02022c23b08da013c022800703ca01e403584b1041a125a022c23b08da0112039c18b047611b40f28079052a0a3c17a820d1b2901ae11d81e508da13f40ff404f847611b4649800f02b206340a481b916820bd414a825909a101162ff817901920a145a0403d846606445df402d805a005c5fa402d805a01ac0ac818d035e0bd414a81a7035600f416e8bc71896003c55981cf00ea364c0cc804f00e62e8c022859706c205040af812306ce343c4f6404598060d3c5d182150a7602840f985c303f2168c0f88a451492300c1a78ba3008a05a40bc822b013e0e1c05780b7161e24ca05bc9e713e20b2c4fa40af842a14ec08d825f14da195a04fc3cf07aa0d3404f888b058620ba050c841023e29b447e88ff11f2217c05088bc813f0d7c0738ade80e711cc039406b974601ac016407389723394111406b80ea003c04f402d802e00b201ec1af01860692016c03d031206bc5d1814b180630141a781ab036a00b4618818705ea0a540d481cf1896118c0ca806b017a0364110406b829a09341b0814102be07b4075402d980a052c035819f00e602f4529811d00fa002c014802d015e0322016cc051b2608442e382e3005901ce03581cf00e630140d58c03069e364c5d1814b016e0bac5e382dd03c203240af824d06c2050467281ed097203ae0878172816f01cc602806b033e06d40d58c03069e06bc5d1814b0b8e0bd40a3816904ee088c23981e301c2056a039c06b039e364c5d1814b00e60bac5e382dd05c607840648ce5097200b405b80bd1b3d02de0f88a4502a2011405b8171083e00ca05bc1f3016e09141a28778816f1ddc161878680e7073c60285c7016e051a035cc05036a06ac601834f1b2606bc5d181a9052a0bd4119814717a605a4141828500e603ac035815b01c2057c126836103da0ffc0b9415b82ca057c12685a7075214d46568571169629b4485406b980a06d40d781a9052a0bd4119814717a60a0c0758ba300d603843f7803281d7364c07583ef1a4501ae6c981a9180a06d40d7829505ea08cc5e98147050a01cc5d1806b029b00cc0a680590fcd053608d82ed00b221b2039c4b907da365a035cc05036a06bc0d4829505ea08cc0a3821502d2300c28d8ba301f20024190806b0006015441681d70ffd01ae05582ed12ad00f65d18189035e01d400b8c05036a00f40c382f5052a06a46258072807b01d4601834f180a06ac0d9806b02f205a401e81a9039e01140a6815b068e15c201ec07518060d3c60281ab036601ac0a58017019205e413b851b033e) (ReplayFast.packedGroup 6 0x6c07e403180a200f4011803101f9014601e800f0046014418080fd18ce35ac61d81bd0a821c84327813080a300f41bf80930036008a01ec00f003209a40118cb1007a003c00c800500a2015c09c892680a3006440d403d801e0064134801900cd003e0318023007a003c00c83e70037045c00d8c67028900f6007801901fa0f9a007c00f01fa003c0118031822e0a6400d400f8062001400c8923001e234407a8023196235ac40a8495096a044c11584f08063001400c8923001e234407a802312b632c440a84b50226151c06580cd045a020a00dcc6718e61be45fe40198036006402e803c803700c403180190086006c47b403180c6006c6b6402785b2078a00cc02d001e00bc032801901c202da00dc02d00360194011802b0a3a006400dc06300a2009c21e80310036010c123826b13dd014602180051ad1009e02180051ad2009c018800f01ea0f2401e85510b86010c04483a9020e037a018c01b0086091c02180051ad2003c0b68043006210f415c81eb141d009e00d8043048d006e007816d00ee02d4011812d00bd0066016801b07d5001638c80050032018c1f3401981fa009c00b86850032008c007802f04161c84249833715e900660118063000200a438c800507ce024c3278c750032082c0de8721091a2efa002c0630046001438c835b00be00b401e83ea800b00141858015000e182403180510b420f9c1f5803d00bf017469f4051800a182407e400580c6008c002871907ce024407e40058736018c0168005008601444be85d912f10016016839b00c6001412383eb0bb200f4031802300aa02ec41a400580be052c01180010742115400281150829001605f805f080a003c0178425060e0edc00280e90731017e572840708ee00b4031839b00fe023c02f803d1add017e0168385007a017a047c02d004600ec02a805d00c6008c41d88310b02203441b83d5053501fe011802d001e122c22d81ab00fe04d402e805500c6008c0e1883480ff018c1f54077895a008a031cc410045014e011808f01f900f6121800e8047018c0118077007a014c201899507be26ac38c86df124e12ac40d407780a600f401182f1053233fc60088d70eb604a440d4067817226aa029c05300c703f402dcc67035e045c03b405387b200f601e8627004500f6029800f004600f41e4802d088e00bc2cb80db00b20d84070816480a7003c011803d079200b4223859701b60a4402a83610dbe093201ec02d0046111c2e6402380a6016c01e814100c60e0401181df15a22e8c0d28289024e06ac03388f080c7018c029805b002e2ddc0bc8127045615141cd816711e1018e031817700b600f40a08c6700a61c24007816902fa06040ad867d024e0d440fa4063807a0504029805b001e35341c08ba3024e02a4200852d0881014e384805b00c6014c0d281a717b20b640bd8adc80a7016c031843b001e06ec424807f15a230340d484b702fa073c2bc805302ed01fe14c870880c700f40a0405b807a03f40a0403d8e12006e016814e801f006c00780a100fe0f9a00dc00f01fa006c0de8b7302b1006e0508709001f003c00d8ba301f9006e050807f02c1003e00d800f00fe1e9a00dc03d0336006a01ec00f00fe02841ec400f807a0284049808f00b605fc39b800f028e025413a81df00c5023e63381bd034a069c397808f076205f40a1823d0261023e0de8bb880b702840b1403d80fe0284062808f052a016c08c83d9084206f40a180d5007901fe016801b81a202bc00d807f014203641b08cfd088a0364057843901a233f43e9809d003503de1e38a1881a3006c03f80a101a231041b040d1815e10e402d801b00fe019402c81cb078e0e6c62087d3162228b2057c05b00fe028406880a100fe22c400d80d9015e165c22280a1013a1f6a057c0a101b228f403f88b100b2016c00d806506ce10dc1e383af015e0e3451b40d99882006a04ec0a11882060c0af405b814203f40b0801b814202746b4807f0726006c02d843d01fa0f9c03280d913de0d8c07b83db186203e206cc0a100fe006c21e80fd01a60f9a04ec0a100fe006c21e80fd07ce0274068c0d313dd027605080fd00fe02f41c9801b00b610f41f38065013a05440b7890d06de03641168a40813b028403f801b07260b9c050801b087a243405080bd00fe0e4c00d805b087a05641c68251043e0f6c1d385430602034453588508037028407e83e700fe0e4c032801b1ad2028402c8109048e000404483c70139006e03f806511e2028407e83e70726056405e801b00b2042410f82470a862b2c41a83b701a1042602c80a1142205640e5839b162203e61e38150813b1074501829d141d02266bd89d280ff03f405080f901121f6c10c87a10f4e1f4c03f877501c21ebc04e87c7018a04bc14483cf06221e3204ec05501b6130468887d918621f32033c11300aa087c08485330242019c053809c81f30564044c0890a7d030e0d28c81034d026614b81a90132089a044c0c1014202242cb8c41048d02260448a8d081e00ac20480fd017a028407c83e71ad2054468883c70b86017406189cc82a313e450140f9817a02840b08c01188209340af805506ce0e3a044c0bd018203f40508151011205ac0b0817101f231040af4171814202bc6208a3a81f3002418b81cf0cc603e46208baa82d7030405e81510112)) (q (ReplayFast.packedGroup 6 0x30042c1810b008e0274441403b812e00ea01cc097006a00e401680c11ad626a44cf80bd019200b41a980688073025c01c803b806a03044d54039806a03044be89fb008600d4060805d007209b42da8a270f8e06fc1a788fb02da001c5938376807300e402e8043006a0304513859f069e2a0a01cc0c1006a00e406789f68073017401a80c101ed00d601c804f007600d414c8a9719fe29c42368097017a31042ea8c030eb60b0417482ef01de13942598262806b015c04b8034807300e402b8097006231044cf403980ae025c01c8035806a267a01cc03918061aec1ea803b08da015c04b8063011e0a7c1cd887d0936312410982b68073015c04b804f12c2236c4dd8039133e3004601881f069e049201cc057012e013c4b089bb11b60f4c0a480a1103e271401c87a9058e012c4cc404f807611b404b8d6b035e01160278045080d013e0038c3514e22a5c14c85c902a6013c63f4057818200b402b805f0056022c087405f8086017c02b8009000e033c06280671412160c4e9405f80ae00b42238c0100c201b40078055105d015e01680570056019401a807b12f1015e01d846d00ae300402f8ac703d6014c06c80f100c5017e02b8c010012033c06a800f00aa211c2c180d91059015e01d800900ae160c5648007018a036401082af13a1015e0678007018a280a01dc097000e01bc02f808900ae032c04b89bd007626cc052895f073e30046018c0500e620641a781ab013e26da052c39f012e08b4052899f180220642b28d1c814b0e7c224403b812e26f40038c4117ea00ec4cf895f018e206202bc06f00be025c4de80890012160c1cf8097014a015c6188996814b025c0038d1904d602d42e0899f096a30c4600881c8113025c004800711aa160c4678c31016a236202fc007018a02c4044802d00de03044bc8043017603341cf810502da017c19987c1141220ec05281d0819b00245028583019a273a05dc0430176035615780208177285402f8a128163022400380c511e100ee658803a811300b422380891802030403780b1120a1fdc1ea805505760e12058c009000e160c618802100ce0abc4734089811201bc05884f3146502c60378007016211cc563806713bd02c6003802100ce0abc4f8409b813a22b2044cc0100de001c0448473158e07ac048806707aa02c2044c02d088e0e7c010809101120d1c1ea83ab10ad01be00380d5013601bc016802100c6031405d8c011ac20d1c40840bb80c615a4016897902de02ec5b888f480df026c0038097018a267c62088d7010617041cf8091169a30641e789c5069a0a64037409b800e019c06d8097000e07ac4678083018a0e7c04885c1133e30641e7899906960a6404d40db805a07ac067802a81ab025c4de80cf01d5025e06080090126319c08b8d47035e0bd414a825503ba2f24111813f034100e602e800701ea08bc04b852d069e0c1c1858327073600e408880d481b30ea405fc3d5017d035e1cd808e819703144cf40a9890a003a053c05d00aa208203ac059001d01a649288d30226015425a821d045e01d42a385350a5a06ac03480a70bfe123c11587a5019603cc2f8899304e202a44c940d581ea362c10d40c99746205a002c005019103460028122819f00141be4035800a00d2066c00502ad031600280e2817f00141dc404d800a013205dc00503ad02e600280ec816f001418440b5800a0bb2059c0050a2102be00286e48157001431a40a9800a12ea050c005055102760028344812f001428c4095800a2a4a048c00504cd023e002824e811300141254083800a083a03fc00503ed01de00284e080db001408d406b800a119a033c0050155018e002821480bf00141c5403d80aa00f202bc0050555014e02a800e80a305d40994047800a0ab2019c00503e1008e00281f8804300140f9401d800a0c1200bc0050201003601188b1008e005c00e8021001a00cc45683d706d60a240288b32801b008c00b88b1008e0ce400e802111522a0c006834f0b3d011e313889080431afc010403381f60072013c2f51b2a08e2006c485001a2d9457681fb004d0076019801d10f900ce00b8479153d0076002802d00ca11e406083090f09006e002802d00ca0c240fc811f0f01005e002801b002e21f4016806508f203042a088ad03f2157c5b880c910c1006e002801710fa00b4032816f00660174313888e802f00840e08017082209741c84017800a008400b80b3046e08ac0608479012e0e6c02388ad022e008c0008103033a014c00d825b04aa05ec0358add003a07243c188a30652015a029c00501ad006e0028021002e02cc0608479012e295c08b810d15760e6c1158047115a008c081819d03f2014c00d88a280af001401080170166030423c809715760e6c1158001008e22b40118103033a07e40f88a4900a6228c0c9808d15bd014e00285a30a862c043c388650406033c1d2864510d9011e16b8020803b045c0bf801d008e2dca028c22b08ae21f4002819d073606c41e7836b0512295c12081f9042a148c2af802d00ca04f40d581a2807b001432e403180ba003a011c0050d860f7c4484019805a010c032400f80660016011803d00a6003c00c8023029a003c00c8031132a01444d58005124e014c01186651542206c4df805700d9014e007801900a609a2028c001006200644ca8023007b) (q (ReplayFast.packedGroup 6 0x40028017002a000c009802d001600ec0068979021e26141678810801b005c00a800f0026002c018804100c61ee43b887bb0ad210d2000c00f0026052c008806d002a020401480010019001e02087bc80030004218805105aa09bc248846d0992001a006c01300320f54011800f001a11b400d4011801602a2007c0130022011400c83d500550036048809a8007002c0028001002600ec016802312fa000c202846d061e01fc02085b10f6e1f2c1248001014600243e440038002000c00b8015009e004c011802d12fa00ec1f0814b007e065c006805d001e1f2c3b980a307ae04da007c01f0025003600089f7106205bc02a806e80070004009802d12fa000c6648019111a00cc0ed889880070004016897d010e016400c80030b6a27ec12480f6800b0004009803b001e0034010846d001600146648c990b6a00d4000889c806b00041724005802600b4032800f00ea00e4002888f0076225c01a80af112900d6009803b112e00b41c680348073004c016806500ea003c01d804d047e22c44578281000a21ac1c6808c8043003401c80230002003c009802d00ca00f4116800b0042018c04e8c9900f2223201ec075115900e60078013197a018a006c039002600340074039809e00e42398013001e00b45638071000a1f3201ac0d910d1006e01083fb003500be01d87da801b0074006402b81ae2c5a007c013005a00ac007802f0016010c01a803d139900d600589cd000200d4009800f00860044022802103a211cc35580731109003e0058041001e01743d54035801604b401a40438002275a01ec039004200f4355877c807b00440624039802600e4000804f0f8d00e6005803d008600b402787ab0eaa1d4c3ce8021019e00e2021c03d047e013c01d80430f161ed43b783d101221ec401380ad0f59010e02587ae807b013c00587b30f7e00ec3f083d10f1e02443ee80270faa0b3c135877700b61e5a01cc3a70b56170c5a183151ab60e1c1e5837507c60cb2000c0210d5a0002019c3c7002500060058000801b039400940018002004c016807100661ef40098011008a0032002c01300c615a400240338072004a000c001001600cc01ac0a7001d00ce000800b002600b44b484790066015c3d5403380ce004a00fc16d00dd002e6208013005a00cc03d8065003e00cc000807b002603fc0308c0100161fbc0f483c70006159c2e2811d1832021415d401f806601ec019801f0026052c236803f0ae60614236806f0025007e019805f0091002e00f8011001500ce0198013005a00ac01a8013003a013c3d74035806601d44434033806600f46008627108100ce019803d006a008c009802d00e201ac02180471802033c4224047802608b41cf832500f2011a021c01301fe30c460088530d9a215a01ac013013a00cc0118013005a01c400980cf00d6011c00e8021006a30c4517822d00f100d63ea804f115500ce600803d0066004c0168071019e01ac02380830b8201fc30680ab0abe11b402982891802004c1ea809d183201dc1cd84ed09363124115813d027606ac0b481a501862d5420f84330fe100ce00980ff10a1008e01a8903002600b44648043004601a4486890b0156020c019855f0b8229145c0878d1af2309412988e280d300d461889028047008c47d40678096003604e800c8047004c03380230f19019e000807f0b62238c01a890300222a0c022834f10c602cc31388f08047008c2af802d119205b415280b880830074009403988f2015a01ac013005a033c4644013801e022407e808918ce00d439b803900262ddc20c80690016338c0aa82f5052a057201cc089007201042424035822e0222013c46d00fa0bac17982ef006a08d40338027051209ec276849907360252044c063007209b44cf40398c4e00e2003c00701b9009e003802680fb001c04c401b800e006a002c007000901ce00380d080df001c073406d800e2982020c007008101a60038abc80cf001c11c405f800e2daa02dc0070c0d015e00380b680a7001c03e404f800e14fa025c007188501160038a4c8017001c005403b800e168201cc03900b6024a01ccc0100a6206a00cc01901a500d60038c46802f001c52d40098886008a003c03b006a00e40218009017a001c0258057008a02d4062804f002e017c45d839b073e200449f82050255011602b80450076002400380c50e91017e0048d6680af011401c804b186200d40218009017a00842e1801d180200ec02b89370f2210b460c40578072002405e803b002e01ac403404b808a00ec01c8009017a001c0258931018a24ec60080171005013e01d80350072010c00480bd000e023c06283d51285012e01a80cf0071011601d80350072010c02280610042170c025839b1831012e00480bd007200d400e8b170f2901160038045018a00ea022c0091a6100ee00480bd1a8900e60048097018235940038039018a22da01cc0bd012e002460080530ff900d601c802d0012025c05e861b006a267c60081290ff900d601c802d0012025c6b580350c3606bc1e98091137a11b40224039801233ba01ac009012e02f40608925005a3492004c0c1006a00ec016897d001200ec01c8035018230041fe40098072002422e8039006a0304025800f18020154411404b807200ec01a80c11802005c4204009807200ec01a80c10012) (ReplayFast.packedGroup 2 0x28003002600ec0008025000e00dc58683a5017d001e00280030002003c009802d0046002c01d800d000e25e408783d10122009c07540078026001c008816f00120104017400980260f44004801d004e1f5a008c01300220f4400e8091004e1f3a008c03b00821f42006c0050006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19504 : (runProg 6 (evenMask 217) (s19504,get4 s19504 0) p19504).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4521 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4525 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [63] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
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
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h13 h50 h51 h55 h57 h69 h74 h77 h85 h89 h98 h111 h114 h117 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u47 := (R u111 Z2401 111)
  have u48 := Z2454
  have u112 := Z2455
  have u110 := (R u112 (R u111 Z2472 111) 112)
  have u108 := (R u112 (R u111 Z2473 111) 112)
  have u104 := (R u112 (R u111 Z2474 111) 112)
  have u128 := (R u112 (R u111 Z2475 111) 112)
  have u80 := (R u112 (R u111 Z2476 111) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s19504 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z6924,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u96 Z1236 96),Z7802,(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u49 Z2501 49),Z3855⟩,⟨⟨(R Z296 u69 69),Z7137,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u96 Z1452 96),Z2965,Z4205⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),(R Z7277 u74 74),(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,(R u98 Z1753 98),Z3211,Z4621⟩,⟨⟨Z1019,Z7551,Z1019,Z1019⟩,(R Z2105 u9 9),Z3536,Z6742⟩⟩,⟨⟨⟨(R u65 Z125 65),Z7001,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u89 (R Z1301 u81 81) 89),(R (R Z7823 u55 55) u119 119),(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,(R (R Z2650 u50 50) u51 51),Z3981⟩,⟨⟨(R Z349 u69 69),Z7157,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u32 Z1522 32),Z3005,Z4255⟩,⟨⟨Z724,Z7319,Z724,Z724⟩,(R Z1814 u97 97),Z3327,Z4689⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z7609,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,(R u98 Z2170 98),Z3616,(R (R Z6802 u55 55) u119 119)⟩⟩,⟨⟨⟨Z184,(R (R Z7018 u55 55) u119 119),Z184,Z184⟩,⟨Z1360,(R (R Z7850 u55 55) u119 119),Z1360,Z1360⟩,Z2743,Z4047⟩,⟨⟨(R u89 (R u65 Z452 65) 89),(R Z7186 u74 74),(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,(R u96 Z1560 96),Z3052,Z4397⟩,⟨⟨Z926,Z7375,Z926,Z926⟩,Z1896,Z3397,Z5253⟩,⟨⟨(R u85 Z1130 85),(R (R Z7629 u55 55) u119 119),(R u85 Z1130 85),(R u85 Z1130 85)⟩,(R u111 Z2233 111),Z3703,Z6862⟩⟩,⟨⟨⟨Z249,(R Z7047 u74 74),Z249,Z249⟩,Z1403,(R (R (R Z2887 u104 104) u119 119) u128 128),Z4135⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z7260 u74 74),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,(R u96 Z1605 96),(R Z3130 u57 57),Z4521⟩,⟨⟨(R Z984 u81 81),(R (R Z7497 u55 55) u119 119),(R Z984 u81 81),(R Z984 u81 81)⟩,Z1978,Z3489,Z6351⟩,⟨⟨(R u85 Z1188 85),Z7786,(R u85 Z1188 85),(R u85 Z1188 85)⟩,(R (R Z2346 u77 77) u110 110),Z3799,Z6883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6946,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u96 Z1244 96),Z7807,(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u113 Z2603 113),Z3866⟩,⟨⟨Z304,Z7143,Z304,Z304⟩,Z1466,Z2976,Z4225⟩,⟨⟨(R u13 (R Z639 u9 9) 13),(R Z7284 u74 74),(R u13 (R Z639 u9 9) 13),(R u13 (R Z639 u9 9) 13)⟩,(R (R u98 (R Z1762 u97 97) 98) u114 114),(R u48 (R u32 Z3274 32) 48),Z4629⟩,⟨⟨Z1027,(R (R Z7562 u55 55) u119 119),Z1027,Z1027⟩,Z2110,Z3542,Z6747⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z7005 u55 55) u119 119),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u89 (R Z1306 u81 81) 89),Z7830,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,Z2662,Z3999⟩,⟨⟨Z354,(R (R Z7163 u55 55) u119 119),Z354,Z354⟩,(R u32 Z1532 32),(R (R Z3020 u51 51) u57 57),Z4279⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z7330,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,Z1828,Z3339,Z4701⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z7613,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,Z2204,Z3647,Z6817⟩⟩,⟨⟨⟨Z189,(R (R Z7027 u55 55) u119 119),Z189,Z189⟩,(R Z1382 u25 25),Z2754,Z4059⟩,⟨⟨Z478,(R (R (R Z7211 u55 55) u74 74) u119 119),Z478,Z478⟩,(R u32 Z1576 32),Z3093,Z4445⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z7380,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,(R (R (R Z1920 u69 69) u97 97) u117 117),Z3418,Z5292⟩,⟨⟨Z1138,Z7770,Z1138,Z1138⟩,(R u48 Z2247 48),Z3756,Z6866⟩⟩,⟨⟨⟨(R Z269 u2 2),Z7060,(R Z269 u2 2),(R Z269 u2 2)⟩,(R u32 Z1418 32),(R u113 Z2924 113),Z4159⟩,⟨⟨Z560,(R Z7264 u74 74),Z560,Z560⟩,(R u96 Z1643 96),(R Z3156 u117 117),Z4549⟩,⟨⟨Z989,Z7531,Z989,Z989⟩,(R (R Z2002 u47 47) u55 55),Z3496,Z6571⟩,⟨⟨(R u32 Z1206 32),Z7790,(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u112 (R u111 Z2428 111) 112),Z3814,Z6893⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z6955 u55 55) u119 119),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u89 Z1284 89),(R (R Z7814 u55 55) u119 119),(R u89 Z1284 89),(R u89 Z1284 89)⟩,(R u113 Z2616 113),Z3875⟩,⟨⟨Z320,(R (R Z7148 u55 55) u119 119),Z320,Z320⟩,(R u89 Z1499 89),Z2988,Z4233⟩,⟨⟨Z671,Z7307,Z671,Z671⟩,(R (R Z1788 u3 3) u51 51),Z3317,Z4647⟩,⟨⟨Z1031,Z7597,Z1031,Z1031⟩,(R Z2130 u97 97),Z3575,Z6770⟩⟩,⟨⟨⟨Z158,Z7009,Z158,Z158⟩,⟨(R Z1329 u25 25),Z7836,(R Z1329 u25 25),(R Z1329 u25 25)⟩,(R Z2675 u114 114),Z4021⟩,⟨⟨Z380,(R (R Z7169 u55 55) u119 119),Z380,Z380⟩,(R u96 Z1546 96),Z3034,Z4303⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z7364,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u98 Z1848 98),Z3359,Z4719⟩,⟨⟨(R Z1117 u21 21),Z7617,(R Z1117 u21 21),(R Z1117 u21 21)⟩,(R Z2211 u47 47),Z3665,Z6853⟩⟩,⟨⟨⟨Z193,(R (R Z7033 u55 55) u119 119),Z193,Z193⟩,(R u89 Z1390 89),Z2776,Z4101⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R Z7219 u74 74),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,(R u32 Z1580 32),(R (R Z3103 u108 108) u128 128),Z4465⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z7387,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,Z1933,Z3428,Z5732⟩,⟨⟨Z1154,Z7774,Z1154,Z1154⟩,Z2312,Z3763,Z6873⟩⟩,⟨⟨⟨Z287,Z7088,Z287,Z287⟩,(R u32 Z1430 32),(R u113 Z2933 113),Z4177⟩,⟨⟨Z564,(R (R (R Z7268 u55 55) u74 74) u119 119),Z564,Z564⟩,(R u96 Z1649 96),Z3182,Z4583⟩,⟨⟨Z999,Z7536,Z999,Z999⟩,(R u111 Z2021 111),Z3505,Z6723⟩,⟨⟨(R u32 Z1215 32),Z7794,(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u112 (R u111 Z2432 111) 112),Z3830,Z6899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z6965,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u89 Z1292 89),(R (R Z7819 u55 55) u119 119),(R u89 Z1292 89),(R u89 Z1292 89)⟩,Z2645,Z3885⟩,⟨⟨Z334,Z7152,Z334,Z334⟩,(R u89 (R u85 Z1510 85) 89),(R Z2996 u114 114),Z4245⟩,⟨⟨(R (R (R (R Z719 u74 74) u77 77) u80 80) u110 110),Z7314,(R (R (R (R Z719 u74 74) u77 77) u80 80) u110 110),(R (R (R (R Z719 u74 74) u77 77) u80 80) u110 110)⟩,Z1797,Z3322,Z4673⟩,⟨⟨Z1039,Z7604,Z1039,Z1039⟩,(R Z2135 u97 97),Z3595,Z6793⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z7014,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u89 Z1340 89),Z7842,(R u89 Z1340 89),(R u89 Z1340 89)⟩,(R u49 Z2686 49),Z4029⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R Z7179 u74 74),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,(R u96 Z1556 96),Z3048,Z4353⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z7370,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,Z1871,Z3378,Z4729⟩,⟨⟨(R u85 Z1126 85),(R (R Z7623 u55 55) u119 119),(R u85 Z1126 85),(R u85 Z1126 85)⟩,Z2229,Z3686,Z6857⟩⟩,⟨⟨⟨(R u13 (R u1 Z205 1) 13),(R Z7039 u74 74),(R u13 (R u1 Z205 1) 13),(R u13 (R u1 Z205 1) 13)⟩,(R u89 Z1399 89),(R (R Z2783 u114 114) u117 117),Z4115⟩,⟨⟨Z522,(R Z7225 u74 74),Z522,Z522⟩,(R u96 Z1600 96),Z3108,Z4493⟩,⟨⟨Z979,(R (R Z7394 u55 55) u119 119),Z979,Z979⟩,Z1960,Z3446,Z6115⟩,⟨⟨(R u85 Z1175 85),Z7779,(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R u111 Z2332 111),Z3771,(R (R Z6879 u55 55) u119 119)⟩⟩,⟨⟨⟨Z292,Z7094,Z292,Z292⟩,(R u96 Z1445 96),(R u113 (R u89 Z2939 89) 113),Z4187⟩,⟨⟨(R (R Z612 u74 74) u80 80),(R Z7272 u74 74),(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,(R u49 (R u1 Z1678 1) 49),(R Z3206 u128 128),Z4605⟩,⟨⟨Z1012,(R (R Z7542 u55 55) u119 119),Z1012,Z1012⟩,(R u48 Z2039 48),Z3512,Z6732⟩,⟨⟨(R u32 Z1221 32),Z7798,(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 (R u111 Z2436 111) 112),Z3849,(R Z6914 u74 74)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z6926,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨(R u96 Z1238 96),(R (R Z7804 u55 55) u119 119),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z3856⟩,⟨⟨(R Z297 u69 69),Z7138,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u96 Z1456 96),(R (R Z2968 u50 50) u57 57),Z4209⟩,⟨⟨(R u13 Z621 13),(R (R (R Z7279 u55 55) u74 74) u119 119),(R u13 Z621 13),(R u13 Z621 13)⟩,(R u98 Z1756 98),(R (R Z3235 u47 47) u55 55),Z4623⟩,⟨⟨Z1023,(R (R Z7553 u55 55) u119 119),Z1023,Z1023⟩,(R (R Z2107 u9 9) u57 57),Z3538,Z6743⟩⟩,⟨⟨⟨(R u65 Z126 65),Z7002,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u89 (R Z1302 u81 81) 89),(R (R Z7827 u55 55) u119 119),(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,(R (R Z2652 u50 50) u51 51),Z3983⟩,⟨⟨(R Z350 u69 69),Z7158,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u32 Z1523 32),Z3006,Z4259⟩,⟨⟨(R u13 Z735 13),Z7324,(R u13 Z735 13),(R u13 Z735 13)⟩,(R Z1815 u97 97),Z3328,Z4691⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z7610,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,(R (R (R Z2185 u74 74) u108 108) u110 110),Z3617,Z6804⟩⟩,⟨⟨⟨Z186,Z7021,Z186,Z186⟩,⟨Z1368,(R (R Z7851 u55 55) u119 119),Z1368,Z1368⟩,Z2748,Z4051⟩,⟨⟨Z471,(R Z7202 u74 74),Z471,Z471⟩,(R u96 Z1561 96),Z3054,Z4401⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z7376,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,Z1897,Z3412,Z5286⟩,⟨⟨(R u85 Z1131 85),Z7631,(R u85 Z1131 85),(R u85 Z1131 85)⟩,Z2235,Z3704,Z6863⟩⟩,⟨⟨⟨Z261,(R (R (R Z7049 u55 55) u74 74) u119 119),Z261,Z261⟩,Z1411,(R (R (R Z2890 u104 104) u119 119) u128 128),Z4141⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R (R (R Z7261 u55 55) u74 74) u119 119),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,(R u96 Z1606 96),Z3138,Z4525⟩,⟨⟨(R Z985 u81 81),Z7498,(R Z985 u81 81),(R Z985 u81 81)⟩,Z1990,Z3491,(R (R Z6387 u55 55) u119 119)⟩,⟨⟨(R Z1199 u119 119),(R (R Z7787 u55 55) u119 119),(R Z1199 u119 119),(R Z1199 u119 119)⟩,(R u48 Z2349 48),Z3800,Z6887⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z6950,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u96 Z1245 96),(R (R Z7808 u55 55) u119 119),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u113 Z2604 113),Z3868⟩,⟨⟨Z308,Z7144,Z308,Z308⟩,(R u13 Z1482 13),Z2978,Z4227⟩,⟨⟨(R u13 (R Z640 u9 9) 13),(R (R (R Z7288 u55 55) u74 74) u119 119),(R u13 (R Z640 u9 9) 13),(R u13 (R Z640 u9 9) 13)⟩,(R (R u98 (R Z1763 u97 97) 98) u114 114),(R u48 (R u32 Z3280 32) 48),Z4635⟩,⟨⟨Z1028,(R (R Z7563 u55 55) u119 119),Z1028,Z1028⟩,Z2112,Z3564,(R Z6755 u74 74)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z7006,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1307,Z7831,Z1307,Z1307⟩,Z2663,Z4005⟩,⟨⟨Z356,Z7165,Z356,Z356⟩,(R u32 Z1533 32),(R (R Z3023 u51 51) u57 57),Z4289⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z7331,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z1837,Z3351,Z4705⟩,⟨⟨Z1095,(R (R Z7614 u55 55) u119 119),Z1095,Z1095⟩,Z2205,Z3649,Z6848⟩⟩,⟨⟨⟨Z190,Z7028,Z190,Z190⟩,(R Z1386 u25 25),(R Z2755 u50 50),Z4067⟩,⟨⟨(R (R Z480 u2 2) u9 9),(R Z7213 u74 74),(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,(R u32 Z1577 32),(R (R Z3099 u108 108) u128 128),Z4449⟩,⟨⟨Z936,Z7382,Z936,Z936⟩,(R (R (R Z1922 u69 69) u97 97) u117 117),Z3420,Z5298⟩,⟨⟨Z1139,Z7771,Z1139,Z1139⟩,(R u48 Z2253 48),Z3758,Z6868⟩⟩,⟨⟨⟨(R Z270 u2 2),(R (R Z7064 u55 55) u119 119),(R Z270 u2 2),(R Z270 u2 2)⟩,(R u32 Z1419 32),(R u113 Z2927 113),Z4161⟩,⟨⟨Z561,(R Z7265 u74 74),Z561,Z561⟩,(R u96 Z1644 96),(R Z3157 u117 117),Z4571⟩,⟨⟨Z991,Z7532,Z991,Z991⟩,(R u111 Z2014 111),Z3498,(R (R Z6697 u55 55) u119 119)⟩,⟨⟨(R u32 Z1209 32),(R (R Z7791 u55 55) u119 119),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u112 (R u111 Z2429 111) 112),Z3816,Z6894⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z6957,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u89 Z1286 89),Z7815,(R u89 Z1286 89),(R u89 Z1286 89)⟩,(R u113 Z2617 113),Z3877⟩,⟨⟨(R Z323 u3 3),Z7149,(R Z323 u3 3),(R Z323 u3 3)⟩,(R u85 Z1501 85),Z2991,Z4239⟩,⟨⟨(R u13 Z676 13),Z7311,(R u13 Z676 13),(R u13 Z676 13)⟩,(R (R Z1789 u3 3) u51 51),Z3319,Z4665⟩,⟨⟨Z1036,Z7598,Z1036,Z1036⟩,(R Z2131 u97 97),Z3577,Z6771⟩⟩,⟨⟨⟨Z159,Z7011,Z159,Z159⟩,⟨(R u89 Z1335 89),(R (R Z7837 u55 55) u119 119),(R u89 Z1335 89),(R u89 Z1335 89)⟩,(R Z2676 u114 114),Z4023⟩,⟨⟨(R Z400 u80 80),Z7172,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u96 Z1547 96),Z3043,Z4333⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z7366 u55 55) u119 119),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1854,Z3372,Z4721⟩,⟨⟨(R Z1119 u21 21),Z7618,(R Z1119 u21 21),(R Z1119 u21 21)⟩,(R u111 Z2226 111),Z3668,Z6854⟩⟩,⟨⟨⟨(R u1 Z195 1),Z7034,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1394,Z2780,Z4103⟩,⟨⟨Z512,(R Z7220 u74 74),Z512,Z512⟩,(R u32 Z1581 32),(R (R Z3104 u108 108) u128 128),Z4475⟩,⟨⟨Z967,(R (R Z7388 u55 55) u119 119),Z967,Z967⟩,Z1934,Z3430,Z5997⟩,⟨⟨Z1165,Z7775,Z1165,Z1165⟩,(R u13 Z2313 13),Z3765,(R (R Z6874 u55 55) u119 119)⟩⟩,⟨⟨⟨Z288,(R (R Z7091 u55 55) u119 119),Z288,Z288⟩,(R u32 Z1431 32),(R u113 (R u89 Z2934 89) 113),Z4181⟩,⟨⟨Z565,(R Z7269 u74 74),Z565,Z565⟩,(R u96 Z1652 96),Z3189,Z4587⟩,⟨⟨Z1005,Z7537,Z1005,Z1005⟩,(R (R Z2026 u104 104) u119 119),Z3506,Z6724⟩,⟨⟨(R u32 Z1216 32),Z7795,(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u112 (R u111 Z2433 111) 112),Z3842,(R Z6904 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R (R Z6967 u55 55) u119 119),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u89 Z1293 89),Z7820,(R u89 Z1293 89),(R u89 Z1293 89)⟩,Z2646,Z3886⟩,⟨⟨Z336,Z7153,Z336,Z336⟩,Z1519,(R Z2997 u114 114),Z4247⟩,⟨⟨(R (R (R (R Z720 u74 74) u77 77) u80 80) u110 110),(R (R Z7316 u55 55) u119 119),(R (R (R (R Z720 u74 74) u77 77) u80 80) u110 110),(R (R (R (R Z720 u74 74) u77 77) u80 80) u110 110)⟩,Z1801,Z3323,Z4681⟩,⟨⟨Z1040,Z7605,Z1040,Z1040⟩,Z2136,Z3613,Z6797⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z7015,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u89 Z1342 89),(R (R Z7844 u55 55) u119 119),(R u89 Z1342 89),(R u89 Z1342 89)⟩,(R u49 Z2687 49),Z4031⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R Z7180 u74 74),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,(R u96 Z1557 96),Z3049,Z4361⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z7371,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,Z1885,Z3380,Z4731⟩,⟨⟨(R u85 Z1127 85),Z7626,(R u85 Z1127 85),(R u85 Z1127 85)⟩,Z2230,Z3697,Z6858⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z7040 u74 74),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u89 Z1400 89),(R (R Z2785 u114 114) u117 117),Z4119⟩,⟨⟨Z531,(R Z7226 u74 74),Z531,Z531⟩,(R u96 Z1601 96),Z3109,Z4499⟩,⟨⟨Z980,Z7493,Z980,Z980⟩,(R u98 Z1969 98),Z3460,Z6119⟩,⟨⟨(R u85 Z1177 85),Z7781,(R u85 Z1177 85),(R u85 Z1177 85)⟩,(R u111 Z2333 111),Z3773,(R (R Z6880 u55 55) u119 119)⟩⟩,⟨⟨⟨Z293,Z7099,Z293,Z293⟩,(R u96 Z1446 96),Z2958,Z4189⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z7274 u55 55) u74 74) u119 119),(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,(R u49 (R u1 Z1679 1) 49),(R (R Z3207 u110 110) u128 128),Z4609⟩,⟨⟨Z1016,Z7545,Z1016,Z1016⟩,(R u48 Z2044 48),Z3528,Z6734⟩,⟨⟨(R u96 Z1229 96),(R (R Z7799 u55 55) u119 119),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u112 (R u111 Z2437 111) 112),Z3852,Z6918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z6928 u55 55) u119 119),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u96 Z1241 96),Z7805,(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u113 Z2512 113),Z3857⟩,⟨⟨(R Z298 u69 69),Z7139,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u96 Z1457 96),(R (R Z2970 u50 50) u57 57),Z4221⟩,⟨⟨(R u13 Z627 13),(R Z7282 u74 74),(R u13 Z627 13),(R u13 Z627 13)⟩,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R Z3236 u47 47) u55 55),Z4625⟩,⟨⟨Z1024,(R (R Z7557 u55 55) u119 119),Z1024,Z1024⟩,(R (R Z2108 u9 9) u57 57),Z3539,(R (R Z6744 u55 55) u119 119)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z7003,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u89 (R Z1304 u81 81) 89),(R (R Z7828 u55 55) u119 119),(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,Z2660,Z3987⟩,⟨⟨(R Z352 u69 69),(R (R Z7159 u55 55) u119 119),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u32 Z1530 32),Z3009,Z4267⟩,⟨⟨(R u13 Z736 13),Z7325,(R u13 Z736 13),(R u13 Z736 13)⟩,(R Z1817 u97 97),Z3331,Z4693⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z7611,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,Z2189,Z3644,Z6811⟩⟩,⟨⟨⟨Z187,Z7024,Z187,Z187⟩,Z1380,Z2749,Z4053⟩,⟨⟨Z472,(R Z7206 u74 74),Z472,Z472⟩,(R u32 Z1573 32),Z3080,Z4407⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z7377,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,Z1899,Z3415,Z5289⟩,⟨⟨Z1133,Z7632,Z1133,Z1133⟩,(R Z2239 u108 108),Z3706,Z6864⟩⟩,⟨⟨⟨Z263,(R Z7051 u74 74),Z263,Z263⟩,Z1413,(R (R (R Z2891 u104 104) u119 119) u128 128),Z4145⟩,⟨⟨Z541,(R Z7262 u74 74),Z541,Z541⟩,(R u96 Z1607 96),(R Z3153 u117 117),Z4533⟩,⟨⟨(R Z986 u81 81),Z7499,(R Z986 u81 81),(R Z986 u81 81)⟩,(R (R Z1998 u47 47) u55 55),Z3493,(R (R Z6433 u55 55) u119 119)⟩,⟨⟨Z1201,Z7788,Z1201,Z1201⟩,(R u48 Z2360 48),Z3810,Z6888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z6951,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u96 Z1247 96),(R (R Z7812 u55 55) u119 119),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u113 Z2605 113),Z3869⟩,⟨⟨Z309,Z7145,Z309,Z309⟩,(R (R Z1488 u21 21) u25 25),Z2979,Z4229⟩,⟨⟨(R u13 (R Z643 u9 9) 13),(R (R (R Z7289 u55 55) u74 74) u119 119),(R u13 (R Z643 u9 9) 13),(R u13 (R Z643 u9 9) 13)⟩,Z1765,(R u48 (R u32 Z3283 32) 48),Z4639⟩,⟨⟨Z1029,Z7565,Z1029,Z1029⟩,Z2113,Z3572,(R (R (R Z6760 u55 55) u74 74) u119 119)⟩⟩,⟨⟨⟨Z139,Z7007,Z139,Z139⟩,⟨Z1327,(R (R Z7833 u55 55) u119 119),Z1327,Z1327⟩,Z2673,Z4017⟩,⟨⟨Z377,(R (R Z7167 u55 55) u119 119),Z377,Z377⟩,(R u32 Z1534 32),(R (R Z3025 u51 51) u57 57),Z4293⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z7362,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R Z1844 u34 34),Z3352,Z4711⟩,⟨⟨Z1114,Z7615,Z1114,Z1114⟩,Z2209,Z3651,Z6851⟩⟩,⟨⟨⟨Z191,Z7029,Z191,Z191⟩,(R u89 Z1388 89),(R Z2757 u50 50),Z4091⟩,⟨⟨(R (R Z481 u2 2) u9 9),(R Z7214 u74 74),(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,(R u32 Z1578 32),(R Z3100 u128 128),Z4457⟩,⟨⟨(R (R Z959 u3 3) u51 51),(R (R Z7384 u55 55) u119 119),(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,(R (R (R Z1923 u69 69) u97 97) u117 117),Z3424,Z5304⟩,⟨⟨Z1147,(R (R Z7772 u55 55) u119 119),Z1147,Z1147⟩,(R u48 Z2255 48),Z3761,(R (R Z6870 u55 55) u119 119)⟩⟩,⟨⟨⟨(R Z272 u2 2),Z7066,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u32 Z1420 32),(R u113 (R u89 Z2928 89) 113),Z4165⟩,⟨⟨Z562,(R Z7266 u74 74),Z562,Z562⟩,(R u96 Z1645 96),Z3158,Z4575⟩,⟨⟨Z992,Z7533,Z992,Z992⟩,Z2016,Z3500,Z6717⟩,⟨⟨(R u32 Z1210 32),(R (R Z7792 u55 55) u119 119),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u112 (R u111 Z2430 111) 112),Z3823,Z6895⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z6963,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u89 Z1287 89),Z7817,(R u89 Z1287 89),(R u89 Z1287 89)⟩,(R Z2626 u119 119),Z3881⟩,⟨⟨(R Z326 u3 3),Z7150,(R Z326 u3 3),(R Z326 u3 3)⟩,(R u89 (R u85 Z1503 85) 89),(R Z2993 u114 114),Z4241⟩,⟨⟨(R u13 Z678 13),Z7312,(R u13 Z678 13),(R u13 Z678 13)⟩,(R (R Z1791 u3 3) u51 51),Z3320,Z4669⟩,⟨⟨Z1037,(R (R Z7601 u55 55) u119 119),Z1037,Z1037⟩,(R Z2133 u97 97),Z3589,(R (R Z6775 u55 55) u119 119)⟩⟩,⟨⟨⟨Z161,(R (R Z7012 u55 55) u119 119),Z161,Z161⟩,⟨(R u89 Z1337 89),(R (R Z7838 u55 55) u119 119),(R u89 Z1337 89),(R u89 Z1337 89)⟩,(R Z2677 u114 114),Z4025⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z7174 u74 74),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,(R u96 Z1548 96),Z3046,Z4345⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z7368,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u98 Z1860 98),Z3375,Z4723⟩,⟨⟨(R u85 Z1122 85),(R (R Z7619 u55 55) u119 119),(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R u111 Z2227 111),Z3670,Z6855⟩⟩,⟨⟨⟨(R u13 (R u1 Z199 1) 13),Z7035,(R u13 (R u1 Z199 1) 13),(R u13 (R u1 Z199 1) 13)⟩,(R u89 Z1397 89),(R (R Z2781 u114 114) u117 117),Z4111⟩,⟨⟨Z518,(R Z7221 u74 74),Z518,Z518⟩,(R u32 Z1582 32),Z3105,Z4483⟩,⟨⟨Z968,(R (R Z7392 u55 55) u119 119),Z968,Z968⟩,(R u98 Z1956 98),Z3439,Z5999⟩,⟨⟨(R Z1169 u21 21),Z7777,(R Z1169 u21 21),(R Z1169 u21 21)⟩,(R u13 Z2314 13),Z3767,Z6876⟩⟩,⟨⟨⟨Z289,Z7092,Z289,Z289⟩,(R u96 Z1440 96),(R u113 Z2936 113),Z4183⟩,⟨⟨Z567,(R Z7270 u74 74),Z567,Z567⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),Z3191,Z4597⟩,⟨⟨Z1010,Z7539,Z1010,Z1010⟩,(R u48 Z2035 48),Z3508,(R (R Z6727 u55 55) u119 119)⟩,⟨⟨(R u32 Z1218 32),Z7796,(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u112 (R u111 Z2434 111) 112),Z3847,(R Z6909 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z6969,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u89 Z1296 89),Z7821,(R u89 Z1296 89),(R u89 Z1296 89)⟩,Z2647,Z3975⟩,⟨⟨(R Z347 u69 69),(R (R Z7154 u55 55) u119 119),(R Z347 u69 69),(R Z347 u69 69)⟩,(R u32 Z1520 32),(R Z2998 u114 114),Z4249⟩,⟨⟨(R (R (R Z721 u77 77) u80 80) u110 110),Z7317,(R (R (R Z721 u77 77) u80 80) u110 110),(R (R (R Z721 u77 77) u80 80) u110 110)⟩,(R Z1812 u97 97),Z3325,Z4683⟩,⟨⟨Z1041,Z7606,Z1041,Z1041⟩,Z2139,Z3614,Z6798⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z7016,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1348,(R (R Z7845 u55 55) u119 119),Z1348,Z1348⟩,(R u49 Z2698 49),Z4035⟩,⟨⟨(R u89 (R u65 Z446 65) 89),(R Z7181 u74 74),(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,(R u96 Z1558 96),Z3050,Z4363⟩,⟨⟨(R (R Z908 u2 2) u50 50),(R (R Z7373 u55 55) u119 119),(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,Z1886,Z3384,Z5083⟩,⟨⟨(R u85 Z1128 85),(R (R Z7627 u55 55) u119 119),(R u85 Z1128 85),(R u85 Z1128 85)⟩,Z2231,Z3699,(R (R Z6859 u55 55) u119 119)⟩⟩,⟨⟨⟨(R u13 (R u1 Z212 1) 13),(R Z7045 u74 74),(R u13 (R u1 Z212 1) 13),(R u13 (R u1 Z212 1) 13)⟩,(R u89 Z1401 89),Z2840,Z4121⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R Z7257 u74 74),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,(R u96 Z1602 96),Z3119,Z4501⟩,⟨⟨Z982,Z7494,Z982,Z982⟩,(R (R Z1974 u104 104) u110 110),Z3465,Z6239⟩,⟨⟨(R u85 Z1185 85),(R (R Z7783 u55 55) u119 119),(R u85 Z1185 85),(R u85 Z1185 85)⟩,(R u111 Z2335 111),Z3774,Z6881⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z7103 u55 55) u119 119),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u96 Z1450 96),Z2959,Z4197⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),(R Z7275 u74 74),(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,(R u98 Z1749 98),(R (R Z3208 u110 110) u128 128),Z4613⟩,⟨⟨Z1017,(R (R Z7548 u55 55) u119 119),Z1017,Z1017⟩,(R u48 Z2050 48),Z3531,Z6739⟩,⟨⟨(R u96 Z1232 96),Z7800,(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u48 (R Z2471 u47 47) 48),Z3853,Z6919⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z6930,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 Z1242 96),Z7806,(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),Z3861⟩,⟨⟨Z300,(R (R Z7141 u55 55) u119 119),Z300,Z300⟩,(R u96 Z1458 96),(R (R Z2971 u50 50) u57 57),Z4223⟩,⟨⟨(R u13 Z633 13),(R (R (R Z7283 u55 55) u74 74) u119 119),(R u13 Z633 13),(R u13 Z633 13)⟩,(R (R u98 (R Z1761 u97 97) 98) u114 114),(R (R Z3259 u119 119) u128 128),Z4627⟩,⟨⟨Z1025,(R (R Z7561 u55 55) u119 119),Z1025,Z1025⟩,(R (R Z2109 u9 9) u57 57),Z3540,Z6746⟩⟩,⟨⟨⟨(R u65 Z128 65),Z7004,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u89 (R Z1305 u81 81) 89),(R (R Z7829 u55 55) u119 119),(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,Z2661,Z3993⟩,⟨⟨Z353,Z7162,Z353,Z353⟩,(R u32 Z1531 32),Z3018,Z4275⟩,⟨⟨(R Z749 u47 47),(R (R Z7328 u55 55) u119 119),(R Z749 u47 47),(R Z749 u47 47)⟩,Z1818,Z3337,Z4697⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z7612,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,Z2203,Z3645,(R (R Z6814 u55 55) u119 119)⟩⟩,⟨⟨⟨Z188,Z7025,Z188,Z188⟩,(R Z1381 u25 25),Z2750,Z4055⟩,⟨⟨Z475,(R Z7209 u74 74),Z475,Z475⟩,(R u32 Z1575 32),Z3087,Z4411⟩,⟨⟨(R (R Z933 u81 81) u114 114),(R (R Z7379 u55 55) u119 119),(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,(R (R Z1919 u69 69) u97 97),Z3417,Z5291⟩,⟨⟨Z1134,Z7769,Z1134,Z1134⟩,(R u48 Z2243 48),Z3716,(R (R Z6865 u55 55) u119 119)⟩⟩,⟨⟨⟨(R Z268 u2 2),Z7054,(R Z268 u2 2),(R Z268 u2 2)⟩,(R u32 Z1414 32),(R u113 Z2921 113),Z4147⟩,⟨⟨Z559,(R Z7263 u74 74),Z559,Z559⟩,(R u32 Z1642 32),(R Z3155 u117 117),Z4545⟩,⟨⟨(R Z988 u81 81),Z7500,(R Z988 u81 81),(R Z988 u81 81)⟩,(R Z1999 u47 47),Z3495,Z6569⟩,⟨⟨(R u32 Z1203 32),Z7789,(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R u48 Z2364 48),Z3813,Z6892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z6953,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u89 Z1281 89),(R (R Z7813 u55 55) u119 119),(R u89 Z1281 89),(R u89 Z1281 89)⟩,(R u113 Z2615 113),Z3870⟩,⟨⟨Z310,Z7146,Z310,Z310⟩,(R u89 (R u85 Z1497 85) 89),Z2985,Z4231⟩,⟨⟨(R u13 (R Z644 u9 9) 13),(R Z7291 u74 74),(R u13 (R Z644 u9 9) 13),(R u13 (R Z644 u9 9) 13)⟩,Z1770,(R u48 (R u32 Z3284 32) 48),Z4643⟩,⟨⟨Z1030,Z7566,Z1030,Z1030⟩,Z2115,Z3574,(R Z6762 u74 74)⟩⟩,⟨⟨⟨Z141,Z7008,Z141,Z141⟩,⟨(R Z1328 u25 25),Z7834,(R Z1328 u25 25),(R Z1328 u25 25)⟩,Z2674,Z4019⟩,⟨⟨Z379,(R (R Z7168 u55 55) u119 119),Z379,Z379⟩,(R u32 Z1535 32),Z3028,Z4299⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z7363,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u98 Z1847 98),Z3357,Z4713⟩,⟨⟨(R Z1116 u21 21),Z7616,(R Z1116 u21 21),(R Z1116 u21 21)⟩,(R Z2210 u47 47),Z3656,(R (R Z6852 u55 55) u119 119)⟩⟩,⟨⟨⟨Z192,Z7030,Z192,Z192⟩,(R u89 Z1389 89),(R Z2759 u50 50),Z4097⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R Z7218 u74 74),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,(R u32 Z1579 32),(R (R Z3101 u108 108) u128 128),Z4461⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z7386,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,Z1924,Z3427,Z5306⟩,⟨⟨Z1148,Z7773,Z1148,Z1148⟩,Z2295,Z3762,Z6871⟩⟩,⟨⟨⟨Z285,Z7082,Z285,Z285⟩,(R u32 Z1424 32),(R u113 Z2930 113),Z4169⟩,⟨⟨Z563,(R Z7267 u74 74),Z563,Z563⟩,(R u96 Z1648 96),Z3163,Z4579⟩,⟨⟨Z993,(R (R Z7535 u55 55) u119 119),Z993,Z993⟩,(R u111 Z2018 111),Z3503,Z6722⟩,⟨⟨(R u32 Z1212 32),(R (R Z7793 u55 55) u119 119),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u112 (R u111 Z2431 111) 112),Z3826,(R (R Z6897 u55 55) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z6964,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u89 Z1290 89),Z7818,(R u89 Z1290 89),(R u89 Z1290 89)⟩,Z2628,Z3884⟩,⟨⟨Z333,Z7151,Z333,Z333⟩,(R u85 Z1507 85),(R Z2994 u114 114),Z4243⟩,⟨⟨(R (R (R Z718 u74 74) u77 77) u80 80),Z7313,(R (R (R Z718 u74 74) u77 77) u80 80),(R (R (R Z718 u74 74) u77 77) u80 80)⟩,Z1796,Z3321,Z4671⟩,⟨⟨Z1038,Z7603,Z1038,Z1038⟩,(R Z2134 u97 97),Z3591,Z6777⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z7013,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u89 Z1338 89),(R (R Z7839 u55 55) u119 119),(R u89 Z1338 89),(R u89 Z1338 89)⟩,(R Z2678 u114 114),Z4027⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R Z7175 u74 74),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,(R u96 Z1549 96),Z3047,Z4349⟩,⟨⟨Z883,Z7369,Z883,Z883⟩,(R (R Z1869 u104 104) u108 108),Z3376,Z4725⟩,⟨⟨(R u85 Z1125 85),Z7622,(R u85 Z1125 85),(R u85 Z1125 85)⟩,(R u111 Z2228 111),Z3684,Z6856⟩⟩,⟨⟨⟨(R u1 Z201 1),Z7036,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u89 Z1398 89),(R (R Z2782 u114 114) u117 117),Z4113⟩,⟨⟨Z519,(R (R (R Z7223 u55 55) u74 74) u119 119),Z519,Z519⟩,(R u96 Z1599 96),Z3107,Z4489⟩,⟨⟨Z971,(R (R Z7393 u55 55) u119 119),Z971,Z971⟩,(R u98 Z1957 98),Z3445,Z6113⟩,⟨⟨(R (R Z1170 u21 21) u55 55),(R (R Z7778 u55 55) u119 119),(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,(R u13 Z2315 13),Z3769,(R (R Z6878 u55 55) u119 119)⟩⟩,⟨⟨⟨Z291,Z7093,Z291,Z291⟩,(R u96 Z1444 96),(R u113 (R u89 Z2937 89) 113),Z4185⟩,⟨⟨Z591,(R Z7271 u74 74),Z591,Z591⟩,(R u49 (R u1 Z1675 1) 49),(R (R Z3205 u110 110) u128 128),Z4601⟩,⟨⟨Z1011,Z7540,Z1011,Z1011⟩,(R u48 Z2038 48),Z3510,Z6729⟩,⟨⟨(R u32 Z1219 32),Z7797,(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u112 (R u111 Z2435 111) 112),Z3848,(R Z6911 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z6970,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u89 Z1299 89),Z7822,(R u89 Z1299 89),(R u89 Z1299 89)⟩,Z2648,Z3979⟩,⟨⟨(R Z348 u69 69),Z7155,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u32 Z1521 32),Z2999,Z4251⟩,⟨⟨(R (R (R Z723 u74 74) u80 80) u110 110),Z7318,(R (R (R Z723 u74 74) u80 80) u110 110),(R (R (R Z723 u74 74) u80 80) u110 110)⟩,(R Z1813 u97 97),Z3326,Z4687⟩,⟨⟨(R u85 Z1070 85),(R (R Z7608 u55 55) u119 119),(R u85 Z1070 85),(R u85 Z1070 85)⟩,Z2146,Z3615,Z6799⟩⟩,⟨⟨⟨Z179,Z7017,Z179,Z179⟩,⟨(R Z1359 u74 74),Z7848,(R Z1359 u74 74),(R Z1359 u74 74)⟩,Z2734,Z4043⟩,⟨⟨(R u65 Z447 65),(R (R (R Z7184 u55 55) u74 74) u119 119),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u96 Z1559 96),Z3051,Z4389⟩,⟨⟨Z920,Z7374,Z920,Z920⟩,Z1894,Z3385,Z5172⟩,⟨⟨(R u85 Z1129 85),(R (R Z7628 u55 55) u119 119),(R u85 Z1129 85),(R u85 Z1129 85)⟩,(R u111 Z2232 111),Z3701,Z6861⟩⟩,⟨⟨⟨Z247,(R Z7046 u74 74),Z247,Z247⟩,(R u89 Z1402 89),(R Z2864 u55 55),Z4123⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R Z7258 u74 74),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,(R u96 Z1603 96),Z3121,Z4505⟩,⟨⟨(R Z983 u81 81),Z7495,(R Z983 u81 81),(R Z983 u81 81)⟩,Z1977,Z3488,Z6349⟩,⟨⟨(R u85 Z1186 85),Z7784,(R u85 Z1186 85),(R u85 Z1186 85)⟩,Z2338,Z3794,Z6882⟩⟩,⟨⟨⟨(R Z295 u69 69),Z7106,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u96 Z1451 96),Z2962,Z4199⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z7276 u74 74),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,(R u98 Z1751 98),(R (R Z3210 u110 110) u128 128),Z4617⟩,⟨⟨Z1018,Z7550,Z1018,Z1018⟩,Z2083,Z3533,Z6740⟩,⟨⟨(R u96 Z1235 96),Z7801,(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u49 Z2500 49),Z3854,Z6923⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19504 ok19504)

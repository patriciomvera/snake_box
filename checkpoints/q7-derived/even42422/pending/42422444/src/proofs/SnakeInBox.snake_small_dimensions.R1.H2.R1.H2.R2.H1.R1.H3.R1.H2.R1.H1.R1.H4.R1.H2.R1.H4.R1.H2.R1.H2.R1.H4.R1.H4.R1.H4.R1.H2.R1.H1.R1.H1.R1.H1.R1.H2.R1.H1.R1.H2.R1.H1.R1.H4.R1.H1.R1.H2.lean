import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s41674 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3473729) (lf 1098993765584617492) (lf 548875)) (node (lf 22542605918217) (lf 5829873768000938803216) (lf 22542605918217) (lf 22542605918217)) (node (lf 12175256455500754599946) (lf 9298077843139431333934) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 136905372803301) (lf 1056788) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 95118293082253) (lf 3342703) (lf 115459861659686) (lf 95118293082253)) (node (lf 11879686313) (lf 7822230218754297856024) (lf 11879686313) (lf 11879686313)) (node (lf 120410819158163) (lf 7896134305132256542774) (lf 120410819158163) (lf 120410819158163)) (node (lf 134705544077493) (lf 17248632906) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1243039678521868309) (lf 711654507528044572) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 16711622825) (lf 9371864809538799108124) (lf 16711622825) (lf 16711622825)) (node (lf 16711885015) (lf 8855392030659290234956) (lf 16711885015) (lf 16711885015)) (node (lf 1144052860663513306) (lf 127552476479496) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 8117414157133615939724) (lf 1080963973643788342) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1548465) (lf 7822230227550390878248) (lf 1548465) (lf 1548465)) (node (lf 8523604055) (lf 141296371138568) (lf 8523604055) (lf 8523604055)) (node (lf 3293453) (lf 6125057700878335901710) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208351879) (lf 3244363) (lf 111061009776666) (lf 11208351879)) (node (lf 128105521160359) (lf 8043564121643404345360) (lf 128105521160359) (lf 128105521160359)) (node (lf 990906280989769868) (lf 9298239972726016966702) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8389533773) (lf 17248239642) (lf 8389533773) (lf 8389533773))) (node (node (lf 25840603766799) (lf 3449251) (lf 137452242026566) (lf 25840603766799)) (node (lf 7852236853) (lf 9298239960631389061144) (lf 7852236853) (lf 7852236853)) (node (lf 102762974726248130400632852) (lf 9298276005921082507318) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204444672231) (lf 1157552660871446598) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 101165808427144) (lf 774706001822973982) (lf 101165808427144) (lf 101165808427144)) (node (lf 4094124085) (lf 7527046288075924013086) (lf 4094124085) (lf 4094124085)) (node (lf 67626072629275) (lf 8855401038958056620110) (lf 67626072629275) (lf 67626072629275)) (node (lf 9445872513900345000124) (lf 8559928838321111941132) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1318945) (lf 1117002666804314179) (lf 1318945) (lf 1318945)) (node (lf 1728707) (lf 8855337967672552390696) (lf 1728707) (lf 1728707)) (node (lf 1056857) (lf 1125988426656464904) (lf 1056857) (lf 1056857)) (node (lf 3211543) (lf 134149948997646) (lf 3211543) (lf 3211543)))) (node (node (node (lf 110510650499205) (lf 3359063) (lf 9224480007033692536858) (lf 110510650499205)) (node (lf 1417261) (lf 8855364976076177129488) (lf 1417261) (lf 1417261)) (node (lf 999913480378728646) (lf 8043681235024925491252) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 1974385) (lf 17248321572) (lf 1974385) (lf 1974385))) (node (node (lf 113811198713999) (lf 3359103) (lf 8560199086184591867974) (lf 113811198713999)) (node (lf 466999) (lf 8855148809891132719132) (lf 466999) (lf 466999)) (node (lf 5839151175) (lf 8043744288718243676218) (lf 5839151175) (lf 5839151175)) (node (lf 9372063017957162926262) (lf 1157560358258262098) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10404224882845128286218) (lf 783718698635870248) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 12684992669) (lf 8043618172535514284062) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956933029675210) (lf 9298239993616737894484) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056895) (lf 9002749775282748817420) (lf 1056895) (lf 1056895))) (node (node (lf 95119098552453) (lf 1144027568137027662) (lf 95119098552453) (lf 95119098552453)) (node (lf 7896134315035445444742) (lf 9150566937645734903848) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1712289) (lf 1157559254048997388) (lf 1712289) (lf 1712289)) (node (lf 3408159) (lf 10334978068) (lf 3408159) (lf 3408159)))) (node (node (node (lf 5033271307) (lf 3309923) (lf 9002902910864219226148) (lf 5033271307)) (node (lf 12819226791) (lf 6198817661073102192664) (lf 12819226791) (lf 12819226791)) (node (lf 14027448521) (lf 9372026952319524274228) (lf 14027448521) (lf 14027448521)) (node (lf 68727597867093) (lf 1157536166049300518) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 79724190736521) (lf 711652308504789016) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825655833) (lf 8043600157037493141532) (lf 3825655833) (lf 3825655833)) (node (lf 1108004270019068102) (lf 9150512912042392404040) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 9445854496202495295672) (lf 9076428662987640897544) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 981886983818403986) (lf 900815587818102830) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 17114325179) (lf 8043735266125826129950) (lf 17114325179) (lf 17114325179)) (node (lf 8389369885) (lf 9372081016405773746266) (lf 8389369885) (lf 8389369885)) (node (lf 3293443) (lf 693632409685622798) (lf 3293443) (lf 3293443))) (node (node (lf 161631833489447) (lf 1117024657037197379) (lf 161631833489447) (lf 161631833489447)) (node (lf 128107668906183) (lf 9372026947921477763116) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638257831) (lf 945844441963970574) (lf 15638257831) (lf 15638257831)) (node (lf 3457321) (lf 1125991174495322132) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1597573) (lf 3162439) (lf 6125057707475405668378) (lf 1597573)) (node (lf 57728185999397) (lf 6346391609265000529936) (lf 57728185999397) (lf 57728185999397)) (node (lf 119860459299010) (lf 8043708253324154880046) (lf 119860459299010) (lf 119860459299010)) (node (lf 136904835899561) (lf 141300800765972) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 112710479093893) (lf 3309941) (lf 137450094542886) (lf 112710479093893)) (node (lf 16174686377) (lf 7379517368183718068248) (lf 16174686377) (lf 16174686377)) (node (lf 133605361344659) (lf 9298086854736732602422) (lf 133605361344659) (lf 133605361344659)) (node (lf 9150688575524852891828) (lf 17248698450) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 5838725145) (lf 878304192388087836) (lf 5838725145) (lf 5838725145)) (node (lf 4094124059) (lf 9150566931048665137180) (lf 4094124059) (lf 4094124059)) (node (lf 14564368537) (lf 8855401037858544992332) (lf 14564368537) (lf 14564368537)) (node (lf 1144052310303523002) (lf 9076689871766028861448) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 4228112411) (lf 918836583665786938) (lf 4228112411) (lf 4228112411)) (node (lf 1515681) (lf 7896026211044618059816) (lf 1515681) (lf 1515681)) (node (lf 14967070935) (lf 9127075848) (lf 14967070935) (lf 14967070935)) (node (lf 3293455) (lf 9076536752677232869390) (lf 3293455) (lf 3293455)))) (node (node (node (lf 22541666230281) (lf 3440975) (lf 135250265948186) (lf 22541666230281)) (node (lf 128104447385737) (lf 7896026197850478526480) (lf 128104447385737) (lf 128104447385737)) (node (lf 5302214727) (lf 9372080992216517935150) (lf 5302214727) (lf 5302214727)) (node (lf 200119438671948) (lf 1157536165243994138) (lf 200119438671948) (lf 200119438671948))) (node (node (lf 43432789794827) (lf 3187075) (lf 135253487173706) (lf 43432789794827)) (node (lf 64324987297813) (lf 6198817663272125448220) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269854716114) (lf 8855337977568157040698) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 136905775308983) (lf 1157562556476244038) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 972878685320454280) (lf 837756396606275614) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4094074909) (lf 8855220868584682405918) (lf 4094074909) (lf 4094074909)) (node (lf 121510733439131) (lf 8855419053356566134862) (lf 121510733439131) (lf 121510733439131)) (node (lf 8523833463) (lf 9395404812) (lf 8523833463) (lf 8523833463))) (node (node (lf 270353) (lf 1080976068271767619) (lf 270353) (lf 270353)) (node (lf 1468220762355195970) (lf 9298077839840896450600) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1827033) (lf 725164211797442572) (lf 1827033) (lf 1827033)) (node (lf 3326231) (lf 7748524301755060109326) (lf 3326231) (lf 3326231)))) (node (node (node (lf 92919001391241) (lf 3318163) (lf 7748380198661611896868) (lf 92919001391241)) (node (lf 11879686309) (lf 9371909838938003128336) (lf 11879686309) (lf 11879686309)) (node (lf 1712209) (lf 9371864822732938641460) (lf 1712209) (lf 1712209)) (node (lf 140753663492304) (lf 1157540563961659428) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 783713206245908614) (lf 684626312694005776) (lf 9224480033421971603530) (lf 783713206245908614)) (node (lf 450599) (lf 6862945485923151052828) (lf 450599) (lf 450599)) (node (lf 7986667591) (lf 8855419042361449857082) (lf 7986667591) (lf 7986667591)) (node (lf 66528440295481) (lf 1126027460996972648) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 87421711769747) (lf 1080956277062393896) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228341815) (lf 7600959365160463040542) (lf 4228341815) (lf 4228341815)) (node (lf 9224362949183415074970) (lf 8855419057754612645974) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2105599) (lf 9076545758776975998988) (lf 2105599) (lf 2105599))) (node (node (lf 125905424130181) (lf 981902372551442499) (lf 125905424130181) (lf 125905424130181)) (node (lf 1646665) (lf 9372080988917983051816) (lf 1646665) (lf 1646665)) (node (lf 1990885) (lf 141296773791758) (lf 1990885) (lf 1990885)) (node (lf 3195173) (lf 747687700647411732) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1155085) (lf 3228009) (lf 9002920925262728740900) (lf 1155085)) (node (lf 855780697969049742) (lf 7379409281792660979736) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16174948557) (lf 8043618185729653817398) (lf 16174948557) (lf 16174948557)) (node (lf 1675407239156768820) (lf 1157552658723962918) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 6493974569610265067656) (lf 819738699561877528) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 8120639541) (lf 7527109337371195686940) (lf 8120639541) (lf 8120639541)) (node (lf 5973401685) (lf 9150548940839411433544) (lf 5973401685) (lf 5973401685)) (node (lf 68727731871803) (lf 9224011622776840503304) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 33537051025429) (lf 1116988373153112110) (lf 33537051025429) (lf 33537051025429)) (node (lf 12819226783) (lf 9150566932148176764958) (lf 12819226783) (lf 12819226783)) (node (lf 14832853149) (lf 9372081032898448162936) (lf 14832853149) (lf 14832853149)) (node (lf 3416479) (lf 1044913185855012878) (lf 3416479) (lf 3416479))) (node (node (lf 127005338443943) (lf 1144046255204073539) (lf 127005338443943) (lf 127005338443943)) (node (lf 1044953874766045382) (lf 7600878309163263246382) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1108013067185733798) (lf 1157559254183215118) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3227955) (lf 15570108436) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 106662426886276) (lf 3342663) (lf 7748371185964799000602) (lf 106662426886276)) (node (lf 89464347826477860678565896) (lf 7895918111459421437968) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 6241755211) (lf 9371873826633658515502) (lf 6241755211) (lf 6241755211)) (node (lf 132506789159081) (lf 141303753916436) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 918820095555379332) (lf 3228023) (lf 9224281855247157641254) (lf 918820095555379332)) (node (lf 168229171806260) (lf 8043618169236979400728) (lf 168229171806260) (lf 168229171806260)) (node (lf 8929206032956583854226) (lf 9150548930943806783542) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 69827109511255) (lf 17248977012) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 152837887868952) (lf 963856087936163868) (lf 152837887868952) (lf 152837887868952)) (node (lf 11585104751533025091610) (lf 9372026939125384740892) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 9150562459341049888920) (lf 9150666036628746534988) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 8389615677) (lf 639588114242846732) (lf 8389615677) (lf 8389615677))) (node (node (lf 6375596047) (lf 981891933633462330) (lf 6375596047) (lf 6375596047)) (node (lf 2105505) (lf 7379535391378320605224) (lf 2105505) (lf 2105505)) (node (lf 14967038159) (lf 891801246032773128) (lf 14967038159) (lf 14967038159)) (node (lf 3490065) (lf 8560036925811680657422) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1188972293469110281) (lf 3227987) (lf 9076689881661633511450) (lf 1188972293469110281)) (node (lf 8560118005452542083208) (lf 8043618164838932889616) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 100948774286038799349235726) (lf 7896026217641687826484) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8523751503) (lf 1157552657918656538) (lf 8523751503) (lf 8523751503))) (node (node (lf 9961593097067841052682) (lf 3277179) (lf 135254024044626) (lf 9961593097067841052682)) (node (lf 103366442524836) (lf 6715326497336932417564) (lf 103366442524836) (lf 103366442524836)) (node (lf 134155184283858) (lf 9298077849736501100602) (lf 134155184283858) (lf 134155184283858)) (node (lf 140204310323415) (lf 1157552661139882058) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 50029859676187) (lf 954849988058832926) (lf 50029859676187) (lf 50029859676187)) (node (lf 8389107741) (lf 7896017198347805163550) (lf 8389107741) (lf 8389107741)) (node (lf 138003676356819) (lf 9150666037728258162766) (lf 138003676356819) (lf 138003676356819)) (node (lf 115457138711704186634616894) (lf 1107962482066096140) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1319057) (lf 954876376337989699) (lf 1319057) (lf 1319057)) (node (lf 113812943986823) (lf 9150512894450206359592) (lf 113812943986823) (lf 113812943986823)) (node (lf 1810649) (lf 17248124940) (lf 1810649) (lf 1810649)) (node (lf 3490073) (lf 9224281842053018107918) (lf 3490073) (lf 3490073)))) (node (node (node (lf 6198790635083801870468) (lf 3473761) (lf 9224119724561060380708) (lf 6198790635083801870468)) (node (lf 12684992653) (lf 9298275985030361579536) (lf 12684992653) (lf 12684992653)) (node (lf 5436448841) (lf 9150539922645040398388) (lf 5436448841) (lf 5436448841)) (node (lf 16577896691) (lf 1157560355171254308) (lf 16577896691) (lf 16577896691))) (node (node (lf 927837191354310790) (lf 837748700024881168) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 135802102669479) (lf 8043555121041219354652) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415303) (lf 9150666026733141884986) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775554793) (lf 1126035157578367094) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 120409073885339) (lf 819749694678155308) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228309039) (lf 8043699237328807100446) (lf 4228309039) (lf 4228309039)) (node (lf 6241869901) (lf 9298239994716249522262) (lf 6241869901) (lf 6241869901)) (node (lf 3162371) (lf 127552744914956) (lf 3162371) (lf 3162371))) (node (node (lf 1026919682631073957) (lf 1135024762163740739) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 57729259986953) (lf 8043699245025388494892) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990851) (lf 747686058359308302) (lf 1990851) (lf 1990851)) (node (lf 3326245) (lf 945846087204503572) (lf 3326245) (lf 3326245)))) (node (node (node (lf 42333143965709) (lf 3244397) (lf 9002956954059747770404) (lf 42333143965709)) (node (lf 3288702993) (lf 9371657641756916432920) (lf 3288702993) (lf 3288702993)) (node (lf 16174948497) (lf 7896107283534492270646) (lf 16174948497) (lf 16174948497)) (node (lf 139104933028069) (lf 1157560355305472038) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 7674638256168252833928) (lf 927825091357073432) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416639157) (lf 8855274910680699322396) (lf 12416639157) (lf 12416639157)) (node (lf 5973385289) (lf 9298239987019668127816) (lf 5973385289) (lf 5973385289)) (node (lf 1702429936633724986) (lf 84671522357256) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 85837127663781805736280084) (lf 1080962874132160564) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516145) (lf 9298239963929923944478) (lf 516145) (lf 516145)) (node (lf 16980353229) (lf 141302814277665) (lf 16980353229) (lf 16980353229)) (node (lf 3547567) (lf 6051225688587089690638) (lf 3547567) (lf 3547567))) (node (node (lf 127005875364007) (lf 1144052852273938499) (lf 127005875364007) (lf 127005875364007)) (node (lf 8560262142083443769480) (lf 8043618181331607306286) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129453998121) (lf 88521021014036) (lf 62129453998121) (lf 62129453998121)) (node (lf 3424565) (lf 1107994367903711252) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 90169349832837) (lf 3457353) (lf 91269800181786) (lf 90169349832837)) (node (lf 128104447402149) (lf 6420223621556246741008) (lf 128104447402149) (lf 128104447402149)) (node (lf 121509793849485) (lf 9150548926545760272430) (lf 121509793849485) (lf 121509793849485)) (node (lf 8855486620552901755048) (lf 1157516374034399258) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1171471) (lf 3342711) (lf 115462009143366) (lf 1171471)) (node (lf 1482805) (lf 9298113859841822457880) (lf 1482805) (lf 1482805)) (node (lf 64327672045651) (lf 9371927874227233570870) (lf 64327672045651) (lf 64327672045651)) (node (lf 1684415537923153974) (lf 17249026170) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1677893641) (lf 1116978477548462108) (lf 1677893641) (lf 1677893641)) (node (lf 16845889723) (lf 7379454321087469649950) (lf 16845889723) (lf 16845889723)) (node (lf 52232909840411) (lf 9372062994310682837068) (lf 52232909840411) (lf 52232909840411)) (node (lf 139105067245789) (lf 78074720927756) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 999887088878043278) (lf 927851479636181059) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 614467) (lf 9150422822457658785832) (lf 614467) (lf 614467)) (node (lf 14966972575) (lf 1044923633363648520) (lf 14966972575) (lf 14966972575)) (node (lf 3277077) (lf 108861181181966) (lf 3277077) (lf 3277077)))) (node (node (node (lf 92918464454791) (lf 3391829) (lf 9076843004048964386842) (lf 92918464454791)) (node (lf 12483674284) (lf 9298077826646756917264) (lf 12483674284) (lf 12483674284)) (node (lf 122609439695047) (lf 7822257255745224917044) (lf 122609439695047) (lf 122609439695047)) (node (lf 201219084517454) (lf 1157560354500165658) (lf 201219084517454) (lf 201219084517454))) (node (node (lf 96216999387271) (lf 3416479) (lf 137454523727976) (lf 96216999387271)) (node (lf 134153036538020) (lf 7600770212876601507868) (lf 134153036538020) (lf 134153036538020)) (node (lf 5973401671) (lf 9150512904345811009594) (lf 5973401671) (lf 5973401671)) (node (lf 9372063017957968363734) (lf 1157562556744679498) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 32437673615371) (lf 1080950779504255006) (lf 32437673615371) (lf 32437673615371)) (node (lf 16980091067) (lf 7896026205547059920926) (lf 16980091067) (lf 16980091067)) (node (lf 138003407855819) (lf 9372062995410194464846) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445881521099733975230) (lf 7748326142271943819276) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 160531650773029) (lf 1080977167783411779) (lf 160531650773029) (lf 160531650773029)) (node (lf 118211393151111) (lf 8855401018067335692328) (lf 118211393151111) (lf 118211393151111)) (node (lf 1777873) (lf 1157540562351046668) (lf 1777873) (lf 1777873)) (node (lf 3293467) (lf 9076897040647423164430) (lf 3293467) (lf 3293467)))) (node (node (node (lf 7379454317793767399558) (lf 3162467) (lf 127554355527716) (lf 7379454317793767399558)) (node (lf 4228243471) (lf 6862891440528599253016) (lf 4228243471) (lf 4228243471)) (node (lf 5436416017) (lf 9150566944242804670516) (lf 5436416017) (lf 5436416017)) (node (lf 16577880275) (lf 17248337958) (lf 16577880275) (lf 16577880275))) (node (node (lf 82208726765350394861289480) (lf 981863889644314640) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 135252682408119) (lf 9297969746852769595420) (lf 135252682408119) (lf 135252682408119)) (node (lf 135804653068487) (lf 8855355999663247949896) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445854497302812360920) (lf 6124949611188743929864) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 120409073868947) (lf 1080958476085649452) (lf 120409073868947) (lf 120409073868947)) (node (lf 8523341855) (lf 8043708244528061857822) (lf 8523341855) (lf 8523341855)) (node (lf 8389369941) (lf 9372081014206750490710) (lf 8389369941) (lf 8389369941)) (node (lf 3227907) (lf 7453376395475658784780) (lf 3227907) (lf 3227907))) (node (node (lf 1368103) (lf 1117012562409111619) (lf 1368103) (lf 1368103)) (node (lf 12101532535098123534344) (lf 9371909854331165917228) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16443547813) (lf 891801246435426318) (lf 16443547813) (lf 16443547813)) (node (lf 3260711) (lf 909818389160312852) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9887797112474236461066) (lf 3244399) (lf 9224416962136467374116) (lf 9887797112474236461066)) (node (lf 11879702701) (lf 7379454317788934766616) (lf 11879702701) (lf 11879702701)) (node (lf 1522266157846519874) (lf 7896125297933001785398) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 136905641074869) (lf 13288874054) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 46731190542357) (lf 1080947480969371672) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416622761) (lf 7896107269240841109532) (lf 12416622761) (lf 12416622761)) (node (lf 5973286937) (lf 7822347340931912024140) (lf 5973286937) (lf 5973286937)) (node (lf 139105067032763) (lf 91268592222216) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 121506572230797) (lf 918834384642531382) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564849) (lf 7379481348182792060968) (lf 1564849) (lf 1564849)) (node (lf 6376087631) (lf 1157502079175065608) (lf 6376087631) (lf 6376087631)) (node (lf 3293449) (lf 7748326143371455447054) (lf 3293449) (lf 3293449))) (node (node (lf 1035927981128999046) (lf 7895891089861657165840) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 50033081278475) (lf 8855337970971087274030) (lf 50033081278475) (lf 50033081278475)) (node (lf 1621357445551554600) (lf 91270269943828) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3350935) (lf 1098989367538040852) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 17314627594) (lf 3506497) (lf 1108000964973576212) (lf 17314627594)) (node (lf 57727112241189) (lf 6715317483540607893520) (lf 57727112241189) (lf 57727112241189)) (node (lf 120410416455883) (lf 9371864819434403758126) (lf 120410416455883) (lf 120410416455883)) (node (lf 132506789388489) (lf 2105364) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 112710479126669) (lf 3482023) (lf 127554489745446) (lf 112710479126669)) (node (lf 11879686289) (lf 7896017195049270280216) (lf 11879686289) (lf 11879686289)) (node (lf 133605361377491) (lf 8043708257722201391158) (lf 133605361377491) (lf 133605361377491)) (node (lf 9298276040563618513108) (lf 14093533217) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1243039680132481045) (lf 878288799225069596) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 16711622809) (lf 8043735265026314502172) (lf 16711622809) (lf 16711622809)) (node (lf 14564384921) (lf 9150539935839179931724) (lf 14564384921) (lf 14564384921)) (node (lf 1144052860663513274) (lf 134149546344456) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 990895282853224588) (lf 1116992771199623222) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1548449) (lf 7379517376979811090472) (lf 1548449) (lf 1548449)) (node (lf 6376054815) (lf 725164211529007112) (lf 6376054815) (lf 6376054815)) (node (lf 3162383) (lf 90169483231246) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13355835527) (lf 3293515) (lf 115459056353306) (lf 13355835527)) (node (lf 128104447402121) (lf 8855220860888101011472) (lf 128104447402121) (lf 128104447402121)) (node (lf 120960038027404) (lf 9372026949020989390894) (lf 120960038027404) (lf 120960038027404)) (node (lf 8389533741) (lf 891801247240732698) (lf 8389533741) (lf 8389533741))) (node (node (lf 43432789811215) (lf 3473785) (lf 115462277578826) (lf 43432789811215)) (node (lf 3557072917) (lf 9372026936926361485336) (lf 3557072917) (lf 3557072917)) (node (lf 12544308438262711230484) (lf 9372062982216054931510) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 140204444672215) (lf 1157559257941311558) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 118757994471560) (lf 783713201077731358) (lf 118757994471560) (lf 118757994471560)) (node (lf 4094124077) (lf 8043555122140730982430) (lf 4094124077) (lf 4094124077)) (node (lf 104576584825608357357961290) (lf 9150548944137946316878) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153060609606779068) (lf 9224011624975863758860) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 270367) (lf 1135017065582231619) (lf 270367) (lf 270367)) (node (lf 1630279) (lf 9371846801737359360040) (lf 1630279) (lf 1630279)) (node (lf 729121) (lf 725157614727577612) (lf 729121) (lf 729121)) (node (lf 3227927) (lf 135249460641806) (lf 3227927) (lf 3227927)))) (node (node (node (lf 92919001325701) (lf 3424599) (lf 91270471270436) (lf 92919001325701)) (node (lf 4094009381) (lf 9150512881256066826256) (lf 4094009381) (lf 4094009381)) (node (lf 8191291231262545068174) (lf 8855337974269622157364) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 925801) (lf 1157533966891794468) (lf 925801) (lf 925801))) (node (node (lf 96217938911367) (lf 3383707) (lf 8560235117180634153034) (lf 96217938911367)) (node (lf 4228309031) (lf 9150296715071022415900) (lf 4228309031) (lf 4228309031)) (node (lf 7986667603) (lf 8855401027962940342330) (lf 7986667603) (lf 7986667603)) (node (lf 9372058511608756486326) (lf 1157562557281550418) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10404368998033204142090) (lf 900812289283219496) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 16980091053) (lf 9150422816960100646942) (lf 16980091053) (lf 16980091053)) (node (lf 8191345281055680184474) (lf 9372026969911710318676) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056893) (lf 91268860657676) (lf 1056893) (lf 1056893))) (node (node (lf 125905692598437) (lf 963886874261880899) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486430125394151096454) (lf 9298239969427482083368) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9445732885817342951584) (lf 1157560353560641548) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3490079) (lf 891797393312530452) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1812062219) (lf 3342691) (lf 9224263839749136498724) (lf 1812062219)) (node (lf 11745419407) (lf 6641539518842936737816) (lf 11745419407) (lf 11745419407)) (node (lf 16174948559) (lf 9372062981116543303732) (lf 16174948559) (lf 16174948559)) (node (lf 68727597867061) (lf 945847192018108454) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 97316511015053) (lf 756688304778575896) (lf 97316511015053) (lf 97316511015053)) (node (lf 8120639543) (lf 8855256896282189807644) (lf 8120639543) (lf 8120639543)) (node (lf 1108007568621101254) (lf 9298086864632337252424) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 2056315) (lf 78074452492296) (lf 2056315) (lf 2056315))) (node (node (lf 981886983952621714) (lf 927837185984978990) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819292335) (lf 8043744273325080887326) (lf 12819292335) (lf 12819292335)) (node (lf 14832853205) (lf 9298276037806919712880) (lf 14832853205) (lf 14832853205)) (node (lf 3318163) (lf 747675606019375118) (lf 3318163) (lf 3318163))) (node (node (lf 161631833538599) (lf 1117024662070427760) (lf 161631833538599) (lf 161631833538599)) (node (lf 119310502125705) (lf 9298276000423524368428) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781959) (lf 1157540562485264398) (lf 16577781959) (lf 16577781959)) (node (lf 3391789) (lf 13288128532) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1204359) (lf 3211591) (lf 90170288537626) (lf 1204359)) (node (lf 57727112224777) (lf 6715326490739862650896) (lf 57727112224777) (lf 57727112224777)) (node (lf 119860593516738) (lf 8855364992568851546158) (lf 119860593516738) (lf 119860593516738)) (node (lf 128108474212521) (lf 141301337702420) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 112711552835717) (lf 3342709) (lf 8560199068592405823526) (lf 112711552835717)) (node (lf 16174686353) (lf 7896026202248525037592) (lf 16174686353) (lf 16174686353)) (node (lf 8929206034056162730178) (lf 8855392018564662329398) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9298262528114529304756) (lf 15570575464) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 5838921753) (lf 900805692213452828) (lf 5838921753) (lf 5838921753)) (node (lf 8254890043) (lf 9298140883638609985564) (lf 8254890043) (lf 8254890043)) (node (lf 16711885001) (lf 9298122895628379537484) (lf 16711885001) (lf 16711885001)) (node (lf 2072701) (lf 8560199052099731406856) (lf 2072701) (lf 2072701))) (node (node (lf 6375596059) (lf 927843783054745658) (lf 6375596059) (lf 6375596059)) (node (lf 2105529) (lf 8855256902879259574312) (lf 2105529) (lf 2105529)) (node (lf 14967070927) (lf 10805641224) (lf 14967070927) (lf 14967070927)) (node (lf 3408145) (lf 9224110705267177717774) (lf 3408145) (lf 3408145)))) (node (node (node (lf 40133852274697) (lf 3293521) (lf 137449289236506) (lf 40133852274697)) (node (lf 6789194545579406164104) (lf 8855256889685120040976) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 43435743043599) (lf 7379517383576880857140) (lf 43435743043599) (lf 43435743043599)) (node (lf 200119438671916) (lf 945844442769276954) (lf 200119438671916) (lf 200119438671916))) (node (node (lf 43433863536651) (lf 3195259) (lf 137452510462026) (lf 43433863536651)) (node (lf 93091568025198314593222676) (lf 6346391615862070296604) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 120960776315090) (lf 9150485882748046737466) (lf 120960776315090) (lf 120960776315090)) (node (lf 140204310421719) (lf 945866983227408458) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1269787) (lf 900806791725080606) (lf 1269787) (lf 1269787)) (node (lf 8389107765) (lf 6715425577628246376478) (lf 8389107765) (lf 8389107765)) (node (lf 138003542139083) (lf 9150566958536455831630) (lf 138003542139083) (lf 138003542139083)) (node (lf 8523833439) (lf 909804095509004300) (lf 8523833439) (lf 8523833439))) (node (node (lf 1319071) (lf 1135019264605519939) (lf 1319071) (lf 1319071)) (node (lf 1468220762757849154) (lf 9371864816135868874792) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1827025) (lf 1157509776025010188) (lf 1827025) (lf 1827025)) (node (lf 3408153) (lf 8560181040999756775438) (lf 3408153) (lf 3408153)))) (node (node (node (lf 110511187435657) (lf 3375457) (lf 8560036937906308562980) (lf 110511187435657)) (node (lf 11879686285) (lf 9150666003643397701648) (lf 11879686285) (lf 11879686285)) (node (lf 5436465225) (lf 9298086853637220974644) (lf 5436465225) (lf 5436465225)) (node (lf 140753663492272) (lf 1044925284308811812) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 927828394321764486) (lf 711647910458277904) (lf 9076843034835289964626) (lf 927828394321764486)) (node (lf 7986405415) (lf 7379454319987958022172) (lf 7986405415) (lf 7986405415)) (node (lf 103367511432038939215151174) (lf 9150566947541339553850) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 113643749955258445950812216) (lf 1157562558757945448) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 102815008792731) (lf 1116985074618228776) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341807) (lf 7896107270340352737310) (lf 4228341807) (lf 4228341807)) (node (lf 9224371956382669815962) (lf 9298140915524447191126) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105597) (lf 108861046964236) (lf 2105597) (lf 2105597))) (node (node (lf 99517413499013) (lf 981902379597906006) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874311) (lf 9371765739143089799212) (lf 57729796874311) (lf 57729796874311)) (node (lf 1876163) (lf 725164211931660302) (lf 1876163) (lf 1876163)) (node (lf 3227941) (lf 11006148628) (lf 3227941) (lf 3227941)))) (node (node (node (lf 15944059559947) (lf 3342697) (lf 9076707901557701165092) (lf 15944059559947)) (node (lf 3288719405) (lf 7600770210677578252312) (lf 3288719405) (lf 3288719405)) (node (lf 14027432081) (lf 8855274924974350483510) (lf 14027432081) (lf 14027432081)) (node (lf 1675405039931916340) (lf 1098969579348983846) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 7674566190327676371080) (lf 837753098071392280) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3825541145) (lf 7822257242551085383708) (lf 3825541145) (lf 3825541145)) (node (lf 5973401673) (lf 8855419050058031251528) (lf 5973401673) (lf 5973401673)) (node (lf 69827243499579) (lf 9126969352) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 33537051025421) (lf 1135002771931029550) (lf 33537051025421) (lf 33537051025421)) (node (lf 17114325167) (lf 9298140884738121613342) (lf 17114325167) (lf 17114325167)) (node (lf 14832804045) (lf 10805583892) (lf 14832804045) (lf 14832804045)) (node (lf 3449251) (lf 1098956382188765198) (lf 3449251) (lf 3449251))) (node (node (lf 127005875314855) (lf 1144046259834699888) (lf 127005875314855) (lf 127005875314855)) (node (lf 972891882211819656) (lf 7822239238048180518958) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1908841) (lf 1157560353694859278) (lf 1908841) (lf 1908841)) (node (lf 3277107) (lf 16375513108) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 9463472261) (lf 3375433) (lf 9002749782979330211866) (lf 9463472261)) (node (lf 97318121824421) (lf 8043492064049366286352) (lf 97318121824421) (lf 97318121824421)) (node (lf 5167996941) (lf 8855392014166615818286) (lf 5167996941) (lf 5167996941)) (node (lf 136904835670185) (lf 141304022384660) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 918828891648401540) (lf 3252619) (lf 9002956955159259398182) (lf 918828891648401540)) (node (lf 20535754804) (lf 7896107267041817853976) (lf 20535754804) (lf 20535754804)) (node (lf 8929206034056095482002) (lf 9298122883533751631926) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 69827109511223) (lf 16510099574) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 152837888065560) (lf 981870486714081308) (lf 152837888065560) (lf 152837888065560)) (node (lf 12685107355) (lf 9372080982320913285148) (lf 12685107355) (lf 12685107355)) (node (lf 1794139) (lf 9298239989218691383372) (lf 1794139) (lf 1794139)) (node (lf 8389566557) (lf 5682236762817187397644) (lf 8389566557) (lf 8389566557))) (node (node (lf 6375858207) (lf 1080966172667043898) (lf 6375858207) (lf 6375858207)) (node (lf 9445588753034933305504) (lf 7600896320263237877800) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587351) (lf 1157533965012746248) (lf 17114587351) (lf 17114587351)) (node (lf 3522833) (lf 9002758783581515202574) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1188989885655154697) (lf 3277139) (lf 8560235090792355086362) (lf 1188989885655154697)) (node (lf 8560118009301034123400) (lf 7600959357463881646096) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 114912858300615) (lf 8043600170231632674868) (lf 114912858300615) (lf 114912858300615)) (node (lf 8523751471) (lf 1157559254988521498) (lf 8523751471) (lf 8523751471))) (node (node (lf 9961593105863934074890) (lf 3309947) (lf 137453047332946) (lf 9961593105863934074890)) (node (lf 1098981675520925860) (lf 6862900449926877265948) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 134155184308437) (lf 9371864826031473524794) (lf 134155184308437) (lf 134155184308437)) (node (lf 140204310323383) (lf 1098989370558283850) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 32437539397643) (lf 963857187447791646) (lf 32437539397643) (lf 32437539397643)) (node (lf 12685107381) (lf 8043591150937750011934) (lf 12685107381) (lf 12685107381)) (node (lf 122610245066907) (lf 9298239990318203011150) (lf 122610245066907) (lf 122610245066907)) (node (lf 140204578889919) (lf 6051225687487578062860) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1351717) (lf 963883575726948419) (lf 1351717) (lf 1351717)) (node (lf 127008023060679) (lf 9298086847040151207976) (lf 127008023060679) (lf 127008023060679)) (node (lf 1810641) (lf 891801246301208588) (lf 1810641) (lf 1810641)) (node (lf 3195163) (lf 8560235084195285319694) (lf 3195163) (lf 3195163)))) (node (node (node (lf 7379382255801213173892) (lf 3490145) (lf 108862657576996) (lf 7379382255801213173892)) (node (lf 846773498580074636) (lf 9372080975723843518480) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7583965261) (lf 9298113875234985246772) (lf 7583965261) (lf 7583965261)) (node (lf 16846332147) (lf 11140382753) (lf 16846332147) (lf 16846332147))) (node (node (lf 1187857) (lf 900799095143686160) (lf 1187857) (lf 1187857)) (node (lf 135802505322663) (lf 6715425576528734748700) (lf 135802505322663) (lf 135802505322663)) (node (lf 122609976631495) (lf 9298239979323086733370) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905775554777) (lf 1157562559697469558) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 102815008776339) (lf 918828887084392492) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228309023) (lf 8855355976573503766558) (lf 4228309023) (lf 4228309023)) (node (lf 8389369947) (lf 9372026971011221946454) (lf 8389369947) (lf 8389369947)) (node (lf 3187075) (lf 134149814779916) (lf 3187075) (lf 3187075))) (node (node (lf 1026915284316102788) (lf 1144031961552699459) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 12101532535098593321030) (lf 9371864818334892130348) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 133056343867586) (lf 1157516373229092878) (lf 133056343867586) (lf 133056343867586)) (node (lf 3162407) (lf 1107975676205760532) (lf 3162407) (lf 3162407)))) (node (node (node (lf 42334217707533) (lf 3309933) (lf 9076743930354720194596) (lf 42334217707533)) (node (lf 3288670225) (lf 6420223625954293252120) (lf 3288670225) (lf 3288670225)) (node (lf 1728595) (lf 8855337975369133785142) (lf 1728595) (lf 1728595)) (node (lf 139104933028053) (lf 1125991177113255974) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14161240211) (lf 954846689523949592) (lf 14161240211) (lf 14161240211)) (node (lf 12416639145) (lf 9150422815860589019164) (lf 12416639145) (lf 12416639145)) (node (lf 8120901717) (lf 9372026963314640552008) (lf 8120901717) (lf 8120901717)) (node (lf 140204713140443) (lf 8559982879317617229832) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 85837127663781805736280076) (lf 1135006070465912884) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 96718788214909369626001440) (lf 9372026940224896368670) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832738461) (lf 141303753916449) (lf 14832738461) (lf 14832738461)) (node (lf 3178761) (lf 6125012664882062114830) (lf 3178761) (lf 3178761))) (node (node (lf 819750800968704134) (lf 1144052856904466556) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1044953874766045320) (lf 9297996778346138517550) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 66527500509225) (lf 141297579147284) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359035) (lf 1126008766681628692) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 9597689991) (lf 3490121) (lf 8560036932408750424090) (lf 9597689991)) (node (lf 97318121824393) (lf 6715371526736136437776) (lf 97318121824393) (lf 97318121824393)) (node (lf 120960239378634) (lf 9371909855430677545006) (lf 120960239378634) (lf 120960239378634)) (node (lf 9150634525732254580904) (lf 10335035418) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 17043571204107) (lf 3375481) (lf 127556637229126) (lf 17043571204107)) (node (lf 3825639445) (lf 8043744270026546003992) (lf 3825639445) (lf 3825639445)) (node (lf 64327135158293) (lf 9150666024534118629430) (lf 64327135158293) (lf 64327135158293)) (node (lf 1684412239320891446) (lf 909835987185123398) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 3825410057) (lf 1134992876326379548) (lf 3825410057) (lf 3825410057)) (node (lf 16845856923) (lf 7895963155152276619294) (lf 16845856923) (lf 16845856923)) (node (lf 67626072694859) (lf 9372081008709192351820) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067245757) (lf 7305550241306580729868) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 999903581619609754) (lf 963880277192015939) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 680003) (lf 7600959370658021179432) (lf 680003) (lf 680003)) (node (lf 17114587295) (lf 1157552656710696968) (lf 17114587295) (lf 17114587295)) (node (lf 3293461) (lf 111060204470286) (lf 3293461) (lf 3293461)))) (node (node (node (lf 110510650499207) (lf 3424597) (lf 9224416956638909235226) (lf 110510650499207)) (node (lf 1425580) (lf 9371864802941729341456) (lf 1425580) (lf 1425580)) (node (lf 113813078204559) (lf 8043618184630142189620) (lf 113813078204559) (lf 113813078204559)) (node (lf 201219084517422) (lf 1157562553523453978) (lf 201219084517422) (lf 201219084517422))) (node (node (lf 113809185431687) (lf 3441021) (lf 135256305746036) (lf 113809185431687)) (node (lf 1098981675520925860) (lf 7822131141761518780444) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 65427317907539) (lf 9298086856935755857978) (lf 65427317907539) (lf 65427317907539)) (node (lf 9372063017957968363702) (lf 1157552661676752978) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 50029859659787) (lf 1116979577060089886) (lf 50029859659787) (lf 50029859659787)) (node (lf 12685058221) (lf 8043600158137004769310) (lf 12685058221) (lf 12685058221)) (node (lf 120410684874907) (lf 9372081009808703979598) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153061709118423230) (lf 6125057699778824273932) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 160532187643941) (lf 1135020364117164099) (lf 160532187643941) (lf 160532187643941)) (node (lf 127007486173319) (lf 9150548923247225389096) (lf 127007486173319) (lf 127007486173319)) (node (lf 2105561) (lf 1044923633632083980) (lf 2105561) (lf 2105561)) (node (lf 3391773) (lf 9224470993237368012814) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7379454317793767399556) (lf 3195235) (lf 134151425392676) (lf 7379454317793767399556)) (node (lf 11879702695) (lf 7895909108658213191704) (lf 11879702695) (lf 11879702695)) (node (lf 7583965201) (lf 9298140896832749518900) (lf 7583965201) (lf 7583965201)) (node (lf 16846315731) (lf 891803996489564198) (lf 16846315731) (lf 16846315731))) (node (node (lf 82209907429036952849072140) (lf 1080943082922860560) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 135252279746726) (lf 6863008536317934354460) (lf 135252279746726) (lf 135252279746726)) (node (lf 9076798002144061571270) (lf 9298077857433082495048) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854497302812360888) (lf 76974940848136) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 837756402579759250) (lf 1135001672419401772) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819325111) (lf 8855364983772758523934) (lf 12819325111) (lf 12819325111)) (node (lf 6241820701) (lf 9150666044325327929434) (lf 6241820701) (lf 6241820701)) (node (lf 3252619) (lf 8560199054298754662412) (lf 3252619) (lf 3252619))) (node (node (lf 30239724216359) (lf 1135026961187029059) (lf 30239724216359) (lf 30239724216359)) (node (lf 99135754527527676485877768) (lf 8855419034664868462636) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 134155989721252) (lf 1157533965415399438) (lf 134155989721252) (lf 134155989721252)) (node (lf 3309863) (lf 945847186716147732) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9887797121270329483274) (lf 3260783) (lf 9224480012531250675748) (lf 9887797121270329483274)) (node (lf 11879702697) (lf 7895963151853741735960) (lf 11879702697) (lf 11879702697)) (node (lf 120410953392339) (lf 9150503894947532996662) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664461525) (lf 13288611910) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 46732801155093) (lf 1116976278525206552) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416622745) (lf 8043681221830785957916) (lf 12416622745) (lf 12416622745)) (node (lf 8120901657) (lf 8855365009061525962828) (lf 8120901657) (lf 8120901657)) (node (lf 140204578857147) (lf 108860778528776) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 846764701413228684) (lf 927841584031490102) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1564833) (lf 7600842277067709333544) (lf 1564833) (lf 1564833)) (node (lf 8523604059) (lf 725157614459142152) (lf 8523604059) (lf 8523604059)) (node (lf 3326217) (lf 9002704740385986658318) (lf 3326217) (lf 3326217))) (node (node (lf 1035927981531652230) (lf 8043465042451602014224) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12175256455500821782594) (lf 7600977388355065577518) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 1621361843598065704) (lf 141298384551956) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3375425) (lf 1107996566926999572) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 1106053) (lf 3522881) (lf 1108013059601661972) (lf 1106053)) (node (lf 57727112241161) (lf 6862891436130552741904) (lf 57727112241161) (lf 57727112241161)) (node (lf 981897982156300482) (lf 7822347324439237607470) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 132506789388457) (lf 141300532297748) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 112711552868493) (lf 3178869) (lf 134151559610406) (lf 112711552868493)) (node (lf 16174686381) (lf 9150395792063801491480) (lf 16174686381) (lf 16174686381)) (node (lf 120410953375891) (lf 8855364996966898057270) (lf 120410953375891) (lf 120410953375891)) (node (lf 9298276040563618513076) (lf 14094180434) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1243039680132513813) (lf 819740898585133084) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 9150418326558640242840) (lf 8855401011470265925660) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14564368585) (lf 9298113888429124780108) (lf 14564368585) (lf 14564368585)) (node (lf 1144052860663316666) (lf 135249057988616) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1302559) (lf 1135007169977540662) (lf 1302559) (lf 1302559)) (node (lf 2105533) (lf 7527091329569755938856) (lf 2105533) (lf 2105533)) (node (lf 6375989279) (lf 738678858701897736) (lf 6375989279) (lf 6375989279)) (node (lf 3211535) (lf 7453223274187839537166) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13356032135) (lf 3342667) (lf 127553684439066) (lf 13356032135)) (node (lf 97318121808009) (lf 7379517363785671557136) (lf 97318121808009) (lf 97318121808009)) (node (lf 120960239378572) (lf 9298276001523035996206) (lf 120960239378572) (lf 120960239378572)) (node (lf 7583932461) (lf 1157533966220705818) (lf 7583932461) (lf 7583932461))) (node (node (lf 43433863553039) (lf 3506553) (lf 127556905664586) (lf 43433863553039)) (node (lf 7852171301) (lf 9298275989428408090648) (lf 7852171301) (lf 7852171301)) (node (lf 134704738771155) (lf 9372080996614564446262) (lf 134704738771155) (lf 134704738771155)) (node (lf 140204444672183) (lf 1157560357452955718) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 118759605141657) (lf 810734798842003486) (lf 118759605141657) (lf 118759605141657)) (node (lf 4094124061) (lf 7600842271570151194654) (lf 4094124061) (lf 4094124061)) (node (lf 121510733439179) (lf 9298122896727891165262) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153060609204125884) (lf 738667307118788620) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 270365) (lf 1144024264971190339) (lf 270365) (lf 270365)) (node (lf 47834058006599) (lf 7822338313941447966760) (lf 47834058006599) (lf 47834058006599)) (node (lf 106390194915959185433296928) (lf 88520081440780) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3277079) (lf 137448483930126) (lf 3277079) (lf 3277079)))) (node (node (node (lf 110511187370117) (lf 3359067) (lf 7305658340891777351716) (lf 110511187370117)) (node (lf 3020201997) (lf 9371873810140984098832) (lf 3020201997) (lf 3020201997)) (node (lf 999913480378728590) (lf 7822338320538517733428) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 925777) (lf 909817295487451172) (lf 925777) (lf 925777))) (node (node (lf 113811198697607) (lf 3506559) (lf 9076743951245441122378) (lf 113811198697607)) (node (lf 516151) (lf 9297870667660967264284) (lf 516151) (lf 516151)) (node (lf 6376054855) (lf 9298122885732774887482) (lf 6376054855) (lf 6376054855)) (node (lf 2039929) (lf 1157559260223012968) (lf 2039929) (lf 2039929))) (node (node (lf 10404369013426366930954) (lf 927833887450095656) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 16980091037) (lf 9297996769550045495326) (lf 16980091037) (lf 16980091037)) (node (lf 9224371956933029675162) (lf 9298276022413756923988) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056889) (lf 7453232280287582666764) (lf 1056889) (lf 1056889))) (node (node (lf 99517145063557) (lf 1080980466318344259) (lf 99517145063557) (lf 99517145063557)) (node (lf 8486466154191170060422) (lf 9372026945722454507560) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2900034) (lf 1157562552583929868) (lf 2900034) (lf 2900034)) (node (lf 3522847) (lf 1044919782924828692) (lf 3522847) (lf 3522847)))) (node (node (node (lf 5033287691) (lf 3178857) (lf 7748542328248197529636) (lf 5033287691)) (node (lf 12819226767) (lf 6715326495137909162008) (lf 12819226767) (lf 12819226767)) (node (lf 14027448465) (lf 9372080995515052818484) (lf 14027448465) (lf 14027448465)) (node (lf 66528305913909) (lf 1157540564095877158) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 97316510998665) (lf 783709902542848024) (lf 97316510998665) (lf 97316510998665)) (node (lf 3825639465) (lf 9371765730346996776988) (lf 3825639465) (lf 3825639465)) (node (lf 1108007568553951430) (lf 9371873840927309676616) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 69827377979483) (lf 8559928836122088685576) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1286173) (lf 963865983540813870) (lf 1286173) (lf 1286173)) (node (lf 12819292319) (lf 9371909846634584522782) (lf 12819292319) (lf 12819292319)) (node (lf 14832853197) (lf 9372063014101892137072) (lf 14832853197) (lf 14832853197)) (node (lf 3326211) (lf 9529622542) (lf 3326211) (lf 3326211))) (node (node (lf 100617059377319) (lf 1135039055815114819) (lf 100617059377319) (lf 100617059377319)) (node (lf 128106595147913) (lf 9372080991117006307372) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781927) (lf 1157552657113350158) (lf 16577781927) (lf 16577781927)) (node (lf 3162419) (lf 13556596756) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1597575) (lf 3260743) (lf 7305649328194964455450) (lf 1597575)) (node (lf 57727649128457) (lf 7526983229984559317008) (lf 57727649128457) (lf 57727649128457)) (node (lf 1679437) (lf 9150512897748741242926) (lf 1679437) (lf 1679437)) (node (lf 136905372803273) (lf 141302814277652) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 112711552966797) (lf 3162487) (lf 9002920926362240368678) (lf 112711552966797)) (node (lf 8855234388183685070992) (lf 8043600154838469885976) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8043744303020015894674) (lf 9371900852629469298742) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9298276040562678857908) (lf 17248878696) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 5838921759) (lf 918820090991370268) (lf 5838921759) (lf 5838921759)) (node (lf 8254906427) (lf 9371927859933582409756) (lf 8254906427) (lf 8254906427)) (node (lf 14564270233) (lf 8855419052257054507084) (lf 14564270233) (lf 14564270233)) (node (lf 8389615733) (lf 8560235080896750436360) (lf 8389615733) (lf 8389615733))) (node (node (lf 52228882915343) (lf 963872580610580538) (lf 52228882915343) (lf 52228882915343)) (node (lf 1450145) (lf 9150404808059149271080) (lf 1450145) (lf 1450145)) (node (lf 17114587355) (lf 9127862280) (lf 17114587355) (lf 17114587355)) (node (lf 3440913) (lf 91268994875406) (lf 3440913) (lf 3440913)))) (node (node (node (lf 40134926016521) (lf 3162451) (lf 8560181047596826542106) (lf 40134926016521)) (node (lf 8560118009301034123428) (lf 9150404794865009737744) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5302214671) (lf 7527091336166825705524) (lf 5302214671) (lf 5302214671)) (node (lf 200118633070636) (lf 1157540563290570778) (lf 200118633070636) (lf 200118633070636))) (node (node (lf 43433863667727) (lf 3219847) (lf 127557442535506) (lf 43433863667727)) (node (lf 134702591025317) (lf 6420178592157042720796) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098999269854716114) (lf 8043699252721969889338) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 140204310421687) (lf 1157540566511796298) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 17044376608779) (lf 918821190502998046) (lf 17044376608779) (lf 17044376608779)) (node (lf 4094009373) (lf 7600869293167915466782) (lf 4094009373) (lf 4094009373)) (node (lf 121510733373595) (lf 9298140911126400680014) (lf 121510733373595) (lf 121510733373595)) (node (lf 8523833407) (lf 1044912086343385100) (lf 8523833407) (lf 8523833407))) (node (node (lf 1319069) (lf 1144026463994478659) (lf 1319069) (lf 1319069)) (node (lf 118211393167559) (lf 7896134297435675148328) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105567) (lf 747686058225090572) (lf 2105567) (lf 2105567)) (node (lf 3424537) (lf 9224263827654508593166) (lf 3424537) (lf 3424537)))) (node (node (node (lf 110512261177481) (lf 3408225) (lf 9002758795676143108132) (lf 110512261177481)) (node (lf 12684992677) (lf 9298239956233342550032) (lf 12684992677) (lf 12684992677)) (node (lf 7583965263) (lf 8043735278220454035508) (lf 7583965263) (lf 7583965263)) (node (lf 140753663295664) (lf 1157552658589745188) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 927837190414786694) (lf 783705504496336912) (lf 9224480056511715786868) (lf 927837190414786694)) (node (lf 974903) (lf 8043537106642709839900) (lf 974903) (lf 974903)) (node (lf 119311441748167) (lf 9298140900131284402234) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955258445145505848) (lf 1157560360539963508) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 102814874558611) (lf 1144006672785104936) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228341791) (lf 8043681222930297585694) (lf 4228341791) (lf 4228341791)) (node (lf 1810525) (lf 9371927891819419615318) (lf 1810525) (lf 1810525)) (node (lf 2105593) (lf 111060070252556) (lf 2105593) (lf 2105593))) (node (node (lf 125906229502117) (lf 1080981565829988419) (lf 125906229502117) (lf 125906229502117)) (node (lf 57730333745223) (lf 8043618180232095678508) (lf 57730333745223) (lf 57730333745223)) (node (lf 1990887) (lf 1157509776159227918) (lf 1990887) (lf 1990887)) (node (lf 3260709) (lf 891802890870751252) (lf 3260709) (lf 3260709)))) (node (node (node (lf 42333143932939) (lf 3178861) (lf 9224281854147646013476) (lf 42333143932939)) (node (lf 3288719377) (lf 7895918115857467949080) (lf 3288719377) (lf 3288719377)) (node (lf 16174948553) (lf 9297996782744185028662) (lf 16174948553) (lf 16174948553)) (node (lf 1675407238955171892) (lf 1157559255793827878) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 7674638256168252850316) (lf 900803493190197272) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8120639529) (lf 7896044218846057807900) (lf 8120639529) (lf 8120639529)) (node (lf 8120901719) (lf 9150566955237920948296) (lf 8120901719) (lf 8120901719)) (node (lf 1702429936701104218) (lf 945830694041583624) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 51129237069837) (lf 1144009971319988270) (lf 51129237069837) (lf 51129237069837)) (node (lf 17114325151) (lf 9371927861033094037534) (lf 17114325151) (lf 17114325151)) (node (lf 16980353237) (lf 2105377) (lf 16980353237) (lf 16980353237)) (node (lf 3482023) (lf 1107963581577723918) (lf 3482023) (lf 3482023))) (node (node (lf 127004935774343) (lf 1135043453861691459) (lf 127004935774343) (lf 127004935774343)) (node (lf 1044949476249747592) (lf 7896026214343152943150) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 66528037642313) (lf 1125988427059118094) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309875) (lf 16509747220) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 11074084997) (lf 3408201) (lf 9076536759274302636058) (lf 11074084997)) (node (lf 101716168335525) (lf 8855148803294062952464) (lf 101716168335525) (lf 101716168335525)) (node (lf 5436448781) (lf 9371900848231422787630) (lf 5436448781) (lf 5436448781)) (node (lf 9150666052579048063176) (lf 738678859909857306) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 918828892453732493) (lf 3277175) (lf 9076897053841562697766) (lf 918828892453732493)) (node (lf 20535787572) (lf 9371864807339775852568) (lf 20535787572) (lf 20535787572)) (node (lf 1744981) (lf 8855419040162426601526) (lf 1744981) (lf 1744981)) (node (lf 66528440148023) (lf 17248993398) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 152837888065566) (lf 981891931620196380) (lf 152837888065566) (lf 152837888065566)) (node (lf 16845873339) (lf 6420223629252828135454) (lf 16845873339) (lf 16845873339)) (node (lf 67626206978123) (lf 9372026965513663807564) (lf 67626206978123) (lf 67626206978123)) (node (lf 8389566525) (lf 6051171644292049518604) (lf 8389566525) (lf 8389566525))) (node (node (lf 86441664369572614550798350) (lf 1135009369000796218) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1597507) (lf 8043618178033072422952) (lf 1597507) (lf 1597507)) (node (lf 14967038111) (lf 909815644542287880) (lf 14967038111) (lf 14967038111)) (node (lf 3178773) (lf 9076545759876487626766) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1188989886728896521) (lf 3293523) (lf 9002956948562189631514) (lf 1188989886728896521)) (node (lf 8560118009301034107016) (lf 7896107262643771342864) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 114912858300559) (lf 8855256909476329340980) (lf 114912858300559) (lf 114912858300559)) (node (lf 7583948847) (lf 1107974029354909722) (lf 7583948847) (lf 7583948847))) (node (node (lf 9961593105864873598986) (lf 3342715) (lf 134155988795496) (lf 9961593105864873598986)) (node (lf 134153036562613) (lf 7379409283991684235292) (lf 134153036562613) (lf 134153036562613)) (node (lf 1761367) (lf 7896134307331279798330) (lf 1761367) (lf 1761367)) (node (lf 140204310192311) (lf 1157559258209747018) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 50029725442059) (lf 981871586225709086) (lf 50029725442059) (lf 50029725442059)) (node (lf 12685107373) (lf 8855247890182446678046) (lf 12685107373) (lf 12685107373)) (node (lf 138003676356811) (lf 9372026966613175435342) (lf 138003676356811) (lf 138003676356811)) (node (lf 1153061709118619870) (lf 6125012663782550487052) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 29140078370853) (lf 981897974504865859) (lf 29140078370853) (lf 29140078370853)) (node (lf 118210990497927) (lf 9371873823335123632168) (lf 118210990497927) (lf 118210990497927)) (node (lf 2105565) (lf 909815644810723340) (lf 2105565) (lf 2105565)) (node (lf 3244315) (lf 9003056021156922195982) (lf 3244315) (lf 3244315)))) (node (node (node (lf 7379454313395251101828) (lf 3514795) (lf 111061680865316) (lf 7379454313395251101828)) (node (lf 1433647) (lf 5829873772398985314328) (lf 1433647) (lf 1433647)) (node (lf 5436448785) (lf 9371900851529957670964) (lf 5436448785) (lf 5436448785)) (node (lf 16443662547) (lf 11141390374) (lf 16443662547) (lf 16443662547))) (node (node (lf 9346855575561) (lf 927820693310562320) (lf 9346855575561) (lf 9346855575561)) (node (lf 104465954168998) (lf 7822230220953321111580) (lf 104465954168998) (lf 104465954168998)) (node (lf 135804653068499) (lf 9372026955618059157562) (lf 135804653068499) (lf 135804653068499)) (node (lf 136905641238745) (lf 5239505895649074839560) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 120407194820755) (lf 927836086473351212) (lf 120407194820755) (lf 120407194820755)) (node (lf 4228243487) (lf 9298077834343338311710) (lf 4228243487) (lf 4228243487)) (node (lf 6241869853) (lf 9298276023513268551766) (lf 6241869853) (lf 6241869853)) (node (lf 3195139) (lf 135249326424076) (lf 3195139) (lf 3195139))) (node (node (lf 1026919682362613892) (lf 1080983764853276739) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 12101460473106039095304) (lf 7896134299634698403884) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16443580645) (lf 10805690382) (lf 16443580645) (lf 16443580645)) (node (lf 3211559) (lf 11140382740) (lf 3211559) (lf 3211559)))) (node (node (node (lf 42334217805837) (lf 3162479) (lf 9224317882944665042980) (lf 42334217805837)) (node (lf 7583703081) (lf 6641584554839210524696) (lf 7583703081) (lf 7583703081)) (node (lf 1522263958689046594) (lf 9150485880549023481910) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 139104933028021) (lf 1157562554328760358) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14094123155) (lf 963853888912908312) (lf 14094123155) (lf 14094123155)) (node (lf 12416639129) (lf 9297996768450533867548) (lf 12416639129) (lf 12416639129)) (node (lf 5973385241) (lf 9372062992111659581512) (lf 5973385241) (lf 5973385241)) (node (lf 140204713140411) (lf 90169080578056) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 85837127663781805736230924) (lf 1144013269854871604) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564861) (lf 9298275992726942973982) (lf 1564861) (lf 1564861)) (node (lf 16980353181) (lf 141304022384673) (lf 16980353181) (lf 16980353181)) (node (lf 3211529) (lf 84671925010446) (lf 3211529) (lf 3211529))) (node (node (lf 1035927981531660455) (lf 6198790635077291409424) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1663051) (lf 9371783754641110941742) (lf 1663051) (lf 1663051)) (node (lf 1621361844068098120) (lf 90170758299668) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3391803) (lf 945866977925742612) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 11208302727) (lf 3539273) (lf 9076545766473557393434) (lf 11208302727)) (node (lf 128104984289447) (lf 7895963147455695224848) (lf 128104984289447) (lf 128104984289447)) (node (lf 990906280989769868) (lf 9371927869829187059758) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 9150666052579047833768) (lf 10805788698) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 25839664226315) (lf 3408249) (lf 134153707094086) (lf 25839664226315)) (node (lf 7852204085) (lf 8855419023669752184856) (lf 7852204085) (lf 7852204085)) (node (lf 12544308438262711230546) (lf 9298239977124063477814) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1684415537855774774) (lf 1157536168196784198) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 5972893705) (lf 1144000075715338268) (lf 5972893705) (lf 5972893705)) (node (lf 1126004373065261210) (lf 8043537107742221467678) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 50033349713947) (lf 8855392031758801862734) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153060609606975708) (lf 7453124193896525578252) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 8191210140627843104910) (lf 981894683016511560) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1630403) (lf 7896107275837910876200) (lf 1630403) (lf 1630403)) (node (lf 778329) (lf 1157559253780561928) (lf 778329) (lf 778329)) (node (lf 3326229) (lf 115458251046926) (lf 3326229) (lf 3326229)))) (node (node (node (lf 110512261111943) (lf 3473749) (lf 9076897047244492931098) (lf 110512261111943)) (node (lf 1523884) (lf 7896134284241535614992) (lf 1523884) (lf 1523884)) (node (lf 122609439694991) (lf 9297996781644673400884) (lf 122609439694991) (lf 122609439694991)) (node (lf 201218144714798) (lf 747687708901818404) (lf 201218144714798) (lf 201218144714798))) (node (node (lf 96217938927759) (lf 3506557) (lf 137455329034356) (lf 96217938927759)) (node (lf 1499191) (lf 7895918118056491204636) (lf 1499191) (lf 1499191)) (node (lf 6376054867) (lf 9371873833230728282170) (lf 6376054867) (lf 6376054867)) (node (lf 9372063017957968232630) (lf 1157559258746617938) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 50031738740763) (lf 1134993975838007326) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685058205) (lf 9150404802561591132190) (lf 12685058205) (lf 12685058205)) (node (lf 138003407855771) (lf 9298122900026426048596) (lf 138003407855771) (lf 138003407855771)) (node (lf 1153061708849987774) (lf 90169349013516) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 160532187676709) (lf 1135020368882270286) (lf 160532187676709) (lf 160532187676709)) (node (lf 127008023044231) (lf 9371909852132142661672) (lf 127008023044231) (lf 127008023044231)) (node (lf 1777825) (lf 1157552656979132428) (lf 1777825) (lf 1777825)) (node (lf 3490077) (lf 9224480000436622770190) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1006739467) (lf 3228003) (lf 135250937036836) (lf 1006739467)) (node (lf 11879702671) (lf 8043483061248158040088) (lf 11879702671) (lf 11879702671)) (node (lf 101553901283135817486237712) (lf 9371927873127721943092) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1126035163149394130) (lf 1157533967026012198) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 82209907429036952849072136) (lf 1134986279256612880) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1107989974287311014) (lf 7527091322972686172188) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 999917878962176198) (lf 9371864833728054919240) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 9445854497302812229816) (lf 7453115184498247565320) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 981871590655615122) (lf 1144008871808360492) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819325103) (lf 9150512888952648220702) (lf 12819325103) (lf 12819325103)) (node (lf 8389369933) (lf 9298239996915272777818) (lf 8389369933) (lf 8389369933)) (node (lf 3260675) (lf 8560235083095773691916) (lf 3260675) (lf 3260675))) (node (node (lf 1324087980348211239) (lf 1144034160575987779) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 128107132035271) (lf 9298140892434703007788) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577798375) (lf 909815644944941070) (lf 16577798375) (lf 16577798375)) (node (lf 3326247) (lf 1044926379994693652) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9887797121271134789642) (lf 3285391) (lf 108862791794726) (lf 9887797121271134789642)) (node (lf 11879702673) (lf 7379481339386699038744) (lf 11879702673) (lf 11879702673)) (node (lf 118211795902611) (lf 9371864823832450269238) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104664461493) (lf 17248600134) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 46732801187861) (lf 1134990677303123992) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622837) (lf 8043699236229295472668) (lf 16711622837) (lf 16711622837)) (node (lf 14564384981) (lf 9150512914241415659596) (lf 14564384981) (lf 14564384981)) (node (lf 140204578660539) (lf 111059801817096) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 990879889489084556) (lf 954863182198366262) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 2105535) (lf 8855220874082240544808) (lf 2105535) (lf 2105535)) (node (lf 6376087583) (lf 1157503178686709768) (lf 6376087583) (lf 6376087583)) (node (lf 3178765) (lf 9076491716680959082510) (lf 3178765) (lf 3178765))) (node (node (lf 1384489) (lf 8855121781696298680336) (lf 1384489) (lf 1384489)) (node (lf 12175202411205714526218) (lf 8043699246124900122670) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 132506789404873) (lf 270356) (lf 132506789404873) (lf 132506789404873)) (node (lf 3408193) (lf 1126010965704917012) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 1204357) (lf 3547567) (lf 1126027458379579412) (lf 1204357)) (node (lf 57727649128485) (lf 8043483056850111528976) (lf 57727649128485) (lf 57727649128485)) (node (lf 113263389532354) (lf 7896134300734210031662) (lf 113263389532354) (lf 113263389532354)) (node (lf 136904835899593) (lf 111061479538708) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 95118293049477) (lf 3277173) (lf 135251071254566) (lf 95118293049477)) (node (lf 11879653521) (lf 9297969744653746339864) (lf 11879653521) (lf 11879653521)) (node (lf 133605092909203) (lf 9150512902146787754038) (lf 133605092909203) (lf 133605092909203)) (node (lf 9298276040563618382004) (lf 14093918290) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 3691241497) (lf 837755297094647836) (lf 3691241497) (lf 3691241497)) (node (lf 1531963) (lf 8855419025868775440412) (lf 1531963) (lf 1531963)) (node (lf 16711885013) (lf 9371900864724097204300) (lf 16711885013) (lf 16711885013)) (node (lf 1135045111048782010) (lf 137448081276936) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 2080595983) (lf 1144014369366499382) (lf 2080595983) (lf 2080595983)) (node (lf 1515697) (lf 7600878305864728363048) (lf 1515697) (lf 1515697)) (node (lf 8523603999) (lf 747686057956655112) (lf 8523603999) (lf 8523603999)) (node (lf 3244303) (lf 7748371179367729233934) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1122313) (lf 3359055) (lf 134150754304026) (lf 1122313)) (node (lf 101716168319113) (lf 7527091316375616405520) (lf 101716168319113) (lf 101716168319113)) (node (lf 1695823) (lf 9372062977818008420398) (lf 1695823) (lf 1695823)) (node (lf 8389238829) (lf 909815645750247450) (lf 8389238829) (lf 8389238829))) (node (node (lf 25840603750411) (lf 3539321) (lf 134153975529546) (lf 25840603750411)) (node (lf 7852171285) (lf 9372080980121890029592) (lf 7852171285) (lf 7852171285)) (node (lf 134705007206611) (lf 8043681238323460374586) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905775440087) (lf 1126008769299300422) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 972878685320454280) (lf 819741998096760862) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8389107771) (lf 8043564129339985739806) (lf 8389107771) (lf 8389107771)) (node (lf 138003542139091) (lf 9371909873022863589454) (lf 138003542139091) (lf 138003542139091)) (node (lf 2089087) (lf 747674506507747340) (lf 2089087) (lf 2089087))) (node (node (lf 270361) (lf 963882476215304259) (lf 270361) (lf 270361)) (node (lf 1468216364308684866) (lf 8855355982071061905448) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1827037) (lf 141296639574028) (lf 1827037) (lf 1827037)) (node (lf 3293463) (lf 7453376396575170412558) (lf 3293463) (lf 3293463)))) (node (node (node (lf 110512261111941) (lf 3440987) (lf 7453232293481722200100) (lf 110512261111941)) (node (lf 11068316686594672459788) (lf 8043735258429244735504) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 999913480378695822) (lf 8855355988668131672116) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 925745) (lf 1157536165915082788) (lf 925745) (lf 925745))) (node (node (lf 113811198828687) (lf 3539327) (lf 9076843030437243453514) (lf 113811198828687)) (node (lf 7986470967) (lf 9371657643955939688476) (lf 7986470967) (lf 7986470967)) (node (lf 7986733143) (lf 9371909862027747311674) (lf 7986733143) (lf 7986733143)) (node (lf 66528440393833) (lf 1157560359734657128) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10404369013426501148682) (lf 963862685005930536) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1564735) (lf 9371783745845017919518) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029609626) (lf 9372081013107238862932) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056881) (lf 9002758782482003574796) (lf 1056881) (lf 1056881))) (node (node (lf 125906229469349) (lf 1144030862041055299) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486466157489704943750) (lf 9372062974519473537064) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892581) (lf 88520215658510) (lf 1892581) (lf 1892581)) (node (lf 3178789) (lf 1107970178647539732) (lf 3178789) (lf 3178789)))) (node (node (node (lf 5033385995) (lf 3211625) (lf 8560199067492894195748) (lf 5033385995)) (node (lf 105015105872015) (lf 6862900447727854010392) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027432137) (lf 7896044233139708969014) (lf 14027432137) (lf 14027432137)) (node (lf 68727329169461) (lf 1044926383820439590) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 114908697043081) (lf 810731500307120152) (lf 114908697043081) (lf 114908697043081)) (node (lf 3825639449) (lf 7379535384781250838556) (lf 3825639449) (lf 3825639449)) (node (lf 1777753) (lf 8855401035659521736776) (lf 1777753) (lf 1777753)) (node (lf 69827377979451) (lf 9076437670186895654920) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 15944730714125) (lf 1080959575597277230) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325175) (lf 8855419026968287068190) (lf 17114325175) (lf 17114325175)) (node (lf 16980353243) (lf 9372081028500401651824) (lf 16980353243) (lf 16980353243)) (node (lf 3350935) (lf 909805195020632078) (lf 3350935) (lf 3350935))) (node (node (lf 96218610196615) (lf 1135039060579942512) (lf 96218610196615) (lf 96218610196615)) (node (lf 128107668906121) (lf 7600869301964008489006) (lf 128107668906121) (lf 128107668906121)) (node (lf 15503777959) (lf 1098966829294845966) (lf 15503777959) (lf 15503777959)) (node (lf 3195187) (lf 14093533204) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1597587) (lf 3293511) (lf 7453223280784909303834) (lf 1597587)) (node (lf 89464347826477860678582280) (lf 7600770206279531741200) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 5436448843) (lf 9298086850338686091310) (lf 5436448843) (lf 5436448843)) (node (lf 136905372803241) (lf 141303619682324) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 774704907479523460) (lf 3211639) (lf 9076707902657212792870) (lf 774704907479523460)) (node (lf 3959873589) (lf 9371765728147973521432) (lf 3959873589) (lf 3959873589)) (node (lf 8929188018558074372242) (lf 8855401025763917086774) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023543) (lf 16375881844) (lf 2023543) (lf 2023543))) (node (node (lf 152835740385304) (lf 954848888547205148) (lf 152835740385304) (lf 152835740385304)) (node (lf 8254873627) (lf 9298239962830412316700) (lf 8254873627) (lf 8254873627)) (node (lf 16711884953) (lf 9298140910026889052236) (lf 16711884953) (lf 16711884953)) (node (lf 8389615709) (lf 9224416946743304585224) (lf 8389615709) (lf 8389615709))) (node (node (lf 4228112399) (lf 981886979388497978) (lf 4228112399) (lf 4228112399)) (node (lf 2105521) (lf 9371765736944066543656) (lf 2105521) (lf 2105521)) (node (lf 14967070879) (lf 17248092168) (lf 14967070879) (lf 14967070879)) (node (lf 3457297) (lf 7453232281387094294542) (lf 3457297) (lf 3457297)))) (node (node (node (lf 40134926082057) (lf 3195219) (lf 9002902905366661087258) (lf 40134926082057)) (node (lf 8560081976655523119240) (lf 9371765723749927010320) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 5302181903) (lf 7822239241346715402292) (lf 5302181903) (lf 5302181903)) (node (lf 200119438377004) (lf 1044923634571608090) (lf 200119438377004) (lf 200119438377004))) (node (node (lf 9961448981879765196810) (lf 3244411) (lf 134154512400466) (lf 9961448981879765196810)) (node (lf 134702859460773) (lf 6641539521041959993372) (lf 134702859460773) (lf 134702859460773)) (node (lf 134154915848402) (lf 8855355991966666555450) (lf 134154915848402) (lf 134154915848402)) (node (lf 135805995245751) (lf 1044946175029739594) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 32437673631771) (lf 927828389891956766) (lf 32437673631771) (lf 32437673631771)) (node (lf 8389107757) (lf 7822230222052832739358) (lf 8389107757) (lf 8389107757)) (node (lf 122610245066955) (lf 9371927887421373104206) (lf 122610245066955) (lf 122610245066955)) (node (lf 8523800671) (lf 1098955282677137420) (lf 8523800671) (lf 8523800671))) (node (node (lf 1319065) (lf 1144026468625399884) (lf 1319065) (lf 1319065)) (node (lf 127007486189767) (lf 8855364989270316662824) (lf 127007486189767) (lf 127007486189767)) (node (lf 1826977) (lf 10805673996) (lf 1826977) (lf 1826977)) (node (lf 3473689) (lf 9076707889463073259534) (lf 3473689) (lf 3473689)))) (node (node (node (lf 110512261243017) (lf 3440993) (lf 9076545771971115532324) (lf 110512261243017)) (node (lf 11611185293) (lf 9372026932528314974224) (lf 11611185293) (lf 11611185293)) (node (lf 5436465169) (lf 8855392017465150701620) (lf 5436465169) (lf 5436465169)) (node (lf 1153054011328954544) (lf 1157559255659610148) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 927837191354318991) (lf 819734301515366416) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 7986405415) (lf 6862963500321660567580) (lf 7986405415) (lf 7986405415)) (node (lf 135804250415315) (lf 9371927876426256826426) (lf 135804250415315) (lf 135804250415315)) (node (lf 113643749955257345633878072) (lf 1157562559563251828) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 120407060603027) (lf 783720897659125804) (lf 120407060603027) (lf 120407060603027)) (node (lf 8523341883) (lf 9150485867354883948574) (lf 8523341883) (lf 8523341883)) (node (lf 6241869909) (lf 9150666042126304673878) (lf 6241869909) (lf 6241869909)) (node (lf 2105585) (lf 115458116829196) (lf 2105585) (lf 2105585))) (node (node (lf 810742502202318980) (lf 1117010363385823299) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 48933166964745) (lf 7600977387255553949740) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892547) (lf 738678859104550926) (lf 1892547) (lf 1892547)) (node (lf 3309861) (lf 909817289648668692) (lf 3309861) (lf 3309861)))) (node (node (node (lf 24740957921293) (lf 3195245) (lf 8560235096289913225252) (lf 24740957921293)) (node (lf 3288703017) (lf 8043492068447412797464) (lf 3288703017) (lf 3288703017)) (node (lf 14027399313) (lf 9371783759039157452854) (lf 14027399313) (lf 14027399313)) (node (lf 139104664576213) (lf 1107976778603741222) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7674638256168252850312) (lf 918817891968114712) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8120639513) (lf 8043618171436002656284) (lf 8120639513) (lf 8120639513)) (node (lf 5973401625) (lf 9150666034429723279432) (lf 5973401625) (lf 5973401625)) (node (lf 1702428837122097210) (lf 1107960283042840584) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 51129237020685) (lf 819754092724666420) (lf 51129237020685) (lf 51129237020685)) (node (lf 516153) (lf 9150666011339979096094) (lf 516153) (lf 516153)) (node (lf 14832803997) (lf 141300532297761) (lf 14832803997) (lf 14832803997)) (node (lf 3514795) (lf 1125977980355641358) (lf 3514795) (lf 3514795))) (node (node (lf 100617059360903) (lf 1144050653250650179) (lf 100617059360903) (lf 100617059360903)) (node (lf 1044953874296258696) (lf 9150404811357684154414) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 66528037642281) (lf 1157562552718147598) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326259) (lf 16778215444) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 11074117765) (lf 3424585) (lf 9224110711864247484442) (lf 11074117765)) (node (lf 92919941079177) (lf 9371657637358869921808) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912724082829) (lf 8855401021365870575662) (lf 114912724082829) (lf 114912724082829)) (node (lf 9150666052579048063144) (lf 747686059164614682) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 918828892453707908) (lf 3309943) (lf 111063962566726) (lf 918828892453707908)) (node (lf 20535787574) (lf 7896134288639582126104) (lf 20535787574) (lf 20535787574)) (node (lf 64327403610195) (lf 9298140897932261146678) (lf 64327403610195) (lf 64327403610195)) (node (lf 69826975031351) (lf 16778535034) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1253401) (lf 1080949679992627228) (lf 1253401) (lf 1253401)) (node (lf 12819325083) (lf 6715371534432717832222) (lf 12819325083) (lf 12819325083)) (node (lf 51133398212635) (lf 9298276018015710412876) (lf 51133398212635) (lf 51133398212635)) (node (lf 114852675792889672658288700) (lf 6124958620587021942796) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 855771900802187406) (lf 1144016568389754938) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 581699) (lf 8855274917277769089064) (lf 581699) (lf 581699)) (node (lf 17114587343) (lf 945844441561317384) (lf 17114587343) (lf 17114587343)) (node (lf 3195157) (lf 9224119712466432475150) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1188989886728962057) (lf 3342675) (lf 9076743924857162055706) (lf 1188989886728962057)) (node (lf 12550791341) (lf 9150485859658302554128) (lf 12550791341) (lf 12550791341)) (node (lf 114912858267791) (lf 9297978767246163886132) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523472943) (lf 1107970179386490906) (lf 8523472943) (lf 8523472943))) (node (node (lf 87420906365063) (lf 3391869) (lf 135255500439656) (lf 87420906365063)) (node (lf 134152768102564) (lf 7526983236581629083676) (lf 134152768102564) (lf 134152768102564)) (node (lf 5973401683) (lf 8043708259921224646714) (lf 5973401683) (lf 5973401683)) (node (lf 135805189939383) (lf 1157560357721391178) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 50031738724379) (lf 981891931754414110) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107357) (lf 7379517371482252951582) (lf 12685107357) (lf 12685107357)) (node (lf 122610245001371) (lf 9298276019115222040654) (lf 122610245001371) (lf 122610245001371)) (node (lf 1153061709118619838) (lf 84671790792716) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1315079681447624741) (lf 981897981551394894) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 127008023109831) (lf 8855392010868080934952) (lf 127008023109831) (lf 127008023109831)) (node (lf 1810593) (lf 945844441829752844) (lf 1810593) (lf 1810593)) (node (lf 3277083) (lf 9076842997451894620174) (lf 3277083) (lf 3277083)))) (node (node (node (lf 7379454317793297612932) (lf 3539297) (lf 115459727441956) (lf 7379454317793297612932)) (node (lf 3154436111) (lf 6715317487938654404632) (lf 3154436111) (lf 3154436111)) (node (lf 7583965257) (lf 8855419039062914973748) (lf 7583965257) (lf 7583965257)) (node (lf 16846348531) (lf 11141128230) (lf 16846348531) (lf 16846348531))) (node (node (lf 26939175837705) (lf 963849490866397200) (lf 26939175837705) (lf 26939175837705)) (node (lf 1107989974287311014) (lf 8043591149838238384156) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 135804116164807) (lf 9372080998813587701818) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641238713) (lf 630578715964833800) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 120409073901723) (lf 981879282807103532) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341871) (lf 7896134291938117009438) (lf 8523341871) (lf 8523341871)) (node (lf 6241820749) (lf 9372062999808240975958) (lf 6241820749) (lf 6241820749)) (node (lf 3219847) (lf 137448349712396) (lf 3219847) (lf 3219847))) (node (node (lf 1026919682631049348) (lf 1080983770423492698) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12101532530700077023240) (lf 9298113870836938735660) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 15638241445) (lf 17248141326) (lf 15638241445) (lf 15638241445)) (node (lf 3227943) (lf 891803990382395412) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9887652997286160605194) (lf 3211631) (lf 9076843009546522525732) (lf 9887652997286160605194)) (node (lf 7583703057) (lf 6715371531134182948888) (lf 7583703057) (lf 7583703057)) (node (lf 1522266157712302146) (lf 9371846809433940754486) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 136905641205973) (lf 13288128545) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 29139004497941) (lf 981868287690825752) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622839) (lf 9371783744745506291740) (lf 16711622839) (lf 16711622839)) (node (lf 8120901705) (lf 9372081006510169096264) (lf 8120901705) (lf 8120901705)) (node (lf 139105067229371) (lf 7748371176069194350600) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 103914386186381) (lf 900819985864613942) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564857) (lf 9372080983420424912926) (lf 1564857) (lf 1564857)) (node (lf 6376087639) (lf 725156514947497992) (lf 6376087639) (lf 6376087639)) (node (lf 3260681) (lf 7305604285601620901902) (lf 3260681) (lf 3260681))) (node (node (lf 1035923583082487942) (lf 6420151563962208682000) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 50033081294923) (lf 7600959373956556062766) (lf 50033081294923) (lf 50033081294923)) (node (lf 1621361844068098088) (lf 141298250317844) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3506491) (lf 1044946171204288532) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 13355786375) (lf 3195211) (lf 108861986488346) (lf 13355786375)) (node (lf 101716168335497) (lf 7379481334988652527632) (lf 101716168335497) (lf 101716168335497)) (node (lf 114362968260748) (lf 9150666020136072118318) (lf 114362968260748) (lf 114362968260748)) (node (lf 9150666052578913616040) (lf 10335821850) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 43431850270731) (lf 3424633) (lf 135253218738246) (lf 43431850270731)) (node (lf 4094074901) (lf 9298140881439586730008) (lf 4094074901) (lf 4094074901)) (node (lf 12544200349672429731860) (lf 9372026953419035902006) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 136905775538391) (lf 1157540566243360838) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 84628054252200188107194376) (lf 756691603313459230) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1548349) (lf 6862963501421172195358) (lf 1548349) (lf 1548349)) (node (lf 67626072694811) (lf 8043744299713359953998) (lf 67626072694811) (lf 67626072694811)) (node (lf 1153060609606975676) (lf 7748272099076415275020) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 999903581619609742) (lf 1080973869248479299) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1663171) (lf 8043681228427855724584) (lf 1663171) (lf 1663171)) (node (lf 761945) (lf 1157560353292206088) (lf 761945) (lf 761945)) (node (lf 3162391) (lf 127552879132686) (lf 3162391) (lf 3162391)))) (node (node (node (lf 92918464454789) (lf 3539285) (lf 9224470999834437779482) (lf 92918464454789)) (node (lf 1523886) (lf 8043708236831480463376) (lf 1523886) (lf 1523886)) (node (lf 122609439662223) (lf 7822320306140008218676) (lf 122609439662223) (lf 122609439662223)) (node (lf 201219084238894) (lf 11007172644) (lf 201219084238894) (lf 201219084238894))) (node (node (lf 113810124972175) (lf 3539325) (lf 137455463252086) (lf 113810124972175)) (node (lf 3825655847) (lf 8043492070646436053020) (lf 3825655847) (lf 3825655847)) (node (lf 65426781003847) (lf 8043735281518988918842) (lf 65426781003847) (lf 65426781003847)) (node (lf 9150697582724241866934) (lf 1108000967859552338) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 50031738707979) (lf 1144001175226966046) (lf 50031738707979) (lf 50031738707979)) (node (lf 16980091061) (lf 9371765731446508404766) (lf 16980091061) (lf 16980091061)) (node (lf 138003407790235) (lf 9298140914424935563348) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105473) (lf 7453223273088327909388) (lf 2105473) (lf 2105473))) (node (node (lf 99517413531813) (lf 1144027563506122819) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486466157489772093634) (lf 8855419032465845207080) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 2105553) (lf 1098966829160628236) (lf 2105553) (lf 2105553)) (node (lf 3359007) (lf 747682203089190932) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1812045835) (lf 3260771) (lf 137449960325156) (lf 1812045835)) (node (lf 97318524477583) (lf 8855139800492854706200) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027448525) (lf 9298239976024551850036) (lf 14027448525) (lf 14027448525)) (node (lf 2007157) (lf 909818394999078950) (lf 2007157) (lf 2007157))) (node (node (lf 82209907429036952849055752) (lf 1143993478645571600) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 135252682399910) (lf 7896026204447548293148) (lf 135252682399910) (lf 135252682399910)) (node (lf 1108007568621101266) (lf 8855365006862502707272) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 9445854497302006923448) (lf 8559919828922833928200) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 981886983952629915) (lf 819750794189783086) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819325087) (lf 9371873817837565493278) (lf 12819325087) (lf 12819325087)) (node (lf 6241755165) (lf 9372026973210245202010) (lf 6241755165) (lf 6241755165)) (node (lf 3285391) (lf 9224479999337111142412) (lf 3285391) (lf 3285391))) (node (node (lf 161631296618535) (lf 1144034165206794330) (lf 161631296618535) (lf 161631296618535)) (node (lf 114912455614601) (lf 9150666019036560490540) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257863) (lf 1157536164438687758) (lf 15638257863) (lf 15638257863)) (node (lf 3424553) (lf 1098969576328445972) (lf 3424553) (lf 3424553)))) (node (node (node (lf 95117487743109) (lf 3309935) (lf 111061815083046) (lf 95117487743109)) (node (lf 16174686383) (lf 6715425574329711493144) (lf 16174686383) (lf 16174686383)) (node (lf 133605361361107) (lf 7822347328837284118582) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104664330421) (lf 13557309514) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1243022086335823893) (lf 1143997876692082712) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 12416524441) (lf 8855355975473992138780) (lf 12416524441) (lf 12416524441)) (node (lf 14564384969) (lf 9298086866831360507980) (lf 14564384969) (lf 14564384969)) (node (lf 138005018534075) (lf 115457848393736) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 990895282853224602) (lf 963870381587324982) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1548473) (lf 9371729708147047514152) (lf 1548473) (lf 1548473)) (node (lf 6376054863) (lf 88519813005320) (lf 6376054863) (lf 6376054863)) (node (lf 3244301) (lf 9224065669270903930894) (lf 3244301) (lf 3244301))) (node (node (lf 26940786663461) (lf 9297843639466133225488) (lf 26940786663461) (lf 26940786663461)) (node (lf 12175256454401242972170) (lf 8855355985369596788782) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 128108608430249) (lf 1318932) (lf 128108608430249) (lf 128108608430249)) (node (lf 3440961) (lf 1044950569250865172) (lf 3440961) (lf 3440961)))))))
set_option maxRecDepth 524288 in
private def p41674 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46b686b881ea35702d48d4c7d7234f224c3c351a5873e102a3f9c8c30fe50efe1ce83bea34722e43dd51a19062467e44988aea33b093c047519b8bb2174a8ccc5a50996212c420c8c31081209e461882690db22a443647538ea621b43145197a282077a8cac4d70d7d464e3ec87a590fa1e928c8c74f0e961d2469d86331a65463e2d6839106fa05540cd4c038e9e1d2c3a48c29184618846014b99802610925cbc5bf07220e3c04280ec97231d3c3a68b99172217b45cb518d8cb225ca8c5c849101d1d9e3ee84790ece20da8c4c01b0195461e89887d2a30b1d643da51698e9e1d348b45183880244041d351818ece1f728bfc7dd22fb0eac8bdc76710211d5e3ab839710160eaa8bcc39b194145de0c38147016a1ecc3c2c8ad0f0945d600a81d2a2e70e5c215911098ff31fc0f1513f859644fc89c5171901e21243ed516f8fd61d7c8b6c75d000545ae3a7874d0be217cc64d5161873645828b4c5f10be6353a8b0c4bf19430eac23c880b115a20ba410c89310411d6e3a587490eb61c1438086530cae196c65047518ea2000a650c30706fa07641c582d70e9e1d248b08ec1059632828b0c30722c245a41658ecca2d30e6c16591231c2145861839160a2cf188c5e547d18ece1f428b2c39b08ed43c602f90ee9c130e2c1c282b497c7000c87881bc8f2b22a43ca475b8eb6144c3a587491c121734381830717c61d8c744516380be059c0a2515b8c6e18cc64247638b9a171c3a6874b07361d8c23c8477096a1254341915b22c30a5c8afc7eb0ebe457642f839b0b89456e3a68749057a0b2c35e8ecc8ec717342e3874d0e9620d43b187ed052a0a643428e90a2b30e6c3318661052a446423b5157909220d25f1ce89073644b45f14d37856a31925f1c3070b6a16b42a185130e9e1d343a58749052a45548ab8d631ad218cc3188c251a6e08dc2018be30c4a345a8abc39b0cca454a8a8d1510b8945561cd866722a7171423b915190be453e43e8832a29b202c3ab914590b61712704c75b1c121bfc8a28e88a29709a411f51498e9e1d343a48ca3193618c46435145859245128a3c631190145161cd85c510b61d5c11f87d5228709540f151418b8a1f54456885a9c131d6c3a587490e060c1c7045135872e2b7288fc39b08f20a5c88cc83510921fb286ec25703c538260ec874d0e9216ec2d6838b06fa0b5435d82c909be2b746e0c74d0e920e6c4c1898712fe1a44760475b83b21d2c3a4838b06fa196c29c8703060e1d6c4b982d70592370475b839915b937063a7874919432e1414b8981130e1f9c31990dc991722b43f34c2d840607825f5c4291d492e161658add8b8a447c14b49738e9a1d241c5837d05aa1aea3adc2c9185a196c29c874b0e921c0c88c81d90a260c1c3ad897307160df45c282d70b6a16fc2108385072206045f58e331d6a3704707841302ce2b725f5c2a71c1237cc89a806722492e16616865b0a721d2c3a48703223216fc0ec83070eb625cc1c885c70e9e1d342d6838f06fa178c2ee8441186a1af423d819b1916001400a80f1019609a45f58b850cca199c6504b8583b20e2c1c782330b6a16fc2108eb51b8236747628413040a2e12645c299060e07540fe81e118ff1f543ab87e7052d30de07d8e0e986b0e2c1be82d4985b196c29c874b0e921c0c88c85b50b7e0764183875b12e610841c2838b06fa0ad416482d50e9e1d2c6168c350c4230da5f5cc7f17d618d464551378b7616d42595119860e1d6c4b985c707421d343a586830d0a11ec2408299223244dc0e5823b04aa0b24148913f83c644f686b87e6a26f171c18385bf0b5a0e441c7837d03a608dc00891370046006c0cd844101e2033a89bc5bf0b5a111489f9137059644f289fc74d0e921af415e913d85221f9c3ab87d503c6095c6eb5119853207f40df9119047544ee3ab87d503c144de2da85bf08423adc6f58dc3085a095c2098bfaa2330c1c12a81df0faa1d5c3f3829492e716fc2da841b22311d6e2e3838b070a44ac15989731d6a44dc3ad8ecd22730b2c14b475b9d6a07643a785bf0b5a0e3c1c585e30bba1104751822d0eb63b142148643175d44de1cc912c9c8f217c2e249738e9e1d2c89b8e47054a449c3f287eb0ea61d7c3e3885f0b8a25c44b98623037944de1cc85c510be1d7c3f59123224e37da89ac4131b4d44ce3f2913191521f1a88cc5b507220e1400b824f223144be893912da23e1712895c74d0e960e2c1c2912985621a12893c2a505291df6454877ca24b0e641ff5123854e44862e28295223f217c88ec87d0fd51d664498758a237038400d80cca23305fc04b51178d2e309a88ac69722271a5469c510f80ce443a888d1050801443e2e2842910c24436200910b9092208a884c02300211d6e72782031d890ffe1ff88210eb6441e3ac8002a20b4384410510387564406871881ea1ff1d343a484d70d7143f61cc85c4a1f71d3c3a586250c4e308287cc1e321d343a43ea50f78b8a218487ac7630ec2000a879c00321e31f1c4548750a1df059c03e50ed80360042875c3ab101643a63ab87558eaa000a873c5c50756439642d90e3915a202a870c75b21bf21742e24be78e9a1d2c5f38c0d0cc6303a86ec7570faa078a86dc6250c4e357286cc89310b9435e45687d4a1ab0e5c1cc8e9ca1a7079411650d18b7e16ec867c3ad07d1) (ReplayFast.packedGroup 6 0x64a025c7490e96346c3a78d150ebe093c0254d078e9a1d2c2dd85b50d0a1a1c32a84aa80971d243a78d150c86012a63bc5bf0b760e3c1c5803d238d300e012823285c71d243a78d150e961d7c68d42758b7e0e441c7804d01e1012e17182750e921d3468c874b1a3616ec2da804b0cc212cc6834bd38e961d241658ed316031c0c419c31b0eb5012e746874f0e9a1d2468c8bab05da187c19581b3009509d6746832b0e9206cc3a68d190e9e197c1718bab0c3e0bb4025c7490e96346c1c285b50722060c5808331034a16ec1c5804b147609d40138c7684eb1d3c3a48d1508b609d439f838f06fa08443ef876b0f1a1ffc06e8373013209641348c0280971d3c3a48d1504ea1d3468c873f0b7e0e441c780f1004e012c1088a950fc213ec3b688a30d9d0b8e3a482e318921d2c68d874f1a2a06fc3afc62317a50cae2eb874f0e9a178410c861685c71d343a4874b05323a342eb89ad0e9e34542df8391071e0e2c1be92230d0a173432886550c2e08a410c80f105ae28ec0c981a904ee171414c874b0e9a1a1c24a87490e9e345468d862317a60cac4d68d1910be1d7c419828f196608dc60182e308ea3a22913c2cb0325488e3a687491a321d2c68d86631d2148763f58294a2cf21642e24ca38b7616d42554c77805231da64fc74d0e9234643a58d1b07160e1432f86630576312263ec7bb11721eaa63bc12915292e3e1c783850022072c40cc01304a5187e30f85c70c391a3644188188d0f1a342e4868695cb005c0084a8f871e0e2c1168233145f005487641938e9e1d2c3a48ca5193e064c8b3480183660aea0c9c7490e9e327c3a58ca524521d243a68ca3241a2a3c17781a7171e31dc27b874f193e115c63e8c8d00d202340428ae5145e09dc911878b0f1e1da43b687bb100221440c94c8d8b7e16d42124c7d8e9248345478b8f18ee009c015921b145d2e3e3a4874f193e1d2c6528b8f24512f2e32a85d2971f2e3c01387490e9e327c3a58ca50b7e16ec2da862324662f2c90d8a2f084a0fcc034808d0bd62b949138c8d243a48b463e521d971e009c3a4874d194616ec1c8838b09f6487263ec74b0e92329419885610e9e327c22d827703521d34651873f072231f2913c74b0e92329419885610e9e327c22d827703521d34651873f072219842798c7d8d9e227444f87690ed61eec3c6884f02e6036c2d2812b031a02648f98b3e971f16fc2dd8c7d0bd60fcc3a4874f193e1d2c65292290e921d3c64f874d194631f42f78b8f009a28bc0278a8f245e48ac2df85b5084a1d243a78c9f08b61d3465184fb034e1d2c652806901be1e2c3c787690eda1eec400885103262b94046916683271d2c3a48ca50e7e16b41c8837d0ac20cc42d2817306e6064c095819b167d31f63a4874d19461d3c64f874b194a16fc2dd85b507220e2c3118621179631f49199231084a01a4042808d145e2b940d482770ac20cc4911878b0ed21eec0b98175244e13ec0928a8ea4671d243a68ca30b760e441c582ef245e4872918c7490e9a328c64684f30e963294330874f193e188463e862317961cfc1c783850d9e227c3b5878d2462366c90d8d9d145e175413b868d0d06488c2e68253037e185a918c7490e9a328c64684f30e963294330873f0d9e227c3b5878d0e9e327c3108c7d0c462f2c2df85b524561094911c069010a28bc0d49222a45f0bb41778b8f009e2a3a916c65f096548ae13a8277171e013451752298c4231f2913c12b0e921d34651874f193e1d2c652873f0b7e16ec2da8391070a12cc0bf865f15ca1b3c0b3889f0c4618843b58bcb18fa1e342128085145e489613b922388b6037a910c5211d59487e44e88b7917222da90ec129151d486e2df8391071e021407852198cc6481e9038e4ea417023490552178e9a1d2c1c7838b0ba61a142f381bf045948560df82b0a427011c0085211a3462272907c8a910b148362dd839107160492905c5b507220e140c15209870a0df43ad831ca40f0a8c70751fd8cb647f2902c39900ca0ff2901c4291d511d7623c8003106621f43ae52018b7e16ec00983f28ee722a43b951ffa282078a8fec74b0e921c0429e875aa2f71f748bd83a8a3f70b2463f51f981e600428fbc2a903790d4614081bf04550b8e276874505c60d4434a83730d9a47443ff51f5873a0f1a64cc46707d531be34a869115ca31bc09b8c98a3e70df42d6819ca3e3053400851ef835a05fa429c5a510a6128a8f6c5a50e62230442551eb835a0cdc1ad8392a3d3194c2e9464f8e9e11b43274db19b5e36c41c951e78b5a16bc1c951e58cae0b628f1c74f0c9d37de6fb8df5072547863fe8372a3bf190c31e51dd891a123c32d8546a3b717840fd51d98ca21aea8ebc39d0762004235ec6bd0b9a1b028eac6570d71474e3b888569917079416a47a199161e828e8c76b113d473e2d287bb117221328e6c1ad0ae602340c051cb8b4a127c429c84d107322e441c476f8ede214c2d248c1918623023d9c7b3239322b43d05075a0ea147483651c7846600941f847b591261ed28e2ce411c7e0e4a8e1c47301e9470630986e0a37f06bc8d985bb07251fc645087f0a37b195c2e951bb837e0cec15951b98bc2174a090c1af0241065e0d58196a36f141423383f29bf337e46fd8392a36b15c439251b3835e049a8d8c1ab06be065a8d7c8211061)) (q (ReplayFast.packedGroup 6 0x4400b80130562318433182470cb243fc1f58cf3238e2e8c5d58bc58baa3a42123c74d0e9616ec2da824709561a1a3f1c7490e9e0df42d68391033604ac347874d1aca483455182ef09f6069c034874b1ace1cfc4d780f31622091c2b083310cbe05cc90886ca8f1703643a4874f241a2a8c3a6878b0bca1aec3288659048f1d2c3a4874f1ace1d346b285bb0b6a0e2c1c282b5095a091a3c5c19301b202dc3a4874d0e9e35949068aa30e96359c4f5838b070a1f8c008801700261e2c158869518c2354c3318bc498df1ffc1b94c379a2a012a5e2c5bb0b5a0e441c7838b06fa067c27185e703f207ec11a80c70786182c6838d9d0232383a3f1c7490e9e483455185bb0b5a2a5407984df0fc52a562d6839106fa066a4d7c5b507220e140a4817e8f171d3c3a4838b070a005c1588e511c220a8c63042bb863a335206cc2bb016e1d243a7920d154627ac1c58385002203643c582b512e71d3c3a6874b0e9216ec2d6838b06fa176461b82d50d06064c0858d5308fa137491c84de8f171d3c3a6874b0e9231843c585d9186e1a123c5c74b0e921d3c6b3874d1aca198c4d740d98e921d3c3a58d670e9a359454a8c610cc626bc90687490e9e2a8c06c80b713d60aec0088a950f161d346b2874b0b7616d41c8838f07160e141be8687186e1a142e385d5045a12ac028848101e611f44b980e10e0205fc18e8d5305aa37346378dea8f171d2c3a4874f1ace1d346b28c610cc62a8c2df85bb071e0e2c1158bc5238e1e2c61b86850baa0fca61bc74f0e9216ec2d6838b06fa194432a82dd09be49523f1c10b1aa51e2e7368e4f0402367215dc7490e9e4834551874b1ace1d346b285bf0b7616d41c7838b070a005c009822b238e48041f585df0c2e1754136c4b30576091e6a18c3718c103663a4874f241a2a8c2d6839107160df404c925c816f1d243a780d9241a2a8c12380b716e600841c5837d24b5091e3a4874f0b7e16b41c8838f07160df492f80ee81b31d243a7838f06fa293c06c8d35004e006c00f801d007a33cc22c82470bd609b41348c2284db1d243a7874d1aca483455182ef09f6069c034873f04da037c3c692570ed61a3c44f86cc848f1d243a78a4f01b234d401e8cf308b20074013838f071608b40d987490e9e483455181a700d21d2c6b3824f17c20cbc138824701be1f8c45c878a9a6b03643a4874f149e4834551925124c633cc01592651afa364c3a787490b7e16b4223842f1a694996005874f0e9227ac3a6838f07160084547822b24ae175c2ee8614a4c71d243a7920d15464944930c5bb0b7e0faa929c38f06fa079c13452518e9e1d242d6839106fa008c0cf8b7324a604246a940d98e921d3c527800b000a483455181a700d22f14014827324c2471c931876b0f1a037c06c844f013234d48eb9250a4c709cc01487490e9a1d3c6b282ef09f61cfc2df85bb0fbe227c93183f10bd6083c36681d90d1e495a931c00b000a1d3c3a485ad07220df48eb80231a6a35f40cf80a316e549863a4874f241a2a8c2d6839107160df400d925f803a49760cf8b7324b7041c16a8192a4b3069c08f80df0f5a22843c652578e9e1d242dd85ad07160df427182dd24ab354c0858192a4a71d3c3a485bf07220e3c1dc801f076a34d40778cf3149e00ac0518d7ca4a31d243a785bf071e0e440778a4f0b7611641f58cf2a49f16ec1c8838b002604a28e7d1cf02e549360348424a4970bbc365811f114a1ec642a87b0a45b17c491652499d4210a4758524780420042919c33102e92e8e6c78e7d07a23a324d7ce6d07160df416a89ae8f1f1d3c3a4878f0bda48ca3c7c74f0e922e8c67942e38bde0b8a3b6c76d0f1d1efe46187bea48b1a74921c7e7111f22b44475241861e2b7291fc74d0e961d2432886b90d761a1425a82bd053211d491ed119052548ee1668192a44716ec2d684df2446346291cc74d0e92178c35d52378bb21a1291ac38f070a024412952238e9e1d343a49222a4331d3c3a5874919ee18846794d158e9e1d2c3a48d152432359a919c5f3178948c62ec81d4a45f16fc2dd83f30e9a1d2c3a491c70c4235a467b8aa722532f242f69128974717bc5d1522d805a366a915c74b0e921d346b4874f1ace16fc2dd83f319ee17b40158d9aa453137435c5223a44618846b286951aa5488e3a6874b0e9235a434a8d58a43318945f240bb817202ec61486351a7534563a787491a29471e3a7874d0c3e1d246b28aa3178a33cc2f99129805e366a68cc2c91ce13456310862717c12eae3a7874d0b7e16ec1c7838b04560fac2f08614809f1734894404b809e2eac2ea804b19bb0e141c58cb38562341a64fc38b06fa0b62624c31d047d30de3318c3697571d243a58d1b00961d3468c838b070a0acc90c8c48952b0e2c1c282b094771d3c3a685e10446185a4d7c2c903251e4e3b887928ebf0e3c02587490e96346c3a78d15070a094c3af42e38052366a027c74d0e9234643a78d15009e2eac2f7804b1c9a0e2c4d7404f80961d343a48d190e9e3454171838f071608d4116801d009e33742f68e4d135f0e1470682b105463122027c385071e012c12980130e9226bc0348027193e1d3468c874f1a2a1cfc2da839107160df4026804f1476024454a81a904ee116c06f84fb05de1e343b5889f0d961a3c0bf91f105620b646598c49051e) (q (ReplayFast.packedGroup 6 0x27ae3a587490b7616b41c5837d09be0b646ac810d032525ce158868681b3036444ecc8d186d1ff63a58749021635623dec8550f791dae88f8ec0878f0e742df85bb078e0f0420ac5df07e5091e3a7874d12e503663f0876b073a16fc2da82470ffa30d40c984150396004444e80d892e7177c30b41cb8396341a44ec0f324451ff63b582470fc20e742f3832b191a012c44e801101e61ff445dc6510ba522762dd8391071600540e08129245d1ff605b874b0e9216ec2d6839107160df426f812505b218840c98d5902162a9a3b5c38506fa1dac18e8c8d0ca61d6c1ce80b7186e1dc42f385df0c8639a23b8c7e10ba51dae2da8385072206043a587490f761dc454a84a11c761dac5898b0d0dd22bda250c4a1161a2bdc09e8ac68ed70e743dd87710ed608fc11e80b70e9216fc2da8391071e0e141be842104a61d7c8f9826906561f8c250c4a1168e04c466747e38c8638c23b5c5b5070a0e440c080b70e961d2402584090c421dac5898d61026e335a3f0c38f070a1f162ec82528f771d2c3a486530e051dc62da85ad0a8e151432a823d047e1dc42df84248f1736f471881671c191dc61ce838f06fa091c20385d90876174c3b4c5e704d11d7e1ce843b0815131e3b887c4894304dc0978b6c882b194491c4247871e0e1412941719cd20b2c76340b78e9e1d242da8391070a02dc0b88183162105c605b87490e9e16fc1c8838f07160e141be817101e246fc5278aa3048e012c0388d7904db04646d342478b7e02dc12385b5084105c612380b70b7e16d43af84c7034a1d2c3a4874f1ace1584198802704da350c250841502e64834551874d1aca13ec177817101ee318405b89eb0b7e0e441c7838500e201d45278be101da006c1298015037e00444b9826303ee0aec0f944c78e961d243a78d670ac20cc4013826d1a8612849068aa30e9a359427d82ef098e05c23afc4210ebd10563a587490e9e359c2b08331004e09b46a184a1241a2a8c3a68d6509f60bbc0b884150cbe131e07b8e0918c110563dd8769113a21343a4874f004e09b46a1920d15461d2c6b38561066212843a68d6509f60bbc0b880f718c2091c05b873f0b7e16d41c7838b070a0df436786cb0842012c68a8253037e1e3c6d880b7048e1d3c3a4802704da350c25085b50b7e1084025876b070a0e3c68a8253002a1a3c3a68d65241a2a8c27d874b1ace15840d2873f0b7616b420a878b0b4a03cc26384df1aa51dae71484131b5505c60d2817089431d3c3a485bb0b5a0e441c5837d0256066c5b981311846357a136c2470e961d243a78d67066215843a68d650e7e16ec2da85ad07220e2c1be866109e609b4095819b16e604c46af85470a861b8c239871711761dac41d87e3094109b63a4874d0e9e35943a58d67066215842dd839107161f82123c74b0e921d3c6b383310ac21d346b285bb07220e2c136812b048e009c3fe8d430fc31f8427981a505de03e40b8c11f18fa05c2123c74f0e92091c3fe8d42848f1d243a6874f1aca0e3c1be8385071646fc55182ef09f616fc1c880b701e2293c3a58d67034a1cfc2dd866101f2091c3b487ab113a047c367802b0bd60fcc67947fd8e921d3c13687fd1abe14ec65148838b7616b426f84dd0bc60f0a3fec5130e9e1d244f5888308110aee1c5837d05aa179416c426d8e9e1d2c3a485ad07220e2c1be819b16e609b46af8131241a2a8c0838193057638ec8f2870085771d2c3a4874f1ace0e141be86e30dd20aea136c7490e9e16ec1c8838b0fc21d243a7826d0ffa350c07c8df298471f843fec7490e9e0df42d6839103362dcc3a58d670e9a359439f85bb0b6a13ec17781091aa611ec26f85450d1e1b8c3fe865f09511ff619885610e2e487c365426d8e921d3c1be85ad0722066c5b98189034a1d2c6b3874d1aca1cfc2dd838b0ffa350c33084f3024a09b45518027020e03e49258cb303251ff63a4874f06fa16b41c8819b16e616ec2da838b024a2a8c0848d5308f612aa136c7490e9a1d3c6b28391071616ec0928aa305de16fc1c780b701e2293c3a58d670662069439f824704da1da46d38d810ffa035c1b94883816e32323f1c0f90fc30494551478b8e9e1d244f58071149e00ec00842478e921d3c2df838f072202dc0788a4f0f761d2c6b38561034a16d41368247246509b63a787490b760e441c580f902522a8a123c07101b310943af40b78e961d243a78d670e9a359406c8c610cc609b43c58b73016e483455182ef09f601a44f5873f07160df4083819305b21a3c365889d0ed21eec3f18b110fc2004407982468fc7069c2b080f724651f862da8391070a05fa1aac8830fc1036606c826d07160e1470482b10bb2093c0e940d987160e1415882b5037e197c06c432f8e9a1d248ec426b8caa1a0a06cc74b0e921d3c6b38be1065e1e2c5b980d90e9a35949068aa305de13ec0d3873f07160df43f181e518460d5413583730ffe1dac44f86cb19671a3c16c47e38e921d3c3c58b73241a2a8c08381928f5b22843d6426d8e921d3c9068aa3071e0e2c1c28017002609b43f182350baa32ca136c74b0e921d3c6b3874d1aca16ec2da838b070a09b23f1c013241a1d3c3a685bf0b76471c90083eb0bbe175430b478b87160df43c582d901b202dc3a4874f241a2a8c3a58d6713d61d346b285bf0b760e2c1c285e50fc6) (ReplayFast.packedGroup 6 0xfb61f685b907dd2bde1a28722954f119c2b285c294a706bc0cf49f388de03b24f5c74b05fa19d436e4183835a060a4b9c65715ed227e17a826c8ffb13fc2c884610b851da61c383770ed11e4627883d48d0306a4038855f02e90b8e0019185028109b62818124848f195c38141b5a2f607820b7c263047d02062f18080825319644b940bb85da084201dc03b1d221d2c3a4874d1ad200ec2dd85b50966351c1c583850cca34da040c65921fd01266d38d8101aa3722020c8550f2100ee3a587490e9a35a405b873f0cbe02042f58041241a2a9c0d382ef09f61b3c44f88a10f1a012403480bb0072294c13b845b01be00ac0148cf7179200ec69d925302dd00ee2df85ad0762111a01cc74f0e9a0e442df838f01de00ec01c861e81770124034874b0e921d346b4865f0082483455382ef010217ac39f84fb0d9e227c450878d034e02dc04c804f0176294a027c27708b6036a024c74b0e921d346b4865f0082483455382ef010217ac39f84fb0d9e227c450878d034e02dc1c885bb0b6a0e140c18b130086294c13b845b0092013c04c802301b60374038802b1a36326467b404f8e921d2c020804314a648345538129009d05be31a8c28825309b406a81191b91013e3a4874b0082010c5298049016e116c1c285b50722060c589874d1ad2197c9068aa705de02042f5873f09f61b3c44f88a1109e069c2d6837d1afa35e46c0816f0b4a067c0c88b76809302dc13b873f0e961d243a68d690cbe01049068aa705de02042f584fb0d9e227c450845b0f1a069c1c885bf0b5a0e3c1be8027003e007400d80dd033e111c1348b771a7602b46144043872216fc1c780f1003603b2020c0810bd6012432f874b0e921d346b4874f0e7e0e442dd85b50b5a0e2c1c2837d025228ec020804307ca013c0c18b13241a2a9c17784fb0d9e227c450878d048e09d430b85dd0369091e0d28027016e1d2c3a4838f070a294c028827708b608a4123404f8e961d241c885bb07161a040348129004e02042f5865f0e961d243a68d69016e1cfc0d382ef09f61b3c44f88a10f1a013c9128a52809f1d2c3a4874d0252020402183e500921d3c1c885bb0b5a0df4070804d033e185c5bb85dd0212138c6ac4043870a0e2c04081290e9e1d3430f822900921d2c0278614808304a401380810bd6012432f874b0e921d346b489f3016e1d3c39f83910b6a0e1400380131a0e060c58981a5008233dc30f845709ee010c01f8aa714a60bbc13b86cf113e22843c680df00de2e3c5f240418e961d241c285b50722004c0c18b13034a005401380810bd6197c3a68d69016e1cfc1c7804500822a9c52982ef09f609dc22d86cf113e22843c6824781be01bc1298be48253020402487fd048e177c09480491a0e02043a5874913e616ec2d6838b070a0df4158821905aa0cbc5e584de825302043fe85df0e921d2c1c8838b0b7604a4553874d05c51ff693087fc92e71d343a485dd0d710b8e17186510d710b8e3a5874907160df417147fd8e961d243a68391071616ec0948aa7010201243a785ad06fa18542ee85df0bc206d616b8ca509c61ff2040c74b0e921d346b480b7072216ec1c5808102522a9c0da85bb010216fc1f9408192e60e142da83910102060c0bf80490e961d243a689f30b76004c00880f3135e2ddc4f58651184712ac341497387221d2c3a485ad07160df49068aa712e6007400d819f16ee041c16a8ca4913b130475d4081913a1d2c3a4874d1ad2020405b801f162233dc2f68e8c962316fc2dd83e8913b1d243a5889d010125ce3a4874b113b4834553874b0e920e442df85bb071e0fcc9158cf714a62e8c01180ee81031d243a5874d1ad202dc1c885bf0b760e2c040812907e62a9c0daccf70bda06d2040c7490e960204632874d1ad202dc2df85bb1d1a17b42f78cf717920fa4023804d01b20e2c1c29215011d1f8600980108d03049455341b59c1a04646cd408180920a6468340498e961d244f9874d072216ec1c5837d0b8e17242ec85d518461f8461a89730d0231940248be501022c4c0da801108fa049435c8aa705c70b6458841b58e961d243a68d69016e16fc2dd920d154e03dc70685ed0bde33dc5e4803d07e5020661a874b0e9227cc1c885b5070a0204046817f14a603cc00882e30a761022024c7490e9625cc3408c650bb217543f08c3518461d346b489f3072216fc2dd85b5071e0e2c1c2889d009205fc0798011003e00741f4822d036922763a587490e9a35a42df85bb071e0e2c11a83f3036b2f243c7889c80931f842ec85d5186a0904047874b0e922c4c4b9868118ca1d346b480b7186e33dc2f68e4d1c1a06d407b8bc900922a9a61bc5d90baa1d2c3a4874d1ad202dc026897317921a042f78c65113b06d472647e18fc2227261ac74b0e921d346b480b7071e0e2c900924f002633dc5538235225125ce1c2838b0bb21d2c3a68972984717643a5874d0b7616d41c5838517c312ac4b94b738caa44aa588c7fd19492c3632885d515ef17742e94a958bfe174a527c5bf0b5a1112171c74b0e921d346b480b7072216fc2d6838f07160df41718a4f003a006c1168443033e2f2469d8b770bde028c6f24a4f816e1d2c3a485bf0b760e3c1c5823507e22f249168cf685c71d2c3a4874d1ad202dc1c885bb071e0e2c012801f045a049c5e482e3154d)))) (q (q (ReplayFast.packedGroup 6 0x31b66368ca5192d33de2f1837d07160b5c2ef8cd10326324473a87291ce132461be838b05ae33440c985ad0b76137c6e0874d21d63b2c7698ec30986346464886330bde33dc5c450eb83261d3c3948ec11d6e146c64b8c95060e18cc63f4c978e96064c63686e7192d43963a7874b016e35743738cc89bf71d3c3a580b70dca34ca021c5cd0b8e1d343a5874900861c0c183831b0eb639741cb912d19c70a5414c86851cda0a9c6fd4bb3976617c4671485d8e1a1714377919f10b9333e3198631198d01fe066807f04a5331e1cb8cce8f0f1d3c3a48786998b1d2c3a48d251a4e1b9468f48af8e961d244578ca5198e1b9466250e1912621e2726c8a90f8e06e2704ce0924063ae2704ced31d8638ec75c851d22c137e60c98631191d37ce39481929b8b1ca43784d818c42012a65ec5f31a6122be3a58749197a330235bc6f121c222ba021cd8100861adc4074d65860e2b726b0c39721cd33de73a8c6b83fa465a5dfc74f0e9a33ac6ad85f3177d203e3a687490b7616b46b246b78bba173c35b8e5d1d42203c07982bb151e2c44635480f9d5239741c2837d063a389411f830f04aa47ea35bc5dd0b9e17342e3874d0e961d241cb86b701e62a3c58882bb0d7a32ac40782c91cd233dc183864319621c342e28e6d10be1a1443e8299243933de2e78a8f162233dc7344b7d8e9e1d343218b7c99ef190c654480f896a0e5c5c58e69101e0c1c63f829718c2339e8be87ee995739d47658c6b85922e2a35bc74d0e921adc15d86bc97230c3c71846b7870a0df418e85dd0b9a171c3a6874b0e920e442da85ad071e0e2c35b819b18d60b2473a8e691c320c3c5c8848508fa05fc6fc8683094239b415a82a7187a1b9461d4b918b9e1d345478b11172232a42f885ef1955326e32180b698d70e141be831d072e203c73a92411c31203e0c984b5047e09541cb85cf0e9e1d2c0f187db1092203c1d583a9084e10a431883c918d632743738ecb1d722e2c8d28485151d010e6c0874f0e9616ec2d6838b06fa0b5c57183970086136c6688ce70326324c6478c9b0e5218c43198ccf1ce9326e1be838b05ae064c7698e711d8237140c9874f0e9a1d2c12a8633047e327464d83070ec71b943b1404395c60df41c582d70b7e16ec2d6804301e6138c6688d61032611046d5872919ee3ae26e2c6e718fd36ae1be838b05ae33440c9874b1da639c475b84291af21b9c644404380860954571837d07160b5c6d58cd11b892dce5b984b29b8b0e5c0c9872923fe39d26d5ccd117d52b8e1be838b05ae3aa47528d591cb91d861cb837d07160b5c3a7819317d61ca473a8e3b03c634d43ed8849101e1d841d580030c62017c0998dc5010e2b8a5f5ced31ce238e41878c7e80870df41c582d70b9e17342df85bb0b5a0e1411d823f063a03cc2718cd11ac2124c2208157019e034402180851b5616fc2d6844103261d3c8a4915b0d222faa6d5c74f0e96324c647862118f133d66738cf51d49339e2648ce69b0316fc2d6838f06fa374c13484471b01369e6a686bc9b3b0e5c6394d798e9e35e26c0c23f060e0aec6c04d9b9a7230346c9c6331a612fb63a7874917da301a6c0c74f059235e663f915b032535a66af8dee9acf095463f4d658576137435e4c8199021a4c6914d198e9e1d346a78693191d33d62618e9e97731d3c5dc4beb97d22fac75b4cd1859a3462654c78f0e9e1d3465886e7172233442f98ca899631d3c3a6874b1961339e2608ec0978f16b42dd84e30e9e3aa47658ed30992190c5dccbb922d2339a3c7c74d0e9202dc3c78bc70be233d25fcc6f1234211e25becc1f16fa17cc5fc4d618b9e173429d84929abf0df41c582d71ba637ac6acc729244d355e66b8ec6977b1d343a480b71aae17bc5de4d539da63aa43a785bb0b5a138c26482cd191d1d8e8ac87629a9b0af456e4d4b896a350a6a3c4b521cd350e1cb90ea98eb12fc639d15108f12e2e3a7874d171645ac63985ef18e934ee41a84789a6f0e5c7698ec3059612fc3b381e29a6b44fc7694b8d9cd205c463f4b8b8e9e1d345c58b8d0bda2e0a68dd14103c12ec66478b890bde32425d7ceb71d3a1d242dd85ad09c6132460d4b9b975e2ec42f68b9a978f1d343a4878f178d34569248cfb8e5218fa67bd20319e73aa42dd85ad09c613241668c80971f1d343a48b8e97ef1d3c3a68c0d181617b45fb4cd78e5248ea5f6cd270c6634825c7cb8f19ae1a4c3488bec99af1d243a68b8f03261a5460d4877915a21da66ac38b06fa0b5c0b88192999f45fc0f14bbb8bda2eea65ecd4b0dce353265dc8630b8932ce00a80109963358c5e185f319e131b63a5819318d21b946364ca58dd61ba401d4ca398fa34bc3738d2c98fb1d2c3a48cb7197a1b9465d4b298e96012c65886e51959288e3188a2301462ca2632c5bf0b5a179c2204c618c6e18d405b4a2198c2284c0568a2098c3028c0528b26983b02dc31a8c1c964b1d3c3a48b5f16b618cc5924c379a1e34343118bd0986b0f24614c5c521ca0e9a5e7c04b0e9e1d2c67d8631179e188c67f478797ee33943198cde8eb3061c02dc0b500061d643c3405980b6001402c4c19834a03e4175811e8cdf19bc33d85d297df0d040c14be5850603b25e4c63d07fa442c43f4b8f97de445c60c4b778c7617bc34c4b138742058c2498595033d0fbe238828b01dd) (q (ReplayFast.packedGroup 6 0x2643b185e706fa0e3c134823b0bbe0e442df838b075e0eec407822d0466093c0e080ed10650f1e9048c91078d203e02180990ec6179c1be838f04d205c425a85e30bbe0e2c5de825716fa203c7634bbd87160df47348e710f1e1a5c16b8b8a947b0e442d6837d033d1e1e29f875a82e3010c04c87630bce0df41c782690bc6177c2e783910b7e16ec2d6838b047608fc3c38171045a08cc12781c1003e03b40088a3d09be109c6774a3d872216b41be8153033905c63c38427008602643b185e706fa0e3c134823f060e178c2ef85cf147a0ecc630842d16fa3ac475d840b0a2605c488f4a3d8f0e010c04c87630bce0df41c782690e9e1d246308c168f0f010c04c87630bce0df41c782690bc616ec2d68787147a137c5f64a3d808602641c783910b7e179c1be82690476177c1c5822d049e03b4119801f002a0ebc419d20d00a51e1e02180990ec6179c1be838f04d208fc2f185df0e922e8c5f683b30f0e39a4763825718221ca44198eca8f0f1e1c3a7874d147a1e3a5d1c0430132179c1be838f04d2178c2ef838b075e0edc5d18e691d8e095c407c2d7171d1d8e2dd85ad0ec6179426d8043013217343a58749072216d45e387030e020c6c2a191f319ea203a51ecb9b19722fda407c5cf0b5a16fc0218099088e101c2f285e1101e07c40f4823717aa37345de842f0c623464752480f8086026411d8c07172e203c5ab80a114792f1e3b185e519ea2f1a5c9cca90f1e18c45c94bc78ec633dc11f81e903e216ec2d685e509b617845e34dcd885e3a826e4c74f0e9a1d2c3a48cb51a42349c6918d25175a17bc3738eca990332046934cf78ec6179467a85bb0b5a1d8c2f284db0bc233dc0f881e9178f2c445e38ba31aad33de1c2837d063a16ec2d687630bca136c2df80430132111c2e7823b17da3194203840b172e055c677cc07101f02940568a108ec7203c3b14cbd81320df41c782690b5a16fc223874f0e9a39a460d87870f1e2e6c65cc63319792e6e3a7874d17351d8e021809906fa0e3c13485ad0b7e111c1c582d70b76136c3a6874b0e9208fc1838cef15c632e46718bb9085e095c5c78c11181a303c3b18ec099df010c04c837d071e09a411f831b19de482460d4cb981320df41c782690b5a16fc22385bb09b62b8c2178bec97631d3c3a68bb0976714fc3804b9399521d343a58bb30dce2e4c2f78cb897733aa45dc8ed299c7338c7384bd58e9e1d2c6908d250c462f525e0c74d178133be2e6874b0e921c0418d8513241239746778e70983710bc72e4c078e9e1d246038c17982e18c460d4bc1977e2e7e5e085ed173d338e72e84bf1cc92e8e3a68ba319c533be8b08e6499d31ca4386803a98cb10b42178e9c97771c347514bb9897e3b0a5d1c74d177245a45dd40438b9a1d2c3a480430bce33a438187010636144c5d18ddb1b9a0e5c6328539221e377a632cce90e9217343a587031746010c2f28deb0bce376c1cb87010a260c1c2e3874d1bc612fc23c883510921fb414a82990d0a37241538de89747010c010826319d21d242e6874b0e060c6c38083910b5a0df45d1853918ca066c0684ba3808617941c5837d05b22e8a621c397074d2e8e02185e70bca1d242e6874b19d21c042898263047600842f085c70e9e1d342df85bb03e62e8c7638ea51d8233bc10b81bf07e2367c342864307a23b346789155188533be67487490b9a1d2c38180430bca07f4131823b04820c1c7288e11054606e489982949747010c131802103e6179c2f287490b9a1d2c674870306361c0411d85ad0b6a150c2dd84db0bc21d3c3a683910b7e0e3c5c78cf7042e093c1f880f1019a100c5d190fd243218cc68c869119dd43f63a7804b0c66336267bc0430e9217343a58ce90e060c6c2d685e107220e3c1c5837d046a066c0218263047600841c78385019203841294ce986fa010c2f2838b05b2010c67482630476173c67b8021002217841c2838f071607cc6b4c1c1103208d2674c0430bca17846744cf78016010c2f385cf0b7e16b41c7838506fa098c11d823f063a05640a982bb01a203240f984410812021490d821704a533a66f78de51bd6326e3948c9a99c72ee467485ef173932ae0458424993b06f4431c5c5241e1f1a021c5cd0e961d2402187030e020c6c3ad83c70fde1fe44318c910a7243f47304c91a2be39921e3c3070b9a171c3a6874b19c5010e02185e30bbe173c2e68cf71ad2008c5478011192232ac24783c716e70df41c582d719390f1e2e385bb0b6a0ebc1e3801516e532ae2f1837d07160b5c2ef83b3193b33446558b8b1aad32462e785df151e178c1be838b05ae1d3c3a58c91087644a48958ed31ce233446bc86e7193a18c4644512b8bc60df41c582d70bbe1d3c3948e751d960b2c5c5914907661a448a38c8e9923177c2f185b50b5a15048958c911ce144ae89485b50b5a15042f185df0e52324473a51298bc60df41c582d719a2064a88bc6431bc943fe39481930f1e0b3c7344e299c5248847164e298a3e146c7144cf78086178c1c5837d00160b5c6b48cf7231e43ac21d80cb21fe1214668819322923a5434891471a3143fe2e790eb080e16fc2da85ad0a8a056411e8085084943ae2da85ad0a8e3706079854099ef1d7c64bc5e306fa0e2c16b838519ee03cc18e8cd1047e09546368e751c763ae4033839921f1) (ReplayFast.packedGroup 6 0x7a60ec837d07160b5c2dd85ad09b600f42da83850eb61514571823f04aa07a411e8b5b1c1238ec7698d35177234dc20482cb026e473456f4b5b8b5a16d43ad854503b20df41c582d70e9e1d3463682cb1c723b04187851f199633242f7919683db37e40f64b4f83b2482418d8ae306fa0e2c16b8307169e33446bc4b4f83b20df41c582d70b7616b426d874f084e334467a81ed164b064c3198c8e948b03540594a4399ce0a5a520d0e30fcd1b0601c874d0e9216ec2d6838b06fa0b5426e86c08fbb16ec2d685c90fb928de18d8704901739c472e83970e961d242dd85ad09b6399467183ab101622b43f3882f08f211d42898a37052a0c1c65287051ce928de24a874d0e960a643438e6d0d8e28ce3338d548fbb138c2494789860e31fa1ddd1ab03c50aee3a5874906361e1c38241ed99a233d466341eb854a06da0f4cb4f1d9505c64248788808713241d5403d872e0e6c74f403982e2173c01c838b0bce0aec1c785df0466007c1168015002203cc2f18cd106fa0b5c021809904d217342e3874d047608fc90b8307241239b47388e690d8e260c56e403980720aec0f481ed0bc205c42e7838f07160e1411d823f007a03cc6b48010807b16b42df8043013200e422382bb03d207b42e785cd0e9e1d343a5874907220e141be91f317360c743808b7b18ca00f40088b8d07762fdc5198a42807b16b42df8043013200e422382bb03d607a42f28171090a2d6c5f6403982e2010c04c85cf0b7e16b41c7837d088e09a411f803918ca306c60392088073010c04c837d071e09a411f85ad0b7e111c0b885cf072200f451b80f3180e0c6c86a87dd033e00e23eec5dd008602641be838f04d20aec0fe874b0e922d747388eb71da6304460781df00ca1b943ee84010ff2209201cc04306fa0e2c2ee82d701320e3c13482bb0e9e1d343a483910b7e2fa401c822901de290201cc37d0716177416b804301320e3c1348be905761d3c3a68749045600e4520ca4514861a4c8ad40398576010c04c85cf007200fc0084a3786fa0e2c01e85dd05ae010c04c838f04d208fc2d685bf088e482472e8e71072e2ef45c89102807b010c04c837d071e09a411f823b0b5a16fc22382bb02e2173c2e685c70e9a1d2c3a48391071608b41198b5f049e06fc0e080ed0d0a290490480f3180e004401e82571822303c5fb8a36948302641be838f04d21d3c7348e6d164a190c5f380a114812ed659c80a314512d7e021809914792d6e1c8809923e62c945c881871c712d2600f8cb294672d240508a330bda29025a4cb5b0bda2d225aec2571ce129165af80a11489290e5ae80a114852e463a687491722444c0c94b918d221a5c6434a37981639a21ddc3910b7e0e3c077801301d90aee0b880430132173c2e6874b0e9216fc2d683bb0bc2179c2f2844717223a847638dcd057609540f88bb5180e28dc7658c0d86361c0a51bcea10e5228dc68a4bb580860e5c718875980c61d6215dc3bb0bc22e442f28ec7047e2e6c18d8ecb0576335a5cdc5e10bce010c6e68ea1072e17343a58749070a0df4718831d00c61c045bd851322223ac25c8c3bb0bce16b42df80430132111c2f28b911d4a10bc5c683c697230eec2f385ad0b7e010c04c844717221e3c1e38c6516f610bc3948ea897232e341dd4a37832621fc8c58a36971b179c2f08b108777010c04c838f06fa09a41dd4b4f97222e3259ecb3d014628b251bc3970e9a1d2488a83aa94471b1c34d480f969e028c51b43c78e9e2e6c1e385f30bde337a1e3c74f0e9a34c42f88ce0877705c402180990b9e1d3c3a68749072208ec4078bb50bbe178c7388ec704ae2df41d783c7085a3adc2038c07172e47cc51183ba976b203c02180990b7e16b45da8c0d1ce217742238c1b078e39a2606cbb5101e08fc0b880430132173c3a7874d0e961d242df85ad23fa48242238c0721aa319460883c7181e302c2ee861f1d4a3b4c75b83c90dca01948c14c0b8086319486a817123fa1d343a485e91d423b2c75886e500ca100440f88ad10161f541d590dd096a0af435e4bb5901e010c5da8e5d1ce20e5c2ee8c1b186a32f2407c171101e302c2ef8c17171e30341d991fd16fa39a260bc68f07160df416b4c0d8bbe2e3c1d98b7d21fe3b2a605c80f0d1e010c04c85bf0b5a0e2c1be8c0b088e306c16b8be89817203c347823f02e2010c04c85cf0b7e16b41c5837d05ae48242238be918ca301e29d840a97d32fa43a6874918221a4c606480f80861d3c3a6880f0bbe187c1e48bb51cba306c5e3c39718512ef602185cd0e961d241c2837d063a38643808b7b00c6144c2008e60974716fc2da8b7f849e1092407c68f047e010c04c839116fe2ed46308ba3101e0c6c8f98e19030e2c925d1c3af177a2e8a5dac25700852dfe34785e896f705c42e688b18e961d2444ac5390e0120ce43e88948ec721f445843c78e9e1d345bd8c0d0bde302a1ddc0b7184e17bc5bf4171808602643b185e706fa0e3c13485df0b9e16fc2da838b047608fc1dd8171045a08cc12781c1003e0044212840701ea0c6c0ac8c9682e3010c04c87630bce0df41c78269047e05c418d83c682e31d8c2f1837d0bce0e2c16b83bb008602641c78269047e0c1c0b884b50bbe203c5c78e7119a231fa407c74d0e92318412b8e691ce239d439480b71a7217bc5da43bb8086))) (q (ReplayFast.packedGroup 6 0x1d343a485bb0b5a17445bdc657245117462dd85ad09ba17424e5c42f21cd22761cb88959816439a2e8c5ad0b7e225422385d11d9622746f2842f17aa2fe22e8c80b13961d243a680390d7217442d685bf112a111c1cb8b7b0816144c5e98ec31bde13045de4bd390161d343a485ad0b7e111c35e82bd072e16ec56e8307047e07941f48b9296f71d243a686bd0b5a16fc22385b50a82302c5f4830710b63b0c2608be717d9272e2d685bf112a111c405839703d20e3c1be8e751cca09a46e9842f047e0c1c4e584b51942144c28d91a51cc1272e3a687491b4d225601c8c0d112922be01c874d0e921aec15e89ca912b1b04405c74b0e922dec40588af0cb62252457c80b16f622bc0f485bf0b7616b41c2837d1da63b2c73a8bd31c760c7411f8263088e37bc217806307d2352c5fb4c35885e4582405cb7b073e202c2058513186a0e5c6338c75885e378c63a8dea98cf2dec1cf880b0816144c2d685bb09b60e5c6338c819d8233d46504c7d885e37ba61acb9b16f60e7c405840b0a260e5c0f48ce318e63992405c0390b5a16fc2238427101630363ea82bd04c608fc183913497d30af489a480b83d2202c7344b7b915e0e5c0f4874b0e9216fc2dd85ad08822e445f48b9b181631f432d87010e06144c1838b7b09c630d25bdc39716f52fde5c6874f0e9a0f1c60681e517da2fdc3488d9298fb0e5c7698d4718cf0e2c1be82d917192fa60f488af172216fc2d68441072e1d2c3a485bb09b62e6c6058be918ce0c6c3828513193e2e345bdceb71bd601945bd4c67915e07a45c88b9b18160e5c6338ec11d6e37ac71c80650a3a2dee5bd840098cf22bc2df85ad088207a45c88b9b18162fa43a4874b0b6a150c38283070b76136c1cb8c359a9a2e325eacbed046e2f5260dc5ad0b6a150c2dd84db07160df416c8cf5171a347c7608eb70a3a38e25f4c5bb0b5a136c3a7874d1da63b2c5dc8b8d1a462fb469085ef03ca2eb25f3c1e51b912e462df85ad08820e5c3a587490b760e2c1be8e711cc239d421482d7171a136c32d87010a2614f42e28e1910c2019c8864b8d97221d343a48c80915f16fc2d6838506fa1b8c4578be9171a2f4c18e823f04c6111c2d685bb09c616fc1f48be7183610bc6eb4be79d8e1ca42648be69837303460bc7291d2930363a68749016e34e42f68ce497d307a42df85ad08822fa45cd8c0b181a12d46b04c1180ca350a606c1e90b7e16b42208be91736302c5ae839707160df416c8d57181a2e4475b806516f610043218dfa96bb1d2469387291d6e37ac0328b5c981b13246f54c0b98ca10a46ef4bf98e961d246928cb50dce349a5f4c74d0e9216fc2dd8e691ce239843948429016e34e42f683e919c92f4e1d085bf0b5a301c5cd844696f70e5c8824b5d872e33141d5851316f522be67a8b8d16ba16ec2d684db072e16fc5d788af047e144c131844717a62f9e3a480b71a4e10bc88b4baf873e16ec2d684db072e16fc1838b9b088e102c2898baf17a71ca47608deb177b10bc6504baf872e1d24693842f17f2378a5cdc03907160df416c87d4971b07a473887290fe92d762dd85ad09b61b8c0f485bf0b6a11042a08b5d16bf33d45af4b7ba20210025afc5bf0b5a11046628c6518c210a46ef8eb704c61ca45d74b5d8b6a16b437185410b76136c6718e61085233125adc2531603022c00847d584c600840fd41ed873e174a0f4c74b0e9207a42e487d503da2c0475441ed83da00e40f483970e9a17243a486bb057a2d6c35c41ed8faa07a42e481d907160df416b81ed23fa2f4c5924b5b896a2d6a592c1931da6354c2648cce83db16ec2d684db03b20df41c582d70e9e334467a8b2503d92d3e18d823e951f1d6c70447d583d217240ec80390e9a1d243ea8b5f0d761ae415e84b5231a00f474f89cb8b8a218456e8849194a34ea3eac1e90b9200e43a6874916ba1f544e59209169e03cc29d8a8e96bb1aec35c84b5057a0e5c5adcb5b16ba0eaa5adc39722991ade39486b6951f272c0f485cb03b216fc2d691a5088e2c445478e8d1d2a1ca43c749cb83b200e45ad89cb16bf1b8c3e04b5b83b200e44e58b5a96bb31848ff4b5b83b20df41c582d70b7e16b422086e319a237cc6d541e983b200e40f489cba31a1b024e0c25523bd26f63ad89b78636091e3a58749048d216e63e8ca510b526763a58749136e26f437289c091731c34762485b8e961d2465147f5816e190c66a41e983d21fd407983a103b216fc2d691fd10b6301c2238a8f16222dca42dc1d906fa0e2c0f480390742174c16b865523fa1d342df85ad0882216c75c8ed31d963b3c90182cb0d8e321a42dc5bf0b5a11040ec81e923fa2b8c0ec8dab03b20df41c582d71ab11fd690481d90eb62b8c3eac23f04aa0e5c0ec85c510b622b43ea8cd103c51f067528ea119363aa20f4c1d90e961d242df85bb03d217441f487c111721fd46068ae291732d3c11f47f584aa07b23e0c75b0b6a16b41cf85410e921f047528ea90e5238a44ef47c18b6a16b41cf85410b7e11042dd84db1c1238a44ce89b7074a272a0f4c5bb0b5a136c0ec874b071e0e2c1be8b4f05ae07a4095823f04aa09a404c8cd119ea064c0f18c6719261f6c1a786e7064e212418887a70fea22e43e081ed1d4a35bc3978195022907b60ec8cd106fa0e2c16b85bb0b5a136c67a874f03d9) (q (ReplayFast.packedGroup 6 0x136c2ea808b048208fc205861d03fa494c00884850ec21f0230ec03f00721d3c3a685bf0b7618740fc801d07d51d861cb85c510b222a43e387610e522e3401d842f0e1a37a23b0ce5103d63b3226dc32b00721d3c3a68a42824f0e2c1be82d9024d0aee25a889c824f0aec01f80c5072e16b42df82d7088e00f41c885bb06fa138c0cf8c0b171a3b4c6f58eb716ba019409383a78a264442093c3a1072216ec1c5849309b61724085810d1476049c53542bb8b5a16fc16b8447007a16ec1c2837d01e643ac271831d18162e3415d42d7973603160628ae282ff17545dd40c5807a0e842df85ad071e0e141be83a7018a111c1348c07189103162dd85ad09c600f41d380c50742301c1c2837d063a08fc12a8cd106fa0e2c16b819322922fac3488b8d0c623462062c37d074e00f41d0803f070a1dac29d8403063a08fc11e8255018a03040bf801119a21d842648bea82ff0e8401c83910b6a0e3c1c28007091205fc2e980910bae094a3b5c3a7007a0e84204803f00721d3c3a685bb070a0df43b5831d01e61f7430a86171932006c909476b86fa0e2c16b8cd118da2c9473a45d1971a31845c744db8e96064c64486e519050e9e2df85ad088216ec271837d07160b5c6d58cd1171a064c21487291d710aee7698eb70852216a0f4c4b3092100f601c874d0e9216ec2d681e916f600f42df85ad074e3a7c15d839f0ba2111c20585130b8a2184424883519ea11e215dc1e905760e9c75285bb0b5a136c01e85bf08822e6c4118dda874f00f42df85ad074e0e7c2e884470816144c63a81e9007e0aec01e876b057a359401c874f0e9a1d2c3a48703047e17240f286168ed717442d683a7073e16fc223840b0a2616ec26d803d171a32022e8c80b05750e9e01f82bb065616ec2d684db03d200f401c874f0e9a1d2c3a485bf0b6a11045cd8c0b0ba2150c18d87030f7608fc11e85c90482185430b83c903fa07945c68ecd1ca207ac1d386c1a1c61f222e8c2bb03d22e6c60585bf0b5a11043a587490e0a0c6c60d42bb8b7616b426d81e90b7e0e2c1be82d70ba23a9472e82cb0eb6064c15d8441171a452431886911a3117462e881e906fa0e2c16b85bb0b5a136c01e874f19ea33440c98c8f0d82144c3c38e711cca18c48b046c18e961d246b287048ba307a4371803d007e00e43a7874d0e961d245c88a8f06361c0c2e486150c2e0f240fe8cf519a206d20f4c03f0e9e1d2c2df85ad07160e140f48ea90ba21b041958e430ed61dc4223839f161a3a8c15982a50e1a00ec62f863118951dc60f4876b1bb63a7c2e88ea9007e1d343a585bf0b6a16b42208e9d0a82146c3b88c6510b634ac696830722b22c34751476b8d821dac2e846c18d8217423b8c74f0e9226744ef863113ad17460f48ea90e920e442df85bb0b5a0df475284db0e5200ec05b85d10ee20e7c5cd84471bb6101c3118cf5033e2f646938b65172e028c52447718ba207a47548ea50e523a7c3a485bf0b6a16b42208e9d0a821dc428d8ddb1a5e098c60e45d195c607a60f485d1007e0cac01c874f0e9a1d242dd85ad09ba1ae42e48a438c2e28ec5d5476b807e0cac01c874d0e9216ec2d68263004207dc11184dd0d7217245d545d18d8207a223bc4b518e507a62df85ad07160df423b844703d2174416c876b0f833b4c6f7842f19e51dae2d685bf088e16ec26d838b06fa0b6467a8baf17f210bc66b8dea8ba3302c2e88bb91d7230446f745d18b6a16b42a085bb09b62d7a23bcb9b03d316ec2d684db0e9e0e2c1be82d703d239d47698bb90596064c6678c8e83d30df41c582d70b7616b426d874b19a233d40c98c930e521b9c372876a807f00e43a6874b0e9211dc01f865b0e021c0c29c830721aa07a46a686ba83d3174423b803f0e921d2c32d87010a7243542df85ad088207a472e85bb1d4a2e6c6ed84e3104500fe2e88ea908ee0e8401c874d0e920e442df85ad070a0df401f84471bb61f0432c86bb057a067c5218c071c4a0c74187818712522b72521d0d51d3a31942e28add00ca2184652910c90bf0c1c3f5c241047900fe23b81e90ba239743e08659007d11de01c874d0e9216ec2d68b9316f62e4c2e88a431bb616b42df84471d3e00f42dd8ea509b6208c1cf840b0a2614fc71280630b8a218442f884910fa1ee441a87eb08ee2f4c18387bb17792f4e14a814501fa3812411c74b0e923a746328065171a171415e886115ba212418388230e0a144c2004b938ba2290c6ed85ad0b7e111c74f803d00721d343a48ea90b8a21844248823106a1f045c9839f0816144c23c8477096a1ae43288bbd9d46126c7024b939d3a319428d8b928f8317443e04a4383d2174472e880b80721f5415e803d1aca05ba3b8cea91d3e1d242da85ad1d3a1504632851b1a5d17462e8880b0e9a1d2401c86590d7212d435d82bd072e1d2c1c885bf0b5a0df43b882470e024634183831b0a72066c2208b111816290a5c9c06508012c46131802101a11dc601c880b0ba219643a687490d7212d41cb918d007e1dc44e58de48ee316b42df85d11016196401c918d007e111c1d0874d0e921ae425a86bb070a0df444e8c07063a2c4411f81e5172631f41e3403f80720e842e985bb0b6a0e3c1c5838506fa098c010816f047607dc18e81c301e608d4008803f002603243b884b302ae12422e8c80b0072) (ReplayFast.packedGroup 6 0x34ee1b182d89a73130c5cb4d378e2e22dc8f04d35857a07e2697c5d704520f9466281d307860a1463a4d2d859e0782695c53d01e6320a693c381070e0ad2692c2cd052d348e1d091f89a43066c0684d1f867609e41c94cf5853233d268ccdb91b6e0e4a68ace2d1c560e4a67bc2cb03b933d6165829299e711a48f14cef88263d0a673c2850c99339614c81d499c720cc3ec4cdf8bc2337a670c4630785337e10c81f699af0be41194cd594d62192667c46b0fb92eee1538bba998b175c11483e50c3132f625a83aa9973177c1e14cb58cb6124424784cd192132a6384870106721c92651c33f0e490b7e17b86dc85b70b7c1bb82da99430b3456e4c99840a078264bc513096a320a649c68d100d324629385310b85323e383872506ea1cf2645c86d22cd32268988bf89907196c2494c8181c6023a63ec4690c9931d6231864c98cf07f46244c65a3160ea2625d11d052d312632185f8983b409c24d8fc0983705740d681790b85306624d84749823194c2ea85d294a714745294c0d859a2f52605c2ef05752fe610081b897ef45345f7c42907552fb616781e297d7472408a4be990662162442c7a502251fde44288968f871f0c3fb4be78a021b725f2c51308f12f6615281bc97ab0a941494bd38e4e1c0a5e4c29903ad2ef61e883a897770b341494bb9857a07f40fc4baf842e073a5d5c6c70cd52e6e44285c4972f04645c9c1130f4a45b25c8d0f50fda0a4a5c7c2f305b10ab6156821524612dee14980fb08e92d96153829296bf11ac0774b5d8aea0d140c14b2d90461f92592c365033d01ee06a807a962710ac6a14af785321a22571c49b1f952a3e10581b894d712d421391f494a710048d78864949307f40fb4a4386861c9251dc2a3114127ce24d82a713bf48f423a49d783fa015a4cec3c9084e0f0a461c6530e321c1a456c0d5220e1dfc03d48a9854a2286149889fa26606f244ec1fd04aa07da44ad1451127223c34d48878d8e126c3354885a2ae11d243ec653233521e614988718f42044a433c41307f9219628e847890c3442c200485b88560eaa42cc69d08f21c9c28987088ecf0e6c3b3485781e62c4a42ac399179121461cd923e909f0e848ee484d89ea30620e5c5d903951e46228879090930bcc645481b8e9a4702367c7450d9d1b363a286cc82e706940b94175834a05d2398c7410e611b2e3a286ca87530e5c1d440df8352037a06dc1a901b5047e0d3811e8e2f1d0c38b43fd87320ff21fdc39907f510061cc84008ff3215440d47c390aa1f0a001c7f900051fbe3fc87ee8f531fe43d4479d8ff21e723bdc7f90ef51176424845c8f7321243dc47a790921e9a3cdc8490f351e0642487808ef321243bc48439142210a41dc8a11075205e4508816908b230c422484b90fa221a3dbc87d0f6d1e6643e8798906b224c438477f91261dfa415c8ad10cd1dd64568774904722a4442480b915221922e2c8610b89169642b85a4900f21442d24805909e1692401c84d0b491d9642585a488bb20ac22e437390060dca001c765000511d61cd847488f30e6c23c41958346065206ec1a901b90eae1cb83aa8fff165452947fb810e2fba3efc74b15ed1f760d88be48f8f06c44f9426d835e09b2027c1a9009d1f062828c9886a30be41a847bb802e46723b8c74b23691dae17c91ba8ec331848c840f1836203c2075c1b101d503a60d880e881df06c407740ed836203b20bec1ad02f905ee0d6817a830306b40c04407873e101a0cfc1ab033d066e0d5819a8c9b1d3c326464b8e9e192a324c74f0c91123e1d0848e891b0e84246448b8742122a1e2c39d07890f061ce83c087870e741e1449187421242249c3a10925048e0d78122824b06bc0924405873e1012204c39f08111c963a587248dc31d34370473d8e921cf236fc74d0dbd1b763a686dc8db71d3436d46d98e9a1b620ccc1ab033106760d5819c8e771d2439d47398e921ce239bc7490e6d1cd63a487348e471d2c39147218e961c8238fc74b0e3d1c763a5871c87df06c41f7461d835e227a197c039065d136e1a091cc841f083c1b987ff081722843ef42bb86e616948e98804848f15cc20d41e98b8a393442c417f8ff60dca094c373100e2012062c02323e901fe0708092807f171486c8878807b00e43a58749072216fc2d6838b070a0df401f803d0742031432c807f048e1c0458685d3231a0c6c29c85d7033611041598b1102523a8c7128e431bb6061c1528c65165904a601e807f0e92031432c874b0e0214e401f80390b7e16b4220918d06fa04a41c882470636066c58882ba80ff39f43a680c500721d2401e86590d7600fc09483a10b7e16d42d6838506fa01fc586817f03d2111c603840708160c742128485047e08f40f78b0083d30e842dd85b5070a0df40b7831d01e614ec0f442d784ae10bc3ac407f818a05fc01f832b0b7e16b42208397007a04a425a83a1112a0e141be802102de2c4403f8153063905fe01e80c500724632062c0c51cf901fe1c7838504c6004403f823a818b00f406291fd0e921d2c32d87010a721b8c5c880390b7e16b422085130b760e2c1be84e305b21f546058b8d1bd63adc093c06522e5031601f80c5024e3aa47528729007605fc26d412787160df416c803f018a049c01e83a10b5a16fc16b8447080e0e3c195838506fa301c18e823d04a6))))) (q (q (q (ReplayFast.packedGroup 6 0x279c7618ed30eb70e6c3ad4b6d8a26016c2e480390e9a1d2435c84b516da3b0c1cd8c7296db1d3401c87490b921aec35c84b50a26016c3a585bb0b5a1c0c4f3830709ba16b41be819b057a0e3c1c5838505aa2d4c88f8de30f6634525a9c43b16211ece0c38063028e1ecc08a4b47a28243724f3c5c90e961d245d9475b898631ca1c8c39721ed016e4588e990eb600f421d8391116202045a985ad06fa067c3a4805b0e5202dc01d86210e1a2f040258e330806061c5b68ca513ce2d1a02dc75b007a10ec1c888b101022d4c2d6837d033e109c3a7874b1c72018c0c38c031d9a1c3401d8b71127a18cc02d4c1f82e202d21c8c39110ad300e01e80811d2a2f062ea872916b702dc3218e8c96a737bc6f58729016e00ec321870d1bca17546f44b05803a004257fc06322ed215e29d8408872316fc2da85c90eb6100c07984250926172c1c885ad06fa067c42b815d011247c41dc803c93cf0e141be831c8eb722c42e5838506fa301c18e8039007a08f411f840717463a7c8fa85cb071e0e148d2823d080e12145ad41db80a2182c029414b807a052c0ed8e988bef00941e2447f849e005c0e941db83b6279c23f83c90b7e16b460f8d9b088a008c3a7874d0c860e6401c85b50b5a437c8a290e11056477c2fb825503fa2d3c0fb875b0a863864732851d1ab5076e4f3839d08fe0f2401c85bf0b5a3ab43218c1f1b360e6c2228023078a12d42e9865721be451475b90e11056223c8ef85f70d3609540fe81db03ee39824f3c39d02e5154601c8550878f17ac13583c6912b0b3444a49e38cae137a441c5bf0b5a098c22247bf803a005410b80568ec300548804551873a174a135c039071e0e2c135447f82963a6401e839d0072174c3298657225109ae1e1801f180505ce01c81518cb6174a0a5c74f0e9a1d2c39f85bf0b6a16b43718643016e052c37386e50e1e1c4438681730aa213dc20d89a91a1a32bc2a085470b8a05440ab812b22162bfc5a9858708fe1d841358eb48ec3069489283fb00c2112c8e7447f8e9e16fc2da841b0b5a34342a080b700721d343a4847f21fe1ae43df8d088aa31d3c3a685bf0b6a106c688417382961c3432180b70dca1b8c3a7874d02e6356c2da85ad0a821d343a789e30072174c32a8e9082e7052c32180b70dca1b8c2da85ad070a0df40b9812b0a8e0c7487241738c8602dc395814b1c4235b427b84510e1e1cfc401855123461b8c32180b702961b9438787110ec21c342da85ad0a8202dc01c874f0e9a1d2c3a48e811d22104c32a868302e643fc35c8b050f7f1a4474a47618e9e2c1c0b984131d0115460a5870f09ee1cfc228876f0be6189c3868643016e1b9437183c90e9e16ec2da85ad0aa21d842a08e950d22137c6a447618296189c32180b70dca1d3c2dd85b50b5a0e2c1be83a101e61d840a88bdb1d2a1a4c3488c951a920b7427180250ff600423b0c14b0e1a190c05b86e50dce1b8c3a7874d0e96439474a86911986120c87f86831d21154645286e30b6a16b434786cb05d2154488a85408aa31d3c1c5838517822f6c90a8c568297190c05b86e307921d3c3a6874b0e921cfc2da85ad06fa32c44f28d6313ce13dc89585411aba32942bd8e2922ce334c095886d0c5218ac2288551048244d43df8b0f02962dc43b086bd109208ea3dfc1a5065a01d48e747618e7e16fc2dd85ad03460d643b287bf032a026422284dd11061d8474f90faa26b1d3c3a585ad016e1d346b185bb1d2a1a4426f8d50898f131c2d2512b8e961d343a786431ac6279c01c91150ba61954894ce950d8e3a4288ccd5d194a334a88bc0731499440e25a84789b3700e48818d9a983f00e42139103183d4456040803c9917322c31751139cb21d6c74c510f9cda1d6c76741e9873207a2886c20303bd440e74f83c2a203085c0e94e03855206ea6fcce9118bb3a2424d8e02936f00f404085b50b5a15044db854298b31d343a5874918b2316c6fc8c5ca1ff16d42d6847b0a8137ee6fd8294a1fb080c0dc918703bd21ae0ef918110d533960fe8ce4a1b3007c3f050d58016001c01e839d0b6a0e148f891ee9d7347d425a8be597ca4692458c65b11613ac60c380b49d5347d424191a49d4b462c6214ea3848206e2750c2d903f13a7e1c7837d004600941344dc38e52370a74ec7ed052d39f62dd85b508f612a273ac25703bd397603190f49c9f01340774e4d916e200a428c683092a21426cdcc1f0e9e1d343a48d9a9c871d9c0f14e3ba302078a718c51b08f130863188c209a7320cc7234c15873634e2609c2c91cd930163a78749182a304c3188c049c5b0b2456e407b80ba01ea357c3c50d5e327a715ce4f1476383a13ac0390876033413a83c2915b01744564e259d821ca47614e139c261ca47084e099d961ca47634e05804a08aa6fdd11922c937e637391589be706e46efd13b0f91376e8a2882b0bf5309e10b8dd6983f31843a7874d0e92307c3188c269baf00740fb4b7d96fa31841e349af871e0e2c11a822d003a004c0708091002226bc06441498292066a6e6c5630a8d372611f8407018e36aa6dcc27f0c9936de01281fa9b570da40ce4da78a0a13f41df4d938c86322c3164d799baa375c2e14d6f8d2617da6b4c65b0a7a03cc2484d658d8e17da6b0c3c90c31356613e80f09aa716ac26f4d4b897e0eaa6a3c2f105b1) (ReplayFast.packedGroup 6 0x317c6b1866509663502457c74f0e9a1d2c6898d110cc6311a44dc74f0e960e3c1c5838506fa3a646d8870d0826344a418c14900b600f41358883047505265d381490c4a190c4578c951d1a17547208e91073232ec3e88bd88293016c740883100762e9c31986430c8e052401e88af00b6172401c874d0e961d2439f85bf0b5a0e6451c89b719fe30045d48d17088a0eb406382ed0d72342c5aa869109da16040d183591ca21b3444d88a7118204a4398824313cd28e6418805b0e9a1d2c2df85b51472106c68b4a398e9e1d3430f883100b61d2c2df85b51472106c66d4a39974e190c6b88399106200ec3198645029200f41d1805b0e7e13dc51c868d21be31cc4108ecb07f61cac28a880694731d2c2df85b50b5a0f6c20d8cff18022ea422280c1005a28e25d3c831029200f41d1805b0b9200e43a7874d0e961d242df85b51ac634cc5e182ed174e1a3c35c83ad19e232c427b86cd11461a345db841b1a252ede22883d2974f1d2c3a78831029234cc3a68d63007600f44578ba70baa3a543488d5121a232c47464ba78e961d343a78d630076176c74a861f0d220eb46a84b5b974e1c024dbc05b0b7e16d420d4831829200f445785c90e9e1d3464a88310bb6187c4db80b716b63a543948c051d312d6e01c874f0e9a1d242dd85b50d7202041d684a91a6234743308e90936f16fc02d85b50836172401c874d0e961d242dd8621009618cc4db86b901020eb42548bfb179e33f467c82370cc21c0c5ff8ece936f18842df805b0b6a106c0258c171d320e642e4874b0e922eda418cc950b7e016c2da841b0baa2efc3218621009620c46398e0890632efc32185d50c4618842df805b0b6a106c025865f007a17243a58749010226dc5ad87011d961b944184bbf977e32540a48c058e921d2c2e487010a261c0c1cc90df10420c6c20080671c41300e1cc8c56977f02dc0a4803d177e305c74c4bbf8baa3a342da805b0b5a02042a085c900721d243a686b9016e2efc3728e98977f1d3c69483ad177d2ffe2e480390e9a1d2439486e50dce3b3435c86bb010212d415e911f1d792f060338400976f1c042898c56974f016c2e4874b0e9216d42d6848521d6150c0ac87028293016c3a7874b0b7e16d420d814900962e9c3188d1282932edc2df805b0b6a106c64a842d084e00f445785cb0b7616b41c7838b070a0df42098d791d1a36c40118b7d24020fcc00880e10126032c0a49234974f16fc02d85b5083634244578bb7192a10b4630874f071e0e2c1c2837d174e2ffc74691c50b7e16d42dd85ad040635246bc4bb78b7e016c2da841b192a00f4457874f0e9a175430f83e5180634242168c61084e0e3c1c5838506fa47142df805b0b6a106c1cc874f1aca30145e08bb69acb172401c874b0e9216fc2dd85b50b5a3a446bc870d00463a648fa8e7d0e0130162df85bb0b6a16b46b78d65180935be1cc8bc09adb47444024bc19d222f0433386271939300e2168c61084e1d3c3a585bf0b7616d42d6803b180618c45e18e411acb35e46c782011a93098c72c4b7d80720f0c74f8b7c9a1318c46c0403f807e33ea66cc02503f1330e7238cafa23a0a4a457c05b115e3a0264ac05b1d0122be2eb88af1d1931ce3a4874b0b921c0428983990c62315e88283fa915f176402d874f0e9a1d2c2da85ad0c8622bc748803d17be358c3638e950102315c7448e990a82146c6ae4bdf87160e3c1be8385082636c42ec8e910e9e1d34313870d1d32315c74a86c7049e2f7a62bc7490e96172438183070e02144c01c874d0d721aec04084b5057a447c74448af8c8616fc02d85b50836175c2ec874f0e9a16ec4578d11174e17cc66c83e91d221d3c3a68d110b7616d43638bc1095230860408e9497831d3c3a68d110cc23402457c74f0e9a1d2c6898ba90bde345a3c3c38f0716007c70244778736454a02dcbc100b609043c3839b08ee190c45790df106a467c3148bb3881a08f420483070a261bba457c78708ee190c05b87291d2a190c05b86e5176511de3c384770baa22bc607c70d1d2122be3c3803b0e523a544578786980700ec3a7874b1842303a5e2c255047511de02d878708ee00ec39488af1d8d11de1cd85c900721d343a48623016e1ca43728ec708ee1ae25adcebb0baa3af202dc05b16b63a225e0c05b1d1120c62e480390e921d3435c84b508f220c441a8bb30c5d2d6e3c388af16b52ece3a680390e92172435d82bd0d7212d4373911e915f0e6c2e480390e921d3435c84b5115d2d6e3c3805b16b6305c5b6c0b70c4200ea5adcb6d0e5200ec3868bc516b52dc614c84950d0d2db6760839b13cd22e605b803b0c8622e24f3d1671b2621b4763862f0baa1c3476647878f0e1d243a585c90e023a623c3cb6d0a26016c2e4874b0e9216d42d689e70a8a1c0c3c3830717662dc401e4bb387363a225b8d1671976171440587ef22ae2dc45d985d700722b7415e8bc108f212d4601910f004a07e430583c49807449c7204bc19d7a449c7244bb38b8a455c65d87ef22ce202c01c8add052a0af45d98ec11cca3aec75e802503f2190c0fe8d6497671d3c3a6874b08f245945d98643016e1a5c76691550cca358a5d9cec51d8e455434b803a96e3175401c874d0e962b7414a82bd05321a1c24a91651d82399475d802503f2190c0fe8d6f016d279e5b6851300b6)) (q (ReplayFast.packedGroup 6 0x35cc527c0390e9a1d248ea432f8b7e16d420d832e82e700f41ce81728f1f016c01c85bb0b5a05cc4f185d2865f13cc0a4803d073a09ac02d80390e9a16ec2d6838b06fa05cc2e9865705b2137c63d91f50f1e33420a4c0b7149e052419786531d310cbe02d874d0e9616ec2da8c2282930cbc0a484f2865f293c1978e8107323a547448e910d2231745cd4a4f816e07a432d8e9893cf45144dec82b1891220e55e810714b52146558810914ad05ce02d81728f1f09ac01c888303f51e1e57e8b51025e32b2388c0f30a7a05722fdcaab164604dc58f45d188f6150a2a8c0e100a5145618d823c89e702dc74c44c7860e0a5222ec39921ed0cbe2df85b50836012a0f4c03d00b615420a5c82b111e17ec5dc869a82932d6c01e40b78b7e16d401e80b70836016c3a780390e9a18541f2838f0716185c3718e810b5a012c394814b045607a474a814901021504744851b049e0cba0f4c5bf0b6a00f420d804b0e521b8c2d684c708ba07a2263c14b0b7e16d401e80b70836012c396872b00b61d3c01c874d0c2a3a043a5873f071e0df428a85210dca344c68b86330c8a18c46008cff04d2031c1d6809916aa342c0d1819509da131a0a5c5bf0b6a02dc20d804b0e520cac0a58e4080972db4025432f8e9e1d2c1978bd117ba18845ed414b8ba202dc195803d07160e142798e9501023a240a58e9105660a9462c41e98e9e012c0f487871a1a08dc3198bfc8ba300f4740851b1d2a020474444f38b6a00f437185ad08bb30842a0432f84821d3c3a590db03d102de01e80b70102016c1ce803908ba0cbc5e58ecc865f326c197445d8e1a00ec01e80b70102305a197c03d016e0204763832f19d23b12197c03d016e0e74176c05b00722f2a05bce810dc600f413580390b6a16b42a080b71d76146c1978e0916da0bb2197ce0d0e960e2c1c2814b1d8a0ad438682a718b50bb61cc90df1042391c8a7878f07f5052e02d80390e9a1d2c3288850816f016c0a589bd1d0200f41ce826b07321d3c3a585bb07160bb428d8ca51c52190c05b8e0b0dca334c6788e47240244748f88125161e0a5407b8aa085db16d437185ad0a823a041cc874f0e960bb432180b721ca357471283070e1a3af46a6832e85db016c0a589bd0b6a1b8c2d685410ba23a0401e839d04d60e6401c874f0e9a1d2c39f8643016e43946ad8d5d0e521cac39687110e1a1c3c8a28e470b8a2cf4415914f09e600442fc90d505da11e458386cb096a069445288a723ea1dbc0948427081e09cc22e49bd8b6a1b8c2d68541137a3a041cc8a4f13ce36f2527c5bf0b6a10847408149149d2cf61cc9152949f1d3c3218d0c93cf018420983fe937b16fc2da84211d021d3c3a5838f07160e141be851b1d763464209804b0dca190c689480f88021e3e213910323e917463a7874d071e0e2c9008013002e33b467582350bde2e7a1e3c0131a4509ae01e85d100b600e43a7874d004a09ac4f383b9076a18545be8e6884d7174401280231ba616fc1c7801f01de16b41be819f00b600e43a7874d07160b7473889bd07720ed430a826b1cd2052c1e3878f17161a4c40749bd8ba20094738838b06fa0b740118dd31d02293c2168b8c8ba3016c01c874f0e9a07644de86170c2a00f401183b1076a494c4f38e9507160df40ec89e705ba17424dec03d03b23a042df85bb0b5a0e3c1c5837d003e008c8d9819f01de08cc4de83b1076a279c16e8b3d175a35f46f58205059e2c5c5c4810914ed2eb61c5837d03b2279c16e8bb517622eb410282cf1b3d2eb658d8bad014628725dac38b06fa076416e85bb23662ed4167810d0216367c1028a60976b1d3c3a6842d190a2e1c2f78c86967b0e2c1be81d913ce0b742d6819f0e9a37947638b8d059e064c5da8691167926f601181d91d020e645db808113ce12d45df8de51d7626f40328ecb0a361d725dfc1d9176e279c1dc8b7d871e0e2c00f823316f92ede1c7838b03b2007c11980231d020df416e8bb719a22e2a5dbc3991bca3b1c1678b4697530b241494ba7a1e62fe25adc05b0cae1542594c6c70c86278251cc3071895279e3a6874907160df416a86bc936f0a5c3f390d721b926be666812f1615226e0318eb090631e1405947878e96012c68786e7165107a63a7874b186d05261c7838b070a0df42098db080b732543c381e9136e052402d81c3039216ec30585bf07e6013404985d91d1a3a44321889a8f0f05240f4860b00b616ec2df83f3042e17243a587490dc61c0c18d911280b707a40a4838b071e182c11a8047045a31dc3c38831007a016c2e585c900721d2c3a4838506fa08ec11e8011110603cc8fa8b5b063920c60f4838b02920e3c305803d0f0e08b463b805b0b9200e43a687490b7616b411d888303ca47d435d84de8f0f05240f4860b0bb60e2c1c78235009a011c63b89b70e9a1d2c2dd85b5070a48d48f78d2317c107a60f48c9480ff004c03f41e99062175c02d8399029207f401c85bf0b5a00f43c383c3088a07a411d825504c6465c72c41e99062052412081fd0bae0e2c1c2838f06fa07a48e248afa26206ea418c05b029216fc2da838f071622bc2ec841b045a20c40a4805b0b7e16b44d7803d088a09aa4d7c385071e094c1c5822d0b96098c4d748af9d1a3a440a485db038e16fc02d85b508361d3c3a6874b0b76190c01e88af17be) (q (ReplayFast.packedGroup 6 0x1d3c01c874d0c2a0f941c58617045607f41cd8e9906fa45142e290d722ae05641348d5f047639d45d18e710e52012a0acc03d010200e421d80231d71052606c847303d200ec32e839b00923a64040874d0e961fd4704864321be32ec2e28835233e1fbc8ab81490dce1b9414a8b7122c900ee0f4865101b20e6c0248e9900761c340ac88b90dce304c56e4159809239b401e808100b600e43a7874d071e0e2c30b861507ca07f4115919704aa095c11d8de9049e008c13a403b8736016c01c874f0e9a071430b81fd02b200ec0248e99010239b486f8835233e465c3198148838b3a6404081591d8a190c8b390df10da467c0a4415980923a6401e8081071e0df48b3886d02b20904317840d0812101c289843b10ba09a40c9c307047d0566024803d01023a641c7837d047a08ec183826910ba10ec0a9c51323490526315862901b709045d940d9807a00e404080d9087607a40118ea90092399416491f51d321d3c3a585bb0b5a0e2c1be82d509be064c328915b03c63af48c0870d130a32ea06cc049007a02040f4839f00b600e43a7874d071e0e2c1c2837d04d208ec11f8307063a036c06c8659180e215c176801123ae007c30a823316e503661c7837d009209a411f830701b1036e07980d99cca378c05fc2c9136d0126040803d03d23a641cf80390e9616ec2da838b070a0df401280bf047e07ec18e80d9002247c464f80f30ca20ad4256812500923af4705870d054e2222024c08103d202fc11f803d004a00e40fd839f01b200441be8385063a03cc0a98b5302b2327c2dd838b024a16d432884ad056a0e6c525804909e5036604081e9017e08fc1be8385007a009401c81fb063a0af411d824103ee16ec2da838f05da070442b8253249e29342568df90cba1a3c1c58385056a3a640a48e2a817f00f4012808103d20e7c05f80111d3216ec2da838b070a036434786510cb2036c92784a9056a37e474881498e9e1d343a5873f0e1a00ec6298d411a8a2a6439686430c8e0ba40d384fb0d9a229c150812881b7036401e802501020e7c05f801101b607a432c86511d321d3c3a585bf0b6a44dc2128df91d221c345eb8d410c4a341206dc02503d200e42df85bb071e0e14129832b002a07041f986af03f1036601e802501020e7c05f801100720e2c1be82d903f2052406d8307047a072c52680d8829300f404081e9073e004474c805b00721d3c3a685bb0b6a0e3c1c5838506fa197475484b3038a004c00b82350c2a0eb424685130a76100c18e804b0e523b3471c830f0291071604085bf0b6a0e3c1c2837d084a215c18e823d0382094a06dc05b038a337206cce9901b2370c06d8e2507363a643948e51048a384c1518c9c838b036c01e802501020e7c05f801100b600e42df85bb0b6a0cac00b801501b2109468383f3081207141e2851303f212d415e911f1c4902fe2dd85ad06ae11cc20884df0822001c131803d004a020401c85bf0b6a0e2c1c2837d078a02fc11b831d21aa056420482d903f21e2c0478424817f00f40128039078a0f248fa841106ae11cc00382631d3202040f4874d0e9616d42d6838b06fa08f432e80bf0a261514201814f05b207e40fe878b246a0cac0df8d570d0e12548b289bd105d02fe1ab841108e607a432e8081047a02fc1318a3d1d321d2c1c78385081212dc9058a4d02be094c19587e30a3e293e4d78b6a817f10441ab84730736001c131803d004a3a6404080390b7616d42d6838b06fa02fc2a28159029e08f426f82d923ea0f140fc8403079207f43c592350656293a3c5c5bf071e393a05fc41106ae11cc0038263007a009404080390b7e16ec2d6838f07160df4204878b046e435426f82d9078a07e405f8c8c949f279c6ab478b83d202042048357082211cc32e8263147a00f40128e990e9e0e3c1c2823d2416057c526825301b20cac37386e519922bbc321878a949b016c1278cdc882307a432884111497303c74c441183d219442088e909113314c54380f915b113ce1c581e90ca20e1415a8e0f000e3a64040874b081210342798ca51112481c6298a87187a03e486a8ad89113016c19581d71d8a09046c944f39a7e316c07d8a9e896f1d3c3a59118882307a43288357000e098c1c58385056a012602d874f0e9616fc1c7838b070a0df420882a7054a37dc19581d503ae383410b824f0c8603bc0248a4c882316ec2da8473095a1d2c208435783d23a643a585bb0b6a0e2c1c283570ca2196475e870d1c160ad425682a7082337e4629437182622bd21abc1e91d321d2c1c5838506fa0d5c760865501e60ad47668e11063a38e438682a7061e30f21abce8903d23a641c5838506fa122407982d9063a0b34636432f80ba43d2176c5bf0b6a32aa135cbf317ea1b945f841738cda45948ab888882931c343a5899510b9036e040839f05d902fe727808e810300f41ce874d0e96052404084f3017e1e3c6aa40bf89e602041978149007a0e743a7874d0c421e3c6a740b78b0e0d648f64081816e3a6404084c302e63a22040c4b5016e00f405f84b701b602040b98ed281b73b0c5278ec0817f02dc25a8a5b007a09ac01c91f5065e2db42c08e810822104c20781490e9a1d2c39f85bf0b5a1dbc40388c50eda1cc41b8835906ae111404c80db017e188461280c114a102fe3a7874d16de02fc5254a5b9aea) (ReplayFast.packedGroup 6 0x8ac10082d50592381c08c8a76884310340d881ad0a260014010801b00461084668823d047e090412a881f1c4e397c6ca805f1b6a1eec39f8e44903f0e240d881ad071a01840338da91c2e360c71187bb085208ac70a83fb04021cb440f4cd1871206c40d581ad071a334403080671b52385c6c18e23011e1eec11b822b1c2a033c10084270e5a207c1fd4cd1836206ac0d68e2700be36d404787bb048208dc067842719a1334e18381b1035a095411b808f19a5336e32c85d28843336c2104cd3a3f636b2210c5c10b6e1082668c389071a08ac72f8d951d3639146698cd099b7008400581ad0356056c00281b1011e0c1c2068513046e033c213800118ae38b472f4cd384021cb43e44c578002315a645c70d1915334672f8d9517f2391265ac1b1035606b406480cf000a100c0484cb18b7a16bc2e085b71af132b61c4838d046a00741164cab8f5a31ba652c5d50da2186a64fd16f052d326e0d881af03fa00a402c8d7694f306ac0d78b19020e29e25c1c1b1035e2e0c54480291449325617a81f8980311946004c9185f20bc40fc45d18ac616242e84a1182b615a40c149f987ca007c1e144e59422041c4fc44e189ca16a42704c8d88aa155c4024c8985de1b2a643c59b033d32161cc909698f7141427e83c498ef169c2d9844498e70d9c2c986b50e7931b621d840698c7193c67091e28c5f09fc317864f0c0531862f291bc98bf140436c4c5d898211d262dc46f01dd31662c58446989711a46dc4c478bc207e260fc1f906c60bc401c47c7983e21fa211c01d002a1f1c17d82f50846075261ec24f04791f1e02887c70f7d30de1f983c4984b0db42cd819c9847159c3914b5b800a07525aac01d16aa0bc45ad4c178492305a5ebc25b046e2f5a610c23d047e09341248c1b84c200f25bac5e10432175c17e82f716ea075260bc24d0bc208642eb823719be07d4002835b03aa0bc401e4bd78432175c11d823d16fa0bb413082f117ad2ede1278bb69827118c3244c0f8bae25ca602cbfd0e7522ee2ec88ba976f08ec11e82b7176d2f862b88be0980309f406080ec97ff169c2124bfd86d60d8411f4bfb86c61e3a5fac36b16a12fce3828bf18e12194c3924be187162dc43914bdf8b2e2f761b3873897b7101c8d283c323ea290e2c48a4297b30adc1344bb7802e093c23f8baf176e075a5ebc33300792f46386866c979f393438b4bc38bbe005400f8d2e976f0ccc5db4bbf863605825dbc27b00792ed62b981829767075c17c81d2844f005411381d29763005411381d4975f093c00b847f05f2075a5d6c00b1906124427e84e28c0700943014ba3802a085c5c54b9fa34a15942124b8d9012202c6244b8b83a60cec0ea4b7d843217840e98b75800a07e25b9c02523e92dc619c823c96db0ccc11e4b5b8ec2085c211c5c703f1107e21185b3083d2d5600a8bae96a71eec00b8097039e11ac10b80ee96a3165c39e4b3d8bce36da591c3d1163f046401b4a3d8a3628f2587c61304692bf62c5859109252b662f08c10954f14e46414aa1847e0cd411d4a9f84b60a1411d4a998b2e1cea54bc31302b62a561a0823c950f28dc2ba815e94b7088c6eb447188e20a2c3264a51830e045405a91a70f45292e52591a4949b1ca434e4a4b804a101c3018a4389fe052251ec401235e11e251bc31b0e0a1c2411e8653148528ce18a823c937b179c01289bc938308ec1ad82f30ff926f60fb82f3047e0d6c40dc81b047d26de1b288b98b2a067a458c2610471206e11d87fd85020cd401e47f58432178430d47e383e61e3e1ad823e8f17092411d474b80421d2a3a7c1b1035e007400a821700a11d360d881ab0e97098c0644749898245e239fc20103be32243e9472d835606bc87190d707560784085810d14c11abe21692048c8f06c40d581af152e27e40518a6c8c5f118c13f91e28c07179c1e145fd88da19222e1c595033116fe08a83ab0b771ea440845b589fa16b62c880488b470d7c2c78157033513ce290840089770e6488844b781c2004c03f8091068247ba256c27d0475126635482de892f140436f44118b3e16842d186e7069e34da1c9c30110350ba617486630d950e3e2c983670d6a1ce21c5c3430e450e16287812486fb182c54a43578c06478a195d1e30e4617f4608872485db175c0e842b98a72102215bc23b06ba08f2150c5650ad6124214ec09701220a0c07742758f0a472405a8a6b022907a611082d103f100e601c8d1e839700e460d41c5807232d20acc0391921052601c8aa6810300e43fe405b807247aa024c0390b8500f601c839280770ae41bf82b68073020401d88b11d1200ec01c805b01020e7c2e986571d2a00f402440d99b26451412088770097270411d4049807600e402d8081073e174c3298e90807b012418380d90932125c3a5803b0e921c14289803d010208fc74f8255047a0e6c025803900b60e7c2e9874d0e7e16b41c7837d1c8e451488e914f10ee11e40ac84b50976067413491f50292109c190829d22aa199431e863f16ea1914323834f03460aea0a4c03b0ca600e43a6874905260af434b869503f21dac63140d98e9600ec3a48049060e1c1428984768093020401d839f07361e3c26180491c8d012e01d80810e961d2429f8a3680931d343a5911d229e0a5423a8665146500ee02480d9007600f40a4838f00b6)))) (q (q (ReplayFast.packedGroup 6 0x68c260811082871ed40a14d2f84c607da694c08d17690a0e14180f09a3f018c0014a5380ce294a68ec4332349315e0328c569a330f1423091f49a2f048c689c5031a2314242454cfd86760ac2678c40919a7117c8d247ff8ffe140c1bb81249937159420d4105a2da1e6488e8105026e0a5262bc399085a4442603c39f180d0976132825d007910562d485ab23ea10541e04b9d85462c560de8af990be0a52565c307047928d611f870904ca1cf22dac45f0cb60a8432d8c830b6a1242513c7990f99214600990ec8f870dd418c8bfd17e5108686f8195a1c2477a05fc34d06221f0c0ca406d8a2606bc1bd85b7035a06ac0d883890b5e1084239806d0a8615044288a270e962d3c12a82d5146a018472f80bf1c0d28d60d581ad035e369405f8dac944f06c40d581ad0b8216dc18d815b0836283e003809090a3108423985b70b5e01b42a08543036206ac0d685c10636056c003885108360242428c85100ba01946da48519bba01846d147578eae20ba323c245037101b6323806d084e1084289874880db01b44288cd3036206ac3a5485180da191c20181b1035a0244002874d196201b42e085af0c8e111c0318403035a06c40488013002e001c0028095048206ac428823718ad21462f3839f07120e3459e81f703fa08d40c982bd07120dec14b87e522620b645868cfc80db39e472a8647080631b41c6837b04d210841c481b1035606b40d7851300da0e341bd8269071206c40d68091002e004c1158e3f10a206c465882571b16080450c4851835632c412b809b1b16080458a40bf8592078c3ed87d922ae447423c9165052603f4428406d847e0c1c05f8da305aa0b2488f885100da01ac5134889911201740318da89113368c02f8dca8c8f283c0d881ab0196008406782551a0e06b432387bb111233c2323caf91a2216f42108473141e34142d781b10356032c26e838d1a0e191c1c48021046617041f88acb19362e7451a8d869937360c51ac3d1098228d25ceca0f036206ac0658af90842002c0d685131a16056a57cca0f1a0a39e251ac1b1035a06bc51a8a9315f22e740358c9a9a23191c7454d0b860e342a507c647141e3a2a687c1e3052e33e612a8192942b016402980150459283e6588a0f0c8e17041c691e30002437c87081b10356190c8ef80a9013e2852656c1b1035e004c65680528c8f191c21085131d26130c23c9157000217123b3c76703bd33a6115882d8c9a187a323c407073e06c40d58b0d0bba191c2e98ced0bae20b465a8cf11a0e1d2c12a8889848233e2416ce8f0b6e0e0c392842108e616f425485af071206b42e081af1af238fc0318e1d0a7e3a5c159870d054a22246ff4647884211cc2d785b70a26195c2a2864719d206c40d685dd0f7620b4120808f047a001418391f5096a11e441b87ef1d1e449c71f4cfd9d1e07ac71f482d835a17740d5882d23ea002c0ad83071d1e37fc71f82a7103d20b625a882c99d3108432b84730b7a16dc25483830e4216bc26e8e791d1e3a5c6ff84c10e1a126c69e41738e1a05ca416c479105a44c47478dff23ee38fa323c6471a0a334e6d7805d1961191e23985bd0b5e06ac6698b1119d21374323805d1bce13045ab89f31b8d2d5e0d881ab035a06bc67e464799d2368c6df805d08e616f42d781b1035606bc26084dd0c8e343c2728107013e2d5a687c9f31b4933a66d9805d1bb1334e0d881ab035a334c6d98e5b00ba376406780cb04aa002c6744cd388e616f42d781b1035606b40d78cd31b5a01746e880cb0016056c26e8307098233f488f4cd399a6343c02e8dbf1a1a3692687cde71b8e343626082c913e5342e26082c9223d283e0d881ab014e02ac04e8a0e9a130f240fe861a99a711cc2de85af036206ac0d681af019e032c12a80050016056c26e8cd3098211e441790d703c633f6441806b09c933b62e085b7084910866768daf1d0a017c67e84209a0f06c40d5918887d32c64116801507d2014a58cc5bd036217040d783e900b12b2e02f8dad1b6636ec2de8389035606b42e0838d1aee08cc1f8820507a22b2c0968b189a0b06c40d58cff804610ec0654cad803e16f40d885c1035e0fa4656805899db33b421085bd0b5e17042db8d791d0a018c67ec53b1c3933b621081b1035a1eec1cf8cb519e20954131824119da33f404590ed19f133f60d881ad0122004c67ccd8b1c7e1cfc72a4ced836206ac0d68007001633b40484cf1836206ac0d6808f012a0014676c403019510862108e7e99d70a8c40fc89f0529108621081ab035a019c0328dcb1bc203cc0ad830700ca01846d181b1035a1eec6e780011b8e0a8c8904421884216bc0d881ab035a170440f8441019e032c5888255000a002c0488ceb1cbe36d402f8ce91c4d33ae0d581ad00c2019c6d48cd302b5207e2108389036206ac0d68383071a0dec01180c90e9a095440f806100ce33b46d68d1919d636a2676c1b1035606b404a8091046e001c62bc15b1c3910860d881ab0842032c06485af0b821d34220881f036206ac0658427081a144c62b481f84aa06ac0d68eab1cbe207c6da805f1c4e33ae0798ce982b6337618391fa903f0e240d881ad071a06bc3dd881f0026014402983e5045929d61518a7499a30e240d8838d035e004c028805306fa08b240fc1b1035a1eec7228e5f07120e341bd81af1b2a) (q (ReplayFast.packedGroup 6 0x9c632f8673135e158438b40f7836228c41398277172a09ac66440bb841e06c40d581a1035a263c138812f064a284c05d859d0b42167c27a84ef09f213ec5b08b63169a2da407b817509420aac184812904e609dc58e85ff16cd0c262de81ab05d60b9c58e8b330cf20e4a155c5bd071206ac46388bf0e621a3c36e865f0ce619fa0bac5af06f61a8c39e40f7835606b41a4834f16760d2c25040bb835609c409781b114260c944c78389034206b41c18175163a00a413982eb055612845688b670e8e116c184834916760d2c5b485ef06aa496406f80f70f1a2ccc8e8840b0d9e02ec32f880086ab0bac1398029035606b41c1838d00d201bc0b385fb023e094c3d781b306aa02ea184c2eb04e600a41b9873900820c22155c98f05d606c40d5812f142609cc0148325034217041c68741069e1ce41b981670082037c22d866282eb06ac138812f0362284c4c7820f034206b41c185b7055605d41b782e105de0b9c59d8b69166609ac5b3845b06961284352868f0d522d8c2c08731118a1dbc52787138cea1c92352c1ab035a04bc1a584a10362284c22d83250b7a06844f582df149e2dac382865f1da21c5c45e872f0edd0d2e2d7837b0d4a1cf20bac271025e06ac49b81ad02ea0d2c1a4834f164e2cec25087130d0316bc1bd86808e2707942d78389070616dc1c6837b0e461c94389822d0e7a1acc43e46818e7a2b8439d417584e204bc0d881ab142617041c6817504ee198e3268b6682eb09c409782ab036206ac5098325131e083c2de81a1025231bc1b988bf0f5a01041958b4d02ea2ccc3318b690726197c33a8a4f0cff1c5c5b5466384e204bc0d581751666263c0d88a1303420aac1928c6f0f5a0dcc020832b169a17fc5b38129107e22fc1c185b70cc61c9432f867f16c2156c3404175834209c409782ab064a31bc3d6898f01ee05d408f468181f2128a331c271064a04bc10781ab035a293c5b587170cc6188c32f8b330ed617ea2ffc5c1071a18448f1432b8056116408f830982ce037a155c1ab0e8e1d145b3826b16d105d60d58271025e06c45098937131e0e0c2e085b7071a00ac5a681750e8e1d0c5b3832b16d505d613881ab025e263c0d88a1300562d3401380f7126e0c9410785bd034206b42e085b706e61ef4340878702ea2d8474b83f30c1617fc2e98c110cb612a20bac5c10b6e156c926817484e3263c1c481b1035606840d683830b6e0e3455f8a07069a09c458587250cbe0c2433a867315ae2c0c19082e701f613d46b58739159a09ac583827718de1eb43f8811f0556009c01581b3161e2bea39cc02904e632ac08f43098b6e0e0c0d6827116161c940d58abf069a263c2e0838d16121ce48f18b07122a0c240d681b1140e09dc27d82ef0e8a197c2d781a106f604a44538a66922b06b41388b0b0b6e0e0c40ccbf10e451ce60d685b707061c8c3928653122a1c24389c5af06f62c3439e4271835606b455f834d0362281c4c785c1064e206458487130bd609c427d82ef0e8606b41c481a1070604a445386cf0cbe198c15a8ad68e270bbc27d87390e8606b40d88a07034217041c691e3160e09dc094870b0e261c12570c6570e0d1c4e0d6838d0b82478c58388a70362281c22d84fb0e8606ac55f81a10e26062c2d2471389f616bc1bd871314cf3224347873c8e7306b40d585af0b820e341bd8a670e72128457985eb23c62b82579c1ab035a2afc2c387430362281c0d08ad1160e09dc22d81290576229c38986ce95a317041c6864c94cf1d0c0d681b1140e06842e0868f14ce17ac36688a7025209c6138827715a2339c5834a67841e06b42e0838d15e5206638581ad131e083c2e0838d14ce1c1440c8af3a3c63b24570c643160d206610781ad0362281c0d58abf15c22c1c31086230f0e2b441148da1005600a457d8613159908a60d885c10b6e06bc57982290c262e64028422983620e0c1c681af00b2014c114881895e7006c0c38dec95c306b40d88a07035e09ac3068acd00b200a46d04a678e1616f42d7838906f6299c39c86dd0ca61c1a533c1ab035a2afc4c786a5020e2b82107c5af06f61b8c39d820e94bb06ac0d68b4302622bca1b8c1ab035a0dc252cc1ab035a06bc52c813114cd293e097856116d5263e0d581ad035e29bc0978a5c8c1f1d1417784fb1ada1b32135c5c1071a183c8f1420f8b6e0e0c3718723035606b42508a4f168a2bbc666856106622d042c38359035e2a440d88a310e8216bc0d085c1071a1934664863304ee116c318826b196e083c22084450132263c40382bb0eda046c06e498f89de13e466083ad194d083e2db83830dc61c8c5278b450b820e343268cc90c6206c451886330e5206ac5a081ad15de33341988359035e2a443a081a106f635344c7826903b2083c5ca81e5020e31a2107c27700520bac321820e931f17041c6864d199226440d78a9103562d044c78263020e190c65d918103c6399c5868e6e9a9b16dc1c186e30e46293c5a28cb70b8206ac5a08ccd035e2a444c785af1a9a111c13181070e1a32ec71d8e6a9a9b10ec38681871bcd293e0d581ad0dd61b9c5274b45835606b4372837186e22d126a4c65b0a7246945a887089a8b002c29c82b9091615ac6a0cc7b009134fe13c82529a7b15a48f74d3795c6416a699c39b1dfd34c61cd90ac986f346461b4111834e) (ReplayFast.packedGroup 6 0xce437b872082d70e1c1c082b081ef1bf405bc58d0e75010602781ab035a2afc02081ab035a03dc5628553157215e40b68ac30b820e3417380b7035606b40b580f7158a1d0c0d88a011572113c0d085a50f2609dc06e80a5155a08dc3118aaa85cf06ac0d781ad14aa03dc56285530362280422781a10af216f42e0802700562ad4173868f0c1e17ac1f942e78b5e0dec39e40f7870616dc37a8722808306b40d881ab1402013c55f8ad11582116c0d78a55120616bc0d0837b0e761cf437d86f50d1e2b142a980410ba61a843588ac3157a15dc07b4041835606b455f804f0b5e0dec39d86f5158a154c39e868f0df606c45008ad11582116c0b581af14aa16f40d085c105ce05b456182e90c1e0bac2bb8041157a433c55a42e9835606b40278abf15a22b042d7837b0e761bec37a8ac50aa60b9c0b68ac30e7a1a3c0d88a0108b61d1c0b585bd034217042f685ef156a2aa417488a50ede15dc8678abc85d306ac0d781ad14aa0bbc17486cb155e197c0e385da82db06ac0d781ad02da2952173c5af06f61cf434781ad036206ac500845b04ee05ac0d78a550bd60b9c55a804105d62b0c0b6c34b02ea05b2175c2ef0d9901060d681b1035628040d78a55005609dc02088a485cf17ac0d581af035a29540d88a01120616bc0d085c106fa181c5548ac305d600a430786cd0aee228c55e876d075a037404c8446823f047c25188390f5501060d681b10356280422c81af14aa13e42d785c100821fe406e83db01320e8c21784471571052e363814a85c317942e942ab8e0e1c1432b8b5084e30954067426b884e12ea114c37b071a452a050c1b103562d6451f80a11811084632c84d70925083e27d8c0a836b1754368861483171754368861682d321dc31d40bb8e521c344f8404f835606b40af804f1c3902de3268ac0809f06ac0d6804f016e04f409b81af14aa16bc1bd816901761cf435886b302db2af40858ab0817705b432f8169017606b402780b7027a06c40d5813714022b44560845b04ee1d1c0d78a551202083c0d083830b6e12845f9834f0e462b143218553064e1c5c76488bd117e17842ef876f025239cc75384ef09f20bac17081b482db05a42e680bb035a013c05b813d036206ac09b8a0115a22b0422d82770e8e06bc52a820f0b7a0e241c185b70e4a05b456287070942154c193834f0c86062c76484fb0bba1b745614169817606b402780b7027a06c40d5813714022b44560845b04ee1d1c48181af14aa083c2de8389070616dc0b48725158a154c193816d09421c141a786431d92062c27784f909f62af455a8ac30dba181c34f85d2831706ac0d781ad14aa16f40d087650576230417082ef0e622ac4561868f05bd05b62db83830e4a1a020b5c1ad035606bc52a84ef09f62af40ba8ac282d302ec0d6804f016e04f40d881ab026e28045688ac108b609dc3a381af14aa083c0d0865f02d22b142a983270e2e22f43b784f509de13ec55d8abd158619e40ba8aaf09420b9c20841698b6e0e0c39180bb035a013c05b813d035604dc5688ac117e606b40d585b707061c8c32981b11402116c48181af14aa16bc0d0837b0e7a1a3c2e9866f0ce22aec561854f01ef190c30740bb809e02dc09e81ad035604dc48185af070616dc1bd85770af62af4250873d0e761ad435586b11562174c38387250cfa0a3c55740b7809e06ac0d680b7156604d449490f6816f02dc2db8383103206c40d6804f026228145688af108b609dc0d580b709421d040c4857d14b2083c0d083710e0a154c31186210c862b3c5748ec90176297417784fb05761dbc38a88a50d9d02ee0d881ad140a08a46d0802b00522b9c3098ac8816f06b402781310b820e3405b864d15e102de02781310b5e06b41bd873d0e761a3c32b80bb14ba03dc05b86b10d662bb40868ada81ef013c52c84fb05de06c40d68131140a116c3a3857d03420e0c2db876f114a1b2c32f80df8e4a1c1a05dc1ad026229641a5810715b502de0d68909070616dc2a9854f15ea2bac3378724809f02ec2e0838d01ee06bc05d8a91016e332c27d82ef042226440d68aef036228c40d58b41071206841c185b7071a09dc22d80df135e1c8c392865302da013c194832d02d205ac61d8bcd24b219f40138029172a06fc1a891b9046905b60d581891681013e0c5845b04ee0aec1b9816d0082061c02740df83160cc42b0845b04ee13ec1778189057502de10880bb035e2a440d68aef036228c40d58b41041e16f41c481a1070616dc19580df05d60b841738b9518d230ec135834b1992128422d858704e21c9436e8393135e1a3c653856109f202da138c1af152206b457781ab1682068432f86790cea32fc4d7855b09ea2f3a108c0bb0b820e343a380f78c9a332206fc0bb06920cac07b81af152206b457781b1146206ac5a0820f0b7a0e240d083830b6e0e341b991e118de01043d882ab116e102c6538309172a00a44268cbf04e21c9437089af0bd618341088cc90366116c31180df179a01a4129430981760d2419580f7036228c4107826b0612116c664434983562d040d6835906a612841a58c68865706b405d8aef03562d041c185b706520cc461d8713135d0c260d78a91035a2bbc0d88a3103562d042de81a106e6478445b82ab194e0e4c1388cbf0ab613d40c582ba85571ec402084f90655))) (q (ReplayFast.packedGroup 6 0x3faa595d16722620a9458a4b079a6e11da576c00704022fe4576803495b722147cc4a5d94ba18b23dec7d10f79293e417911f239204e408a414f859a4912041c0070812101c0aa846501de0a741c0814f01051a8611e86a103f128c6723867922cd22161cb88851f05289e8988b9c910b3d94400d1671c8e44c488e8b9c8f5b0a8c18791208f5727ac11e4155800e22d4049809106822b6a082c00b000e0414079880101c222d42ed81db022e06bc0aa91a5084e10f430983e700aa07f411187ab21321eb484e8a271fc51eb61cd90611f9a28c482247ab910a293c1cb87ab20021ebc84947ab872e1eac3d68fda8f57380c84087ab0f99293e1cb8fd120e24124518c2a70d4922165188397149e2c1c7ef84c11c8e0b244424b07872e1ebc8424a4f872e289c3d68fd4944f0aa424d8a26946334dc3ab48c1854e040a0aac00b0806055406548b5800e10240a7809090033e6408280f300163e747c18fa11eca126c2608c5d13e6455c1648a4f1f19041640081051f3120062e480e1096e176c07a81db035e12048d2843d1a26184a240c403160d04167b28f8305de00ec07a8f751baa3e841cb85c9020a125424091a50916109c5188fa3181a290425044819f420e5c29c8fa5061e44ba184c7ef116904167ba800b000e172440084190902041423e84b3131e1414284819900ae23140fe829322660c22082c8c1189a46c4082813b165d12067d08539090120067d08409057212062408fa510022c9e3868c529613000c082883722c9076e005800703b512de070800708122c2425b4b1d84161db687a876c944f040c5138e029627140c091432b81c2002c003832a961f0f446144b0b83360d7c063823e8657128c1958054960f002c58340d9881a0362584c56901211dc63b88706960f0384575858f01952c0e04084a295f71bdc3164af587a2082c5d04aeb80162baa579c4c107552bc61cd8aef8982439a576c24101a6024a3abc4c10eae3172575c0e122362ba6065836903352b9e214917895c313041d44adba3de023456d4083a3de020c56dc56908112b5e04780930ae647ba568c24b04792b3e01e91e70b7a1372566c58b1b992b2625a8384903300941b982231bae07e41a9881895870f2425a836e9583184c0248433080d2af62e590d89577469420385890aca151255cc4390c252ad60478b5f012d2ace005800707ca015a558c2fd0dc12abe0d681b1011d2ab627e84b29553208c8b34a918ef21f3a10ec21d007905ce28d8172950716cc223433b86762db2540c46b0835299e38686ee94bb20d43e546c18d82310a52cc29311421f9c12090d7228608ea52ac06721e9293e17785c70f9e1fb43ef8308949720441d44a4986f20e1c10e8ea0947f0d6c01e4613882e184a288c1210a2128c624284cf081210642d64a1387be014a4fcc35b13f126be2e485c7135d2816363889493f30d7459e49eb866e47ba460cc390916313409e88c0937b1f4412a8a4903751c8637c8720935f133463d848e8e430ce4390499195321aea2d6d1a519e216b2484c03d05a224224c7c5a70b5212ca49bc5b30b7212ca48ac01d03f1242610f81f8920730c4595810914fd231e2c78198878f00741e348c5918a2cc40838a82918b04340858a62914f123c45384929183170c59748bf82462a0245bc369033d20661d68819116d22f613e80ee916f0eb463a861e914f158c25948a5899a0f841b748a38376213665787cc90930dac39d481984fe187a400c5670e391fee23284468ff30a943f147f5965a19b23f8c7cf0fda1f8e0dd87df83fa34d414947bd8fde2e723d8d10b17811ebe15186a48f5b391c3d5d11d0d991e3665d87d104022fe437b91968f1717242ff8539234a33c42cb84468f0f0c3c42e476f8a5610223b6c7cf03751d162b1856b08111ce628386d88e63019c0014717859e07846718a228e2b391c2e2914f23161c4e1d5842717c91bf61008bf903be1bde1208bc48b6b14e415c85b523491bd62b180488d9f007c1f283c48d9b0a945d444b18526080445787e4895f12c42d884ae8d970c6c38446ab8592343a352c2c919851a8618382bd05211a7e28d84768d0332ec164867fa3022b7433eccf903c519e6898911d1629131e263823c8ceb19ac25a82bd0d8a1afa2fdc5c90bf61022338c2511465198e187851f223d184e20c80488c1f0c3c28f8dfa8c1b290c8d245ff8a720ae42fdc419195112a66d384a88bef1034204420f834e083a2d2c24f16a516861cd8b9a8b3f0194589459d80462eb22b0c363033d108e10b84228aa306a4646454b94960e122a4c397000513ee13087e289e726f459e44ef84b61e2a251c0130aa112861cb8042836b17740da418b8bba062a118c0211a5d08be1188387045d126617a812483d317740f444598bae2df2208c06709e5102e2eb87f486af11b41ab43db8bbe33121c9c363109103de1b080f687170d0469443858bce2dca1b9c5df13f10dc61b68c8686df179c2fb4359872e32121aac50b07250d4e280849886070c0c1c243518ae20e2a1a7c56f0ff50d2e2ba87de8693144c25a8492866307e40fd82150426306a196c05306570bfc09243298b721092193c39d0bce174a157c5d9055e0742184c1bb05df0a941518f6a85d7152c2d3854885d3126c23b42e789920ea20d0c25721ba18fc87087d682db) (q (ReplayFast.packedGroup 6 0x147403386a5885212ea28ccc3d1e99145e26085170902010c1cb85a10b8a462c42d8afb175a126c2ec8be48a2f1304021804b20aa3f942ec90a70823126c2d0440f8f9e1fb40dd8bb905210ff65a9829687ef3f6c0798fbe80872d0402143cd872e1a9202dc0670b8e002c003842b030e0ff405880b5081a034c12a823b047e2a840fd81f70502094c179805b012109667e080f31fcd049e09591c280872f340214111953e192a021cb51079a0e5c65d918116760e5c8a290e321be438441081111fce37f47008afb01e610ac093885b240a3f045b484110086145c28c84b9081e190c12c91ed0c7104461cb84c10222391c86f91450e8e1d0c8a7883521c618a423c83f715e50f360258fe48797045409e8296822313041cb8cbb1c8e45142d087a9229e438c088847915c22bcc2bc854f079a0f2c429483d8d1a20f2662d0a70baa4292660d06501e6403a65fc1a5034e03fa65bc133052932be0338390991b0bd40904bf1a3162b825e3d1870379012e1c8804b17e2017c0318f19178e12047a14bf187223234079804b1e6e01742408bf0995717648054ca7a3021fbc6874ae995d20332646cb0700963d3c1c8805d1f3a2f1c24090808ff7061c3fd4c8980c63ce2643d0af0bb2415a618c117186132162cc819a81b343d406c4c6f9676080c3e9913101cd31a67a885d51ea5317685785d5215930c61e48056962b017c87a8b14985301747b84b5996b21b0a60dc24523ed1e563ca87e495ab059c56a4a9582f60cdc54a4c0d8bb2172429f85150636102412687708f0f147c3c34bf1a0322f1c7ba4bcf85922f163ed87ed1a1d2eb68218bc71f052c260318b0897430a148f14b5f8476070c0fb4b5585463cba5a6c49b18b92d0e02f90f495f73d945e38fd495eb33c42124adb8d9a44f459d48b5a27a0a4a442c78501611f2e16490808f17051c3dc87ec8b4b1fb414a42b78a724692082c4c9059a16fa025c04b0f9603cc082824f187a221411d82b7179e27ac2d2410580960e8c1cb878b15b604145e388b516be1204400c801208522d67f5905b210a30ec781486b9bbe039a3c5c7cb01e6012c1d180990f1621ac5d682a7116a2f143f680d9052a0c3c82f48b5872e2004805486b8f96012c4358fea910b093c11d8bcf01e630f44f587bb04fa0adc2eb8007178e038406091a50a720c741bf833b0466073a16bc39705ad21ae0798bcd1656404a240c2c909011fee26481148f97012c58390af0f9630f4183839722463f9a3e5cb07009642bc5a090568f5f190c102886b0bf116963dd827d049e001c1348ab50b4a2d5425bc33b056912061cb83ed8cfe32ea0aac8770f9103661528b14810714fc8d2404b809617542ec83a301b203cc0aa84170c92416471f864301062f1c240904307da08bc77a83d1040a2e82041c04b0bb2175482c80d90106055206cc5d900962c1c82b404b8bb2012c06c81558746102420384b702aa14bc04c87fa81b3012c07987af0baa17641d1840d082e19243e58bc7186208bc1f68643110a2bd477c820301b2039a442cfd51dd6080c5f847cb8f5e1764041c885085e020a025c7af0bb22c1c1d1804b01322f1c25b840d2102190c10180d91fce039e15181ba81b31f243e590d7106a2bec886404b8f5e1764025888481070e5c06c404b960e10bc1cb8fe70546020c811806316862f8c44082410095020e1d1839701b210242038083116a14dc0738446960717242e386d30d71120620c85c9001612048d2843d16051ebe6068c1b0baa17641d18c2901322f1c25b8c311e022d343d78c3b854612c616484b09873377c0dd4c318902469421e84190bb21724007800b19a22c0e30984a50916140c5814c299836176444285d5072e171465d8bc50f7a3f12606cb070baa0e5c6064c1b8baa2c1c1cb80f3181b20047ff4b158f9e1fb458a4c0b859229661518a58981312942454bf187a22e825f5c7070d7e42fa5f2cfa1178e42125e7c007083210242b48096979b0e5c4004bc7801620223d7ce8b0f5e420a5e2c3971cb92eb61cb8b5e973711a43244b998a2a03d25cac2030f9e1f6c5c6c1b90dee44325bec1e304aa2d3a5b9ce8b0baa3a3a5b5c7ed0f9e2e725b4c42f23bd2cee1018b3a96cf07ec17981f696bf28c47e54b598e4e18fa5a9cbeb0fcd2bbe1cb842f15dd2d467f58b4d8baa3fa25a2c0e100a12d0e1cb8d1e96770b240f04b2d822e044a595c397161f018c87b4b0789821c561cb871495db0b440fd49c1902220dc38948098e9a1ebe2e382630faa08c44e0816e8f5b1f443f78b14896f0e5c56d800b0b8e101c2138b0715da175425b8b2d161e03cc15c815501a603040718b330f5a20241e88fe90f5e420a3d6cef11dd61eb47834b0f9dfe2cac85644b7880e109c82b80f3096e2c3a599c1f703f60bcc11a4aed960e0e5c59d8b329013002c2e38c4310121dcc898803500662bb40fe820b03ee04647ee4b41872e28c259dca31215e03cc15c90271fd61eb485e4a31854a28c2599c39720b6415c07982b920163f2c82f830f22452cc61cb85c4960f2b6c2038427160e17545968b0f178e0e5c59883d1144f391c8b3911d144e3fa2598c3971c8e459c88e9131173a3baa587c3971dea2c3c82c4b2f84c608ea596c0e102a92cae1e8820b171a310a583c4090a262c1c1cb8e4722ce44748988b2b173a) (ReplayFast.packedGroup 6 0x17fe32d85fe88470e1c21142678bca099a74fc5d51d3d3c5e1d081509a53178c6944bad8bbe2eb2251c01b09451b3e2ef86ce80ab004c070801b00a93b4e1b482689d973b2c29b8d2e9da30f840a44ecf860e06140b14ecd8a26058a765cd2f0a5a2b02764c39f00213b1e01080110b9f173c5c74ec5873a44225c7c7d5046205bc3a6835b171d2bb61448c62903728ec7fb41018f3204023a6c5e50042098c3a68aed10353b0e1018df29bcb005c6f24eb787ca186a527c46d19cd08762f0823100421d34133822104392026010880887fb13041648eb7149e04fc09d83fc9d6f0b24260916d0eba3adc6c94ebd9d7a3b062ea8818983f175c60f48198bc2206275ec5e106e61b3c1f282230b22186c28084de9bc700946f14ad9873e2b6248ac5e1044624523fec0210bc21ff275dc01503a9206e118826304ce206a75cc18705921e2a734c39d1619031621d80c49a1f008c6874d619cd2438c86b8c431ac2077a756c13f08f13a6e89882bd1d3606e23fec74d04c605bc118823b063208843fe4ca7897e0b2c65389c097471bec2e9476197461d3c10b876104923ab275bc7a5027a0452527c4c1149e11e275ac68b0d060a6436282930fe7490c34d43118fe60c42623c219188d099e169826703f53ac62c988489d5b13ec01e4ea98c363a9e144864c9d4319440f64c1f8bc2307a74fc6510da21a0a6dbd11d0ec636dc14a4e9b83fa07ca6dbcdb70ddd0b8632882e09d331f541188bfb171d3a5616684c31c252b9e260851b15cd1b2e3658b4e9d232fd43844b8da1ae44c45c64e8d8e521bb2739c4c31ce53a2614380ee9d03164c39a4e7d8ca21b446574e73859e34d266ac51d106e209466a8bc09ce30b2c52c4e6d848235366a6823c9ac307f46b04d6584aa44fa67bc20319ed19f633e913899ef359489c8307047a08fc12082550372461c67b4d658fce1f9486b91311aca33da712c7d11c4939ae1b6873c9c0b0b2c5c28e051975277e16684c313bd39a6320863c9ccb16bc2de84df186d398616590dc9cbb43a486e4275830e09d269ac51b149a34d423c4e5b8232044a135c5c522ae219428e806704d5396687a85a48fbf1f7c07347a18f420a4a45fc027023222fa728c0631b2532be2f18cae9c9f1eb441b426b896a09ac8fa4e4d854e183a724c5e3001e46f252eca5d037139161ef841b02f2023a720d1810fa22e3271dc5930e7538e675182389b7b0b346de4a87863614fc54382aa968b002c0038b44909b21340734e339c3232ea715c2cd054a330a714c2a52001389e80180f31f8d384e03181871c2645b2712c7eb0371388e1f086d50c29388628f830f1a9f018c0c38d4f22d938663f787d100161f8a664ccc90d7106d636881b50c360a2463a4af78d8a2bda709c7a502293846723883314992ede6e88bb71e2d383e68c8c370b5211126f6c74f1bd92e2e00580071715383632886d10d11382e0078b0c9c13093c0eb4e05a30219f2701c6d10d7137ee1ee864c9bf30c5c11c4df78626094411c4def801e30425c5c219183e07e40ea81d317160dec2e08389056a339c0c582d89bdb2e8c61382170ec207e40ea827906c6324401e4cdf8cb207b25e8c2a717a1307e66f821903aa307c0e94039992200e2657c6bf0d7232bc8fa4de1a28237826f5c7070e0237a61b0873c9bcf15c42124de5976e093c5574de38e9a098c2794de18592330c67281e09bbf0b2c5e24ddd8d060bf424b4dd9830e1f1a6e9c7450915370e24385d29b7f142c61b4dbd859240726dbc70b05321a2a6dac2c921f136ce26b80f49b63090428a4da586d62a6225bcc91096d368618382969b3f0b245c84d9b999a095c0cac1950fad364e1648c9e9b1f171c40c85da96bf171c0058b5e9b030a9c6614d7d84aa1f1a457c1fd115d35e608c81029aef01240ac84a7091535d610580e69ae70cec64882b09ae3135c8fa4d6f887e10dc0244d458016171c8fa8d190b9235126b6c7cf01cd351621c8d448b2b1654065478b8f160a5a196c32d00a935ae29f84089213096c4844b8d84062e326b2c6f703711b2e5fa853f0d95358e02f8f1c9abf090412a90fc921309844844d5d8c863eaa67cccf90eb1356e2e3800b1a1d2f4e3858bd29aaf34bc29a852b15811f1e3e391de9aab0dc40af481990321b3a6a8c10d052d353e3db81469a9b08ec1838d668fef130c16687f7144534d68ab88969a5f469455c84089a5313441f183c49a271b1c26188948c1b34143064d0f887634145ed4cd189861682666c2c921b9332e8d28be5080d332635f8caf86ce2a625f2c4030c06290c1c24bcd896a2ee61668a4c975b0f8426883c496d30914456460d98da10ec301860d07092c0e2688b0296a70e2c0af451789364592240c42f1f090fe617b86e0879b0d7c0cd4259850a192a02dc4c107f1012e16490f51789010e02d8517072e010c025848119760f343988258879b175c2e3800b054e448c6618307057a30f411e8241038607e48418cef1b25012e02d804300960e5c2e3800b1fca39fc15383cd1986448c83f82bd060e0cc41bf8c2096831724654404380b6176402590a70086145c64380f3195e409a59dc1871f05016e021851720ae03cc805804b20aa0e5c24085c520862eb40b8910b00b50fe61cb85c52316455c579847907f243da57dc49b1fc92a7e28e84768e8f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe240d881ab06f606bc16482d514ee2c5c50d810900562e241d68b8286430b246a6417584aa06c40d687bb02ea06567338dad1cbe0184321841310a905d60d881ad0f7609540ba8eaf1b760e640308db482eb08140ca81de825b0184433406b84e201ac73c8441036206ac3a58389071a04b41908e55181e08ac71f820102e909c61cf800d10c905d60d881ab0e9639541c48383071a0dec13887e707e22b3c74284c102e90fc62ee83d107423c5c6078b730d9a38fa190d12b025909c60d881ab21ae1cb40ef842704e105d60d881af143a00ac53d412d825a39e422081b103561d2c1c4837b02ea0c8416a8a68864304b42de85af071206ac0d6837b096a137438882d507120e3411981b1035a0fc453c8a730f760b2470b8dad00be292a0bac12d064229a41c4806b0b5e16f426e83a1181e2c341c681b103561d2c11585dd1e2e12d40968e79072e17042db864d0752187c4088175168201b40014321836206ac3a5838906f60b52096c5bd0b820faa035ce79036206ac3a585bd0b5e138c03587db0fda225c09682c9059a39ba096c6e3036206ac3a5838906f60b7404c81ad052e0c1c11f825503c639bc264869d05262ce456f872f064204bc05f406b836206ac3a58441231614742ce83ab0752109c065800b072e0e240d881ab035a0e340d784e5110600ac0168a6d14f608ac87a87bb00da01ac09691471b51167626482c91cdd14768c581b103561d2c1c4837b05ba14740d881af14522a2c01583a88a3b462c0d881ab0e960e241bd82dd072e16bc0d68ebf0e221ec428e8c43084e032c8a1859c8f63132471a451d872e06ac0d681af0a3a295c5328543825a43d228ec397036206ac0d6802b21ea280c0968a0a888306ac0d6851d0e22360c0d8874b1b0e16bc2e082c90a86144c29c8d9510c236443d88441019d1ec60d881ab0e96361c12a81e30fb610a43d848658b5e06c40d585c1222521860d881ab0046032c064842704aa078c8d68bc08a8706c40d5874b1b0e0b2428e804f060e0a5c3f390e321ae150c6c880231ace03222a1c1b10356078c12a80c9019e002c2138cbd190514760d881ab0e96361c1c4837b035e365c2a1804f060e0c6c16a8d8305920a5c3f7851d1b2a34146c884c11381147614b87ed22ae019c28e88650f1604245464543836206ac3a58d870a2601b42a1853f1b2a4484005912910c22f3a2a1c5131b2e06c40d5874b1b0e16bc2db85431a0a36446858d051b2213040d881ab0e96361c289823f04aa0b24721515384822f8a725c3971cf138f63b9875096f30e241c681d7039e175c1194a739c9638f47334a1996f228640158a729c9708041028e4aa29b458c3da910687e316f41c485c1071a0fc41198b8299d3174c2de83890b820e342ea85d70dba33a28a4c5bd0b6e3044259484d854621328a3c1ab035a0572525c3971495450e03690f49b9f371c1518dcea27f02cc8d481de8edb08043b6513da2de449a6d0c75d21ea144c3f68da1009d44ee0c98294a26f37fc1518e3ea26b0af432f8307052e447c43e91e90fca44c489a80131bfe38fc6c58d7516e544d628985c10b6e10942048e1d0a3a39fa638c39d00212d2e2f3839d23d129fe0d681af185e29fc07c8ad29497000c5254a93800e16bc0d581ad0b6e013c0ad854295130e6473f4a69835606bc5a58a8914d204345494b4b969631c40848b369697042c0838b4a9d7f13042648ebea25744ac73c51338992350a895ce8b07a2362a511cd39144527de017802d13ed28860d881ad141d02860d881ab14420282894c1b10356109c21680cb1af544862d781ab035a16dc0ae815b06361502755c39b07323aaa88dc2411c3a37546ff8e8500c60a8c1cd8be2a23313043ae4e958b8216dc20d4e639ba2385c7318e951cdd38f610582051c7944562d785c10bbe111a889c4410195443e2898307009d203e8ab910b0016203a886c7290c7109b617f826c8b7716ec1d451098dbe125c283848e9baf07e413d81fa84bf086c12f8dd6a20b1c7c61190f30e45440e2818509091d27fe0df81c30d1513f627e856d009127f64ff862113f92ec61788bb0a203093c11c4225849208940e950ff8bce37b287dc5390e1143ce25390ce85eb0bd48d950eb830e247a51fc2f1147d35466a8875c9c9b126c72650d599f61ca486a49038bbe174a462c8c5120541d683a90eb0a3a147c85550eba16614848515075a056408c28d9020a01f41d480b90110a36403a83ad0750a42147c8324d419a82111a669c24f16fe334c20f50618e8a4182874c4631b71439e2b284030a8d4356378876310f50bae86a82eaa1cb4204842849b1fa9436e0218d5b20f943562a28565080d32160648c85019907ce01081f2830315d40c050d1849e073a867c65509210b9e14987e721c60b9a849c50b0db141c62e684090922124c2b5906189fa16b2103c2070375404e0fe88a299c30f746708614a007147c6a74e5d80ba3972522d1a714891b2e3658082a00333c47eec57308493f6e2ef85e320ed06d62ee81b4950f2a1c04149098bca24226bbc65b1aed1e1e1cd87868ec300743b04fab873232ea7b5c3990b8935166a28aa69e5f0e5c87a4a498bc22922398c3990e611d761cd875c8b3b196c2ce4151873e054278ec39f237937b600e8dec9c47177c7114cab9956409a509c01f1425) (ReplayFast.packedGroup 6 0x1d221d3c1b103561d2c6ea842d00ca0e9a221c1b103561d2c6ea842d00ca06b42f3802523ea12d451e8e8501e6135c8a3815b1d26144c18390d481430acc73f81b103561d2c6ea80651d2e0fc454485af071216dc1bd80a10bce009459e82bd05b2110c89085411d0a013c28d8307101e3a72221c06501e6135c8a391f50a26109c88840a1836206ac3a58dd5056639fc0328e9707e22a242d785c1088639e421580a11d0a03cc1d3c3a7228d02862d785b708e6146c2a080a085670fc420484070a76144c03684271d0a0e6c1598dd509ca095412b8e550a8e446473c4547847e0c1c59e82bd193d13962048513080e109c1f8853b1d0a0acc1c6837b09ca395413482c90f1208fa272c40707e2102429d851300da109c74282b31baa0e6c2a384e5036206b43dd874f1b5e362c52291068a8f101c1f884090a76144c2138e8507360e7c1668e930a8e2c342108e8a8a8f3a1474782e91bfd1396742839b226e2e42159cd0505650fc62d781b103560e0c2db837b063a013c2898547080e08fc21382551c3a3a5c1878aff1baa1d2c8fd8e5487d30e0c1c687c485671d2473c429d884a101a114c05d22a5076e2138c06832b03cc29d914682eb06541b7806b071a0dec8a581750bbe06541e2800b073a076c32d9149091d076e18d8307071216f40ba839d0bbe30440ed86dd032a0f1400286cf06de01ac0d881ad070616dc1c682b50452172437f861b04561eec5bc888919a610247558d931cc508a61ce85df0d9e0dbc67441db832a0dbc1bd8175073a01ac1c68c0f056609a411d8b4f223638fa0cac175073a177c6088389070616dc1bd84b509ca17243928195057a0b6426b86b50e062d04183851303b506560ba806b032a0a7434783e904520c1c18d83f11ba908a6035822887e339547288e1c853b01ac0ba839d0bbe065460884e50b92175c2de85af0b82137c1f88445053917ee70e8d4f1ba90a762e085b708362a242ef81ad07060e341b983c3000a0a741298e55047a0c1c5c28e9287e316bc2db837b0a7209c639e8ca8832b0e742ef84e5182216f42d785c10b6e0dec3018445032a1cf426f8539168106562d785c10c060094222872d0bbe07ec12a84270d1e0fa46ea87591c3905d60ba860300d616bc2e0844502ea0dbc1bd8389032a0b641ce80250e5a09c40088db306dd09c61bd838905b201ac65884d70e5a1ad415e839d0bce139425a806b07120e0c1c6837b04e2384c68a8da100da222402791350bf509c634783e883b7447c7424195871205d401285e703f20e342d785c10c0601ac222827107e208d4396888903b606521f8c5e7004a1d3c1f844e58b7a16bc8de84e487e30e241c68235073a17042db83f10392070c008842505722e621f8c39d237a3c5c73241db804a179c0fc81fd03f60954301842706de1d3c16683e903b637521f4c39b1d0a135c7494271871206c40d6838d0f7632b411a41958b5e17040ba860300d60094222872d0bce07ec12a838d23c6109c1b784b5073a16f41c481b1035a06bc0ca87bb0e9e21f444486e104e20fa41f881191b8d0fc64748b9287d30fa40d881871c5e36a406a8a2b144a17b451643e9836206ac0d78a0b14ca00ac59b42719af629446c14195804a179c0fc81fd03f609543018427071206b41c68235195a22246b981951b96368c6e38dcf02ce2b4a0cac19503b71d6487a8df11ada38520cad13712dd05d60d881af02ea01640ca81db1b0e36646c28c6f1afd076e0ca817504e2076a159c5e30b5e170426b83bf078a11140058aa684e305d41c4837b05aa29cc72a81b103560b241f88b171436028c5c341db94e601ac1c481b106f606bc6e882d505922e0c50d802b14ed06560ba806b036206b43dd81af00b206c40d78d8b1baa3a2c72a8daf1bfe0354102811913e905d61c481b1071a06bc119822d003e0054029406b871206c40d5838d035e1d2c035801b1a0e05d40ca81db075e28520cac17500d6006c0d881ab0e960e240d685c10b6e0e3413881951632219411682b90f7610920cac389036206ac3a58d05035e01ac5448271074205d400d80c904aa341c213838d056628bc428822d00b20eb4641806d1b6a0652159ca8907420e240d8838d035e001c0288dff1caa08b4164887d1b023a3a138c1b1035601ac00d80c904aa1d2c0d781db1a0a2a2472a8271000e31ac0284271836206ac3a58d051caa0e7400d80c904aa004416487891525076e0ba806b003606c40d5874b0b7a0e242e0838d035e0fa20bac2b300d6006c0ba886504e216f42d7865b03b61cbc2ee800709c62a9a397c1b1035e014c1be805083b701ac00d817510ca09c40d881af05723c5c67681db10a10ace0ba806b0036219439680f505651cb618d853f009d0ace0d881ab0e9639540ba806b04e22144517838d0706094c1904175836206ac035874b0b7a0e241c185b706f606bc1ce83e51786177c02c8c1103fa0b5415984b31caa3a3c0ba8df50592110615288a282eb0a9c1648a7e80d706c40d5874b00d6008c68280c904aa05d472a84410592078c2ced0d70a3b0e648a244e59e2e137a220c2c9073a177c6088eb303c61f6488e8b651c0d05d60d881ab00d634143a581751cbe0e6487b806d00ce013c18d8e1682eb06c40d5874b088201ac0118d050192032c213817514e60e241c6823307e3)) (q (ReplayFast.packedGroup 6 0xf2058c0b1092528a62e4853b0b821242512c5390921288625084c9101a20cc5dc488984fa316a1b6c36d1111287614482f300791cee39d873d04d219c41f4c01d07d1286e0028096942b16e4280836f088d1cde12b872912be261c1b58736941b162c22249af863a0d7411d471f935e1c7a505c0670a4212ea504c3010079281e69f8b4e866b0cd4501c3190079193e14486110c9d280633986e093f7019425d49f5874a10c24d7c34316e124261af819e9113166c0cd48838ad6119c0244869802601fc1a0809090cf219c4348a7b021a29da434c10702122e22433cb1b14c2042c58b48658d462f9a06ec45b01b9218632c84d509252156199835d007920be88e914f0ec60a548b286670ddd1f763218c490c5a20d443447c586c600e2155c0830a7e0c6c15547bb89de00f418b81ac8f6f017c614414f829e3492230c50b08c201223d8c4d923e91e2623d868a8e9f142c1e2472f854e3f2a396cd3720ad037613b80dc882b162c20a47118bce0e1468c858b00911bfe5f6818723551bd602185d28d6b078c309d193022917ee3f3882f16f505a632181692289087e10d821f007915d62ba834523dd01062478acd092500e6020803889fb010427e45c1808241822d6c0410b5916f602090708b6f010451f45b5808235022d7c0411da1152e0208eca89e7010460f44ad80822f92221c04119950fa60208908874f01046bb438d808235ba1c4c0411aad0e0e0208d4486f701046974331808216d212ec0410c2507160208ab88363010456041af80820cc20d6c041184106ae020825c832b010452141758082305a0acc04117ad054e020854a829301045ed4141808213ca09dc041038904d60208158819701040a4408180820202024c041009100f6020803c816301042e391f50b16346424789af0de9028607687dd0959026e2f186b8812b43d43f68d248117135c695407d872e13241668e1280e7196c245406f8ba60ef4008406d89ae0e12035c02b0161013e08c916d0f3203fa020c07300de010470e81951d0a06ac0d6806d0a260574005804f0b7a16bc0d8806b1b5e01746ea8d0501921d2c73c84dd046e39542608b571a9901ae0208e1d035606b4036851302ba001c02783070362023c3dd82411c7e44dc40f404180da144c0d581ad070616dc031813b026a37540208ac700d61c8c74b86e5158901be74a806e80e701bc74a8073084e054c03640738b6e1704037842500e639fc87b839f035617041c6839b1c963a1468281951baa38740c38443125e193449c86431d16445403e8aaf002637fc08c8d8a80fb06ac2e0838d0c9a24e43218e8b1c9601b4289804f0b5e0dec11b892304ae18cc72a893f004a07dc39d86fb06fa05d2039c06f0b8216dc1fa841a80db01bc74a807d1baa01ac036804f012a3a140ca838306f60c72036c07d1baa341472580731b5e01bc0d881ab035a01b42018cb50eaa032c683825521ae00846c58e5503be1eec1008e3e80fb01cc6d7807d01162abc04a8e85032a38740c3806f0b5e06c40d583830b6e0dec04d89351196100c29c892f1d2e1c8c052893d124608dc49486e70e7624fa04dc07d012a3a140ca8e1d013217ec183804f0a720c3c74b408b812a3a1403e81951c3a01cc6d7806f0132022c0098dff1b1604642218acb0bf501f662b8e7e80e70254742807d1cf216dc2e0806f00d210740ca8e1d1a0a37540c381ab035a01cc1d3890080e716dc2e0806f00d210740ca8e1d1a0a01cc6ea407d812a3a142db85c100de01a420e839700fa0254742819507060dec11e8307063a01ac2fd407d8b6e17040378069083a065470e805f072e1d443be840d04820e9c03e40958b8216dc037841b012a11cc04d81ad03562afc0d78a6f0b7a16dc6ff84ab01f22d8204dc1af0362025423985bd035a16dc6ff84ab013627ec50380f9148d026e0508dd5012a013c183809b073645b488e8d5081430254027830708e616f42d781ab035e341473c84dd09822a6c5b18107223d02560368075873643da037c0a100de35ac70e80751baa102415c84070a263a14213839b028101ce031807280eb01bc0508d05080e102415c8e79084e144c3a48e8480e70e9c039406f9cfe2a2405080951b5e0184037838900ea0c6c00780f3009e3a146ff851300061d7441b84c3098245947498e790936195c2f18e8f07d2174a1c4c0a100d6375404a8daf035606b470e818707122adc1d3c1671bfd0e26050806b1baa38740c38e7f012a36bc0308a890eaa1e140398071085a02c2039d16d0f6e01ca037c0951b5e01bc050806b0a2a37540c38e1c812b02841c481b1035606b40d78a21012a0e9c00b801300d601d46ff8cfd226e362c6ea8e1d0a8f04640c38a62874f06c40d68090828333e46a74075835606b4388912080df01bc1d34073830e0504887814280df06c40d581ad00e62adc0378a0c80e706c40d581ad00ea01cc50043ff8a360ffa272c5211a9d110e0d581af1c96238468281871ba90fc6261875c874f06c40d581ad16422aac0388a088567061c394893e8287061c0a1910681430fc41598a891cfe028472a83a708860c1c6c944438b5e06ac0d685b7009e37040ad43a7835606b4036806102ba28846d740a19d2e0acc73f83f1151216bc0d881ab0b821d2c6ea80a104aa111421684431cf20e9c0798e850a36) (q (ReplayFast.packedGroup 6 0x29e6152849b147635e433682410e1a14547834a558baa175c2e3800f0016001c7f58f030546213451d87950482091453c823b047a3d4c513cb8f04b647c455a432d8e623352148c1270baa175c82b82911dea416c7e5872d054e1e52180c5c7001609aa148c5d50bae416c02190530d9e12d44f98fca836f45b43cc8d7880ff002c003807f01c20d5c722832c824f06dc0938307047e010c84d85c9073234c485280f314fa409459c8bf5061e43ec85c41b7824e0c1c11e8043213617242e382911f3e0c048128fe9196206dc3e787cd21ea4474032805d052642947a882bd059a29f421c8c650a9642dc60284d10d8506de12081bd20b2093c7a8805d1722367c8418241057a0a3c53181fd038606dc82c430185222c3c7cf42919012420c7f482c91962330a093c0432136049c85680f3204a3fa4658830121060b2414887e70fda435c6668f9f1ab64294500c39914a90c0609390ad01e64094021909b0b92171c0058b8f02823e7c12a8ca1216e01b426b84271672346457f90a5141a1114290848b0b52165c50090b8824f0c04841812710123e7a093c127214a0e6c0328fe919623962180c39b1c59049e7f480432136356c7cf8a7d084e17242e38127204a2b1485b8cb1052a1f9c86b8ccd2106289c0a08c650602324a65ac06521e932c615382a3216a176482c4ca18086426c2e3800b158a409469282cd04ea1f9a562c0f31a623282513c043213629f482c8b391a62289a180c25504b608dc6588a63062e0c045624cb185a20b4c18b8315204a42e4656c51f15fd327e16981ae992708f40d681c305a2298a635d0ad1bb23e72632cd6b0a7e0c6c28a87090716355253ec5c700160f0c2e3800b23ea46940ca8406943f3f9485382a30bb241522cac00b23ea16545744a19a34a2c442d1816e93ef175c2ef86159d521852014ca1913ee287c0148a7c98b726bc11e46d18a4a012205bc6d114de1afc1b380b6874b0e9427583d4834b06942ad87649853044c8c981e28ac7158c63d87109843086466c414380c6050a60fc39b1a25030e29e80c293970e5c4e546ff80c61bfa50ac50b142927d62bf89f489cb0e642724c178736400a1fec39707f9303e1cd8e20836b17540da4711804a1c42537c65114dd1a162ea86848e77165c39d4a258cb628925f3c01521fd1bd600786f497cb0d6c6a34225802a08925edc0151bd92f662ea8e228df31754706433986721be2544c659151128a60798a289107141444147218ace1c8252dc5e114b5166e2cd8e6a86af007c6944285850a0d5a5c5c5d717152f5e35f85930d7511be237804d1d1118be3178a429787007c00a8ec897830b348434bbf873645425dac00b000e41fc82a84f321492e2e2f08b8a8827002c0038fe909e63f2a1ffc39b082601841ff427d84fa2f625d9c55719260f4a2a0c5650b16100c2a080f321cd0c1601d83049757117c223831189a20122182c22f060905fe188817e97330dac1ae870282af163c1af815703392e4e2c98de8971314d48d24b8797fa1cf25c1c2cd1d692dee2b2858900912de656f8f0104063be25b9c58b0a5610cc0244b718bc6135c1df47f58fea0a5244fc2a5048a227c8934b6398ca2cc2169c2d305a200f25b0c0131d891bfe12b86fe96af008c2f18d7096ab14e42024acf959e0a9c1528f2484eb018c13a4b398bc60e7c32c84d70ba60e0c6648b370a4a374a59bc4d7087210cc2f1804908c2141c1e2800b14d12cb62348ce68ea7459c3218752964319642494b1b803603846424b1985fe048258bc37f04a20c5a521c0250bce07da2fac6c50be9030e1d08a4306362d3c0088163018622e61b488b895bf3bd482c820520851ce61cb90528ce719cc39c4ad39c523f42567cb551e811be637c8c2289bb16ac2dc84dc959b01848924acb85122cca563c39b22cd280632b91d50d861c0417b8a00913b227421040b18b9202c2562c6bf0d760d8471d4abf866600942f389f91bae2afa554caa917552b0602f914c957f324401e47898caa1be43c4416b82d616da04bc007011e2a0404b44f58b8e1734344411f89ea047a3d8c5e30f612ae621a8406956f166406388b68ee71dcc01847978a7612320d3c1a7035232fc01987750f2d2abe2b580488f8b11943e24aab8ee61e7a44cc7a9113107be0fc81d503ee07bc0e94a9ba3922cb2133c02104cd0b9e16682e69527179410a82d103e92a4616786b4951b10b42104a8b8b1e36aa442c05d01aa22143aa4a89800e00142f184d714ff124c2478a7ba3ea34642c5856318f60122453c65909ae229a53cd0e504021cb239dc46518021f1413e836b0e7516de19985b694ef142c36e461b8bbe186c6fd861694e71b442ea86510bba33241d681b48d0b1b443288e0d0ada1a12481c39d120529be2ee8e0294db0a8c3f1479585261e546bc4a41894229046924a698cb212442478525099e0122532c16302ba0cdc5da47c5818222f20f8c6c71bb507be0f781f10f89298e2f38cd894af172c52b4a61850e03a252bc23d0476075c5d9827b10a929461658c988d830f443608a8e94972a4401a4a478a2a357c5a740ed850e03b2522d0e90c3d24260ae890902c1290e6b4853d0a2a0c6c1a78160945717245a7831b1d210c5e11e823b062e0c4c5154a3f88523a947b54a2d8a7e2efa514c5c90a7628a42494a2b84b6) (ReplayFast.packedGroup 6 0x3f8c2e485c7001608a47f3806d09ae34646f18b39141a31dc222848b0b52165c2598677013508a61cd80431fc607747ea80d90282378c12a8f650842109c2168a7d1fc907760ee8fc101e63f9c0f5c2c907360fb20eec00b00863f8c2e381891fda04ac6d991f503ba3f9c1648b391fca0e6433f8faa83bb06247f680431fc604ac6d9839b0016010c7f185c723ea109c0c48fed0b92451413590d710ee3f946ad8f6521ba095c15e8b58831306247ea82cb1a9a090406c85eb0d1e0b6c0218fe30b8e002c7618fcb0492318c321898107d9062634785c903ba3f040798fe7059a0e6c2618e111fde0c6c3658fe51ed6455c0c4914483bb04ac0218fe31bc63d940a0825504c21a3c2e3800b059a09d407a87e71a4a0c1c1878fef1a9214747f24189911e21620a6c39b0601046e3d68faa81b3049c2ea85d70086171c00580d901e600ec0a6811b213a0a9480f8fe303120af4164907d122a07e48ed8b8f1df62c641308f99032e151a0c4c0430baa427480f8fe3054a171c0038bd51142228c3f387ed048209140fe91c9047a08ec7a5835d03123bec0ee8055168a03841f3812506fe2b5a0eed01f1f32065c0c38063124a43d20c4c201023241f40878b8f023b061c7cc411b824e03640a680f30baa17242e3800f0236181c1be83e5023a062425a84d709a60eb40f58a7d054a2f5445487e7048247240ee8ef11dfa0e64033823d1c26367c1e68ee316223be20eece5b1f823f941cc80671721062606c8127029a046c1f285c70b92181c007837d023a0f8409185d70baa00ec0c48f031fd60a8c08c829311ce44b20c4c1890016171c8fa80d9024e053408d83e50b92181c007837d023a0f8409185d70baa00ec07982a5115209040ee82db118a16641e6823c83bb171c2e480d9024e046c303800f06fa04740a68bd507ca22a412087e70312002c8fa80f3000e298c521825506c61f1416c837f15ae091479b8275171e3c620c4c00b0b8e47d406c8127029a046c1f285c90c0e003c1be811d07c2048c1ee85d70baa00ec07986bf0d720d9c2cb818915320e0c40484448313175416a837f031207747818feb0232080453a41dd854a001c45488a3048209141008edb15ae1f1411d41898baa001c84288a90482091411d8f430f8a2b5a08ec2bd05920b345319195210d046e09380d9029a175c2ea803b01e6171c00583c5078612d426684d7084e077409181eb054a046c15e82cd03d2476c8148fed1e0a095408c88e7171e1d647d1411b824e03640a685d50b8e002c1e284b509ae07740f582a508fa121426683c30bae00ec079847317aa1f9c8e482291dd63f047008dfd0226045445488a302360474017818904de090c8f08c41187e20e42a7849e84532f543f291310fce47240038a3b0482396c60d823b1db61f14049837b011e117c12341eb9e0642ec7f58119059a0a8c43c41dd81b2171c00583c508fa121426b8127029a175c2ea803b08e6206416d81e91536009c02182a5185e30cc61581dd09e2153c24f883d07b107a61648bc083bb171c00583c5096a2f5453c884c829b175c2ea803b01e6010c2e3800b000e414c82d900b1f960a9c0ee904305922d943f387ed2392435c0f483c5096a135c0a6811320ba3bd408b89d71a5907a63cd8fcb07c20f9477a81230232239c087854301fd07762ea85d720b63f2c15380f32016010c829803b0b92171c007800b1032229477a81230232239c0a691f5078a109c1be8a6314860af412a8b910eb2019c0ddcf831ab641520a6c119096a135c82e82cd10e22d9206cc1270baa175c0a682c901b2416c82181bb054e104a0ddc0d9024e175c0a6800b0592410c0219053059a41745d685d510323bd40ee905b0826126c01d813f895e22fa06cc1dd029a0b2415e81270baa010c06c891520fa421436782a5096a393c872847481b307741cd814d059a0b2415e8127008617242e3800b03d604fc84f907d03d207e48ed8dd7171e036430482611f32017435d8bd7007a3d2c3388848827f0a941cd85c90b8e002c09f8ef91e0a298c8ed8dd7171e07a430482611dc61aec5eb803d109219c451982291db504fe15285d50bae002c09f9087175a00ec2578fd521ca22fa09fc7ad106e0e6c2e485c70016298c8ed8dd7171e07f4304860b044209840dd8603078a00f43e787cd096a22e487a911d08f20a54289813f060e08f41a0834302be1c1c4c8902883d70af409385d5008617242e3800b213a3c0c84290bb14c6476c6eb8b8f175a07a4304860b0c0a09847d091b30d76180c01e8a990e76109c3388a3318d20d0c44280d516d2041c4fe41dd829a0b3416482bd024e17542eb80430b92171c0059099215e415c84090b1054a298c8ed86090c16095435d86031c321c9c21388810c7d053609385d50086171c00580070522289c84c90af054a2f543f387e52262077477f88a90376090412282011e9e420411d823d171e096c12a8f9d156a09d40a6902283bb17548578bd50fca44c43f390d72392010c84c88190d9e420425a8113022e2acc0fe81eb0dee0772513c291024e289c52a8a9b8baa010c84e8feb0d9e0a8c42684b5052629e60fe87e715362aca52ad15f17a9289e093829101ea171c007800b000e29541528bd50fda1f943cd9131104629e477588a9037609041228201047608f47948a271fa9)))) (q (q (ReplayFast.packedGroup 6 0x177c021905702a203cc347800b001e174c24484870caa469436783c508720f8439a812320163f2c82f8ef520b60c3c394811911fe448a180c2871fb6415c021800f0ba6196482e4287850e002c82c900b0bbe05247e585df08e6010c005843b086610e4180905d1e3a2eb4705905f0092416c69b803b095e14b4153870d189a1fd462986eb060e0d2c6aa8c548603130c16689f320b637bc82f82e99772225c44787a705ab17ec0894287850e416c82c85df1bde417c28f82d5084e10ec7c18e0b20ba0c3c86a825504ae050482142d58bbe002c0a442878e5e0a1c2ef9058850f2b8c021860f20be3c744ef905c84d7126c135426f873617242e382a70936360433a8c18837706ec090419783f207ec0fe8255032d09ae1cd8b08806f38f401b4243850e3212114c5c3033216648fa41bb85fe32520cbc421133a279a0a6c6430297061c49c41278732019487b411b8bfa304c1e14111857a404a06cc8410995026e0c3861280ff130c16681148087036403f826b0296044404d811b00c6010c0cb81871b361f1c84282550bb208fc11d9043060e0904675411b808604440cb811b00fe06ec13541118296046c03f826b0136044400080631976049c07987bd190d049e3de8caa8223026c06c80430b8e002c09381b30546044470c8881029a09540fb837d03f505362f585c70016190c8ef8427078617f40a641278086052c08d807f04d6321c0798cab030e090c021814b00fe09ac213842d14fa0a12088c5c7001643d45f187cf0fda090407381fd0d41010e0a5811b00fe09ac02185c70016426484e80f30baa176480f809b024e414c0318c6f0c860a8c83e811121ee05366b98970829701fc13580430296053483e809b054e333416488b4829b052c0cb811b00fe09ac0a681bb81b2366c84081b781e640620a6c14b029a01fc135812b00c606dc12a8257047608fc821824f152a3d0c04d91b102ce061c48090f6836f01fc13580630296065c6ec80d8832f046c03f826b0b8e002c213842d23ea29f425a907f2146095c07984d7204207a40c386b4829703642f5809b054e06dc32f807f04d6010c2e3800b0bb6052c80f81870c862d7c0888261032e12dc59a414b836e01fc0a5826b01b2109c04d82a70cbe17ac2ed81bb045210cc32480d90b8e002c32181eb0842259c4b88d27039a324442a823c845340840c38063048506ee2e3800b07323eac66187ef057a0a540fc83070375052e11480d90bd6026c15381b70cbe01fc13585c700160f0c8fa8a7d00da0f242fe84b50b86424c16a83991986451415e814b03f640a412a826e85ab408485481870c861b1c5b7422981ea06de0a6811b00fe09ac021800b01e6036404d909920ae07ac0db8a7d2146071e1cc8a8c836f190c15385eb0b8e109c21091df0732220485187ef08662d9432482bd12e2071c0fc414d81b2197c0d985eb0bb5046e0db80d9029a026c08d809b036e03640a6839b00fe09ac2e3800b0c86459c65d90df22621fbc87082290c7a109c2168a7d143e1f7c142c2d520a909be415800b084209d421382bd078607e41e48c66845306dc0a681eb84aa050203ac06300e906de04d839b036e07ac84285d9100107ae1cd807f04d632ec8c08ccc836f0e6c6c085c90b8e0af424d82a707360ba465d8e470b42144c3f7884b096a0a54336866b060e1c2c37486c50d2a2faa0a6c043029a427404d82a70b8e002c0f5907d036e1f443f78b65052a2e7415e830720a607e40ddc1c3047906de1cd8cba829b0e6c02185d920a6459c7239131223a0f6203fc80900fd046e24d822880ff06ec1cc807f060243da03fc26f0236410c2ec908508e6026c87282a700fe3be46bc879922b901fe00581bb04de010c83e811b2086175c093814d2032026c23985d9095e439484282a70fee421c0db83f5000e0d5c03f80e10656070c0e6828500a22e0462783030bde31420dbc5d70bb20e641fa85c71e86107c6778061188a06dc69381c71df2318c5d283571a022ac42f78d02829b09bc0dd8043029a41f21eccb9d01350df615e81fd1099046e04d82a302350c0613781bb0086019c18080f3203e378c80c4301a132378c840426f84de06ea08dc11b03750a4643180e684fb1f447d541bb81360a446ad809904fa06ec2ec90a7054e202483f8301223a0b245b243018bae049c32185c70016391c1648d4d04920734631897084fb09f414842d58bb2429a148c043212e0a4482980430bae426c2ec909d01360a9c16a880921b60b243218d4d04920734325897085ab202434090da8523010c04d80d918de202483e427d9ab60364637880920fd09ae06c827d04d63e6a13ec6430732437c870883500863e642e485c7001609bc7c6814104aa18f40b484270e4e0f0c1e489e703fa07e415e8add060e08f4120862b0e161b9c3818fa484d717ac0218f9914fa10cc13584270c923e0c2ec8fa10c8609f40a082550c7a1084440839b0fde3e7459c809b17763e8a13ec0431f3229f47c682c90d020e6c4c08f9d16720b6a137c3990d0109ae6ad80d9013631bc7c682a314fa109c2e3814104aa386444091de848f08ec13e8ad6848735f40a042298736171c00591670b42202c25a83c523ea0f24213889d189107761cc8e4119750626033845c815f034c05740ef93d616cc077409b83ba3f540c48fed0086) (q (ReplayFast.packedGroup 6 0xa7411984d70e4e0e5425a836706d62cf48f4865f07320a14854907f04062042119c4d70b260e641db83b30bce177c39e859b06ee0de41b584970c9642941cc83970c86267c49c896713c226e427b85850be6112c0568949086208cc4148027102e0f5214ec6b504b3025c2c982591ad6020c29f860b076e0a74687831b1456230c5d5460b84b214fc2e08d690aeb0e6c1cb909884b30a740218331053a17542e380970cbe0e6c1cb8c5d2132343c6398c250c8609641c485b90a06192447c8981020e24e212cc39b0cbe0a7462e83972132190c2e38d0f1f3a025c6129023190e17547a78245030e24e412c8920853b0e5432985d3012e052e3588593170d025e329839702960a7404b8539066210243808709008603cc23e91a5083215d40a885ad076e1404281837d1fc6427c34482cd17ca23a44be80f91209025e0a58653012e182c6b4853d0cf61c02305c0970baa17641cc83592042182c012801f004608bc3fa85c321d63e6a305c3992042197c04b8285198a010c0a5835909ae42a414e84b5059a182c7cd8b611dfa082c307c84d1fc9182e0c381150f3e1e948e491310fb21f9c616907f0c1e3f9204bc39902960d6426b90a9099a0a7425a8fe5012e0b341798d23004a007c09182db1dfa174608c88e8812f182c04b839902960d6426b90a90ca612d45c185d10e01182e1cc90211fca0d6400f80231dfa2c4c2e18f9b05bb04640c388e0812f15d438c83991fca052c1ac84d721520a7425a8395059a0b74120809700220bce1cc8013002e3bf482a8e5b05461e8216ec3991476379482a429d87320a740a5835909ae42a4329865f072a12d450490a505ba11ec1798703060e18bc142860b0d0e1b1416687f31a49182e1cc90a906b20a645f28abf0c1641fa317c47b0ca637743c442f382960a741cc835909ae0b741ca8a09214a42a47a684b50e160ce432182f30766179c3f58399215241fc16790a50c5621bc86b888f03c21a6c16d85f312ed0bce1cc83950ca6197c43e85d320aa09141668a1f11410b761ca835914120e647a686530e121c045ae8fe50e360e6485290a906b2190c18c831b20420b340b38905122e287431782da853b052c29c8409029614e432987010e322bd20a5c39b072e052c84c41818c6e259a0a5c6b50302134428084ff0b720e541cd8a090c92052c85890ad0c8627a44cf89e10d2617cc4c0894905e60a7430189b905ba18dc1b18966853b0bcc1cd8395141242b43218653076e21f42e986f700862af44b381eb045d052e2dc8395141219242d8839b053a10ec85684251f3a190c6b585c30296408a439cae901e235641bc8d20853b16e42d8829c83030e641cd81810b4e16ac2c890a30712101241bc64311f10606439865307320e541cd90a30712282438487031e9e42b429f852b0e36060402489fd0736408c3218469106e245a439c6530736281c20686b507123d3c4399081095a1c0438c85ac90e70e6c1ca8a09215a190c0008a2320ae21f42f183b72162020c8118a270c5a21cc3c090ef1fcd289e18382411aca08ea511c24504062972504c5df1821281e35a89fd880e2dcc20449e7a17e42f47d286c7030e24ea4efc407081210cc36849d783d642024ced027217a0acc7d049918e52261a4c4c1191fc925c639488de920f135c5c948d193122344038890691b323f437288fe9133044c44c869a91530e6c1cc90a30ebe028446c48a398da15943af489d966210bc75245638bce123c2b184928fbf177c68c87df078922162f2821109ae158c24745bd8a7616f2438c52d23491fd65bc8adf0fea082c84146ad8d5a2f72308c61115d921a62d4858907e60efa431d1a50da314bc368485b96f6469241bc1671fcd2006167880117d920461678d2d1003338c34e47f799e62e841c08ad6880b0124212858908091fd61008ade8bf308142fc47e58ad610923efc3e10091084e109821500791f3607088688e770d4c17b8a7707891cbe0f88ac314451bde13d90d28dd30a0450446bf8682023450384da8d7712fc42d4045808a14341f946b587360e6485146a7a112146c84046a18cce199455246818086172457e467f8e8a1414024467d80ce019478946778e5205a22b1c0250ac519d651c823e8cdb0e6465a466b8b8e1fc2309c2a71af1172e02185cb002a2c122a4c0430a91183e2e38a6c8c17080c1678c388c130e84586438f871e2f7c8fa46078046348a302c4bf138117ee12b8ccd2352226a2dfc4c10229152626b80b08a8f010c55e454380263b2228ec1e7077e008c2ef801f0ed208ca25bc46b16f512ce0428cce89430d0c69f42fb85f646ca121c37904850eae2ec8bca81570e5c1d586b5022a16fc3d280ab22d90eae1cb84a110220eac05680a921f112868c08549014e078a244c6c71a721a6223ac42909410a1e21e8048827304e482c85e1208504e6143813920a5104e0b38904827311d424483970826398409c8f82891341742ee905888eb46041cb8cba8827104c82b80f32015104e209900a885b0b2c33e4413a0b2177482e8287098617842ee8413208a3f3416585cd0d962f1483187a71772044c44785fa88271784653904282731324166800b179e012c8c587a70942045421381850272359406843d98d4e1a0a1bec4a5099e122a1a5ca1902de109c180c30714810a1e143830120b2) (ReplayFast.packedGroup 6 0x1da4116435984f6052468785d3003e09a40e18377045509b602381bf047a08fc035853d099a277c5f083950ebe16b48d285c10b860edc1c982f521e61dac13642f58086370a0dfc04700d614f426689df17c2134c12e8395079a0bfc17a837506f20d6c4d78253038607040df806f0b5a46942e083b71b8609b2037c483090a01ba17ac4cd13be134c03583cd05fe14f418e838106fe0cec17a8aa085ff1d7c25b8cfe85eb0b64035853d099a277c5f08269095a16b42e0826d050b010c243832684db14f474090f309ee2672035c4cd13be134c079853b0ebe16b42b98908809b14f474081fd072e12d4394881120fa0134183814e809b08fc0f282cd130d011e1ac83990d6a135c854806b0046011c1d982cd0c220eb429e90ab03fa12d47408729102226fc4c389e920fe18d40f2896c808f011c1cc86b506b2135c854806b09a6133429e90ab03fa12d41428e81086e0e3439484fd1d4e15ac4f489f10c4226b2023c3990d6a0d6426b90a90a7a42ac136806b03fa0e6c1cb84b505ea15342d980471d023a9c394881111fe26944e389e920fe13e432190a5044619141e98efd102a046441c849e808f1ad4035839906b2135c1ca84b507920ecc1d682ff1dfa013402386070b2a43b217fc39921520b340fe860a85eb0e641ac84d72152134c266853d215612d41c68049050a0f241ef862f1df903b624b893080d71ad40fe8399096a01ac1ac8f4d099a135c85480ed022e0bfc8d982cd02261e7c3d291310fb2191c6969055042e41fa076c06b05ea03b435a83590732135c854806b1e9a3e6c0fe857507720eb416686651dfa014c00a860f20a919961cc80d5131223222bac2f507321ad41ac84d7215201ac7a68f9b0a7a42ac7408ea70aea1ca44f480d50c863bf41b990a485eb0e6435a835909ae42a40358f4d1f3607f417a8efd14c217ce06a8575873242a429e90ab1d0225c217ac3990a7a42ac1ac84b507be0a1423282cd142600545269055111a44c4323428586b20e64301857520fd053647e802b1345026e0c3828480d71ad41cc839700d6135c84b406b80d60bd400986b503fa0e6425a835921523e6c00f809b20fe179c1e382230436170c81090a518c6053204dc3991a460b3c696809b20410bd61cc8efc80d719942f98359004e0e6425a90a9214a01ac0028017045e3f9413685e702320b34476889911d217b40f28acb11f101ae1cc85f3214a1ad41ac90a9004e07f41ca84b500d600941de822f20fe1c5c1d590a680d70e647cd86b506b242a433284cd1a46170c810818700d641fc16782db124d01ae4958027000212d430182cd084e249c08a82f50f4623848d3806a8ccb07f41cc84b5079218bc85445f387320e5c2f990968cc31c3408c88fc8be707f41cc84b5215217cc1e4862f859a182e7f28e5b15562c7a300c8970f4e396a2f9c3990a7a42ac35a90a909a6133401381fd096a3a0439489a5102241fc3018221088a46cc23288ff0056237a2f7c6432219161639489e88aeb1ca4408453d812e068435a452b8a5627844d085f1129514ae29589430bda2522295c5f30bde267a17ec187124d052e1cc814f2151025e0a584d70cb60bf42d98527095215b409d80431206025a254c70717261c0204bc1a1012e317c3248258892f24ec330893c85fb052c26984d70cb6068404b8399062211ec17e8c730e7a1bcc1bb8865214e42a4166857485fb025c32d814b09a6135c188847b0a7a144c26681a1096a125c32d8703060e0e64853902121520c6429582fd0952179c0128b67059a098c3d98f9a89530e64854907f059e0b6c25442fd87320bf417885848a570e6485490a70cb61c0c36e852b17ca161655f907f059e15d64c189850cc225f2295c39921520b6427bc2cd095326144be866712dd125e04b865b0296135c0d0839919461c941ba838106fe0b6424b8903214e42a42eb82cd20aa0a944b74497812e052c26b84cd0dba06843258259873242948538b29215106860a5809704b2068432d84d309ae14e4188cca91726323a14ec4d90621068612c814b0736025c85781a10106408c24b90b10bc63c7468784a90b863e740c3829d127624bc351893f0c6218dc49c892304fe180432544978736052c04b868f092e13dc6878c6d0bbe42b462f86431736278227bc4970d1e0e6c0d08083204609640a58f9d0b86061c49d85010712354c2024497873606840419023012e42bc12c814b0d8e42b42ef8d0f09523e7414ec1870b8624c43328661124a328c49e41a18736025c857814b04b2109c2c88433076e10ec1d680491f3a140428184d121620a7430a82a921020b3c37f81a120461c9c29f8b40855327dc6c7839b1dfe415c8578fe70552046401d88e68863095c840429d8736304c59490ac84b3169c2d882590cb6278a12cc14b0a560964380839b0e0e2e4c2f18361120e0c1c63985b10712228c04b90af1f3a3d3c8d282ab062a109c1dc9023113e17ec82b81af2101096629585710811052e0a585750cb6096429383590e0215c415c42598aea196c0a5809719520e5c1cc85750a72425a0a5c25909c20a7402183590296054214ec399072e0cc484b428582ce240212cc6b106b23c74021839b072e0cc484c4233888e2d5204bc25906b20a7412c8097072a08cc60882590732429404b829d09ae164c39e809704b2))) (q (ReplayFast.packedGroup 6 0xbfe0c081b10a7a0e6c15790b1053a21c455d42af899a216a0e5c53d073642cc8448bed09ae42fa0c0c39b0362037403580470a7a103422f846708d211ac301815506a20604859908909ae42fc0e5862d137221bc31b826da1ae2fb20e5c6310c8623544a28999217200b41b98f06830311a422f80dd0e4e01ac0c08155039618c431986e7131608dc4b1418188d2117c06e806b13ca25644dc86e7132608dc0c041b181ba1d04393806b0a7a0e6c1cb8e7721424264394872b213e135432c84cf04ba3d2c0ca81b10892117c233815506a2072c386870f03be427423d853b1d3e407c26d909b0c86267c4e2891709e2059c429415592b205544aa41df8dca077c4ea41cb845a27920d8c3970736426429e90a116f601242b88573054203cc7f1901f02ce244c372891a832b11a45968b7b0092255c2b886e512b50536295861f2135037606e853d0b26301206ec06b12ba037459689e881bb14f4035895d06a227c41cd839701ba428484c870d213a19540a68fe3071624742e089c7092203e402188ff06061a0a0a6c53d00d625741a889f1072e0374850870f0e1a0e6c84c8047129a100c0ca847b137e26944e3844d0be213c41e9883d09390376035895d008e253425a814d0806065425689bf134a17c406e80231a1e32e42f190b7210618d440040dd8be211341cb84b311be00b41eb881d0f26037405181cb127e09e4769414d8a7a01ac4ae835113e21d0c023894d07360e5c3af89dd0966154c46f81a908b646941d689a50b8200b42f889c707ae13c440a868d1072201c24e857d0e1a24fc78387ff00b101ae1cd814d048208ec62581b10a7a09b44248be1008e0e5412282af00d642cc82b87292162178c45d90af0e1a2794321822d215a0eb42eb861880d70534120823b189609b429e8be1047a133403583cd05fe0ccc8158fa5030e24e4311893c866705342668241047a09b403583cd05fe135c29e8be10476212462582af0e5240a47d18393030e100c49a82fb8dca24f2157c9f10c4627a20d8c53d029a09b4120823b109208f40d884d7099a09740358f571eaa3cdc1e6872905fe24fc0c38f1883630534136824104760e6c0238f4f082e10640d88db909fe1404295861f215905361cb839b2132053429d901f0a7a428418783bd0a7a0534120823d032a16241cb839b213214ec0238b7b04ba11a47a5824520a626bc1cb837f06660abc176909b0dc214aa0a6c3970a7a42841208047234a08f46788be10b8208ec2c88307077a09740248f4b18020914829814d000e010c0e9414d872e0e6c84c82a1219e172484e81d122ea1c3417d83eb1df6053446e43bd872e0e6c84c853d214212d4267909f06f71ca40a7428f99ce08ea116c9f10c6226ea0efc6e50c6226d20e5c6310459070e310895882ab14f4318863512ba3ac44a7414781aa236a03dc997130e0a3c4ba406f85463f8a026c0171d91011e023853d07360e5c026806f2132428432c807b20fa041e1cb839b213207f41648d4d03c209043ec8df3223a414c14b81c3061e07b480f80cf81e616f203dc07b084e01341cb839b00de4264267865909aa14f48508047072a17943a681ed05ea3e64514901f0b86061c18780cf08c633c460289390a2624fc3198afe819f01243a28a6880f70e5c037807b20fa01341cd9099099e1354023853d180a286420391a5180e3e642e186d1203e061c234837a80f70e5c03781fd008e14f4850804d0736426426a84cf00f63d2c203840d0cb246945f08c070a2611ec25b901f061e033c533909d020e171c1ec4107872e0e6c84c8659072a07b42ea88bb21361ce43218a22819f00041cb88ab1166435c3dc8e7503be051c7cc8255030a033a03dc25d080d01be026804703fa0e6c26b84d109b201bc03d825d020e4204203825d00920e6c000842708763e7412b8e75227e1f6c0698171113602d481181850a5a072c0bc8a0e820f011c02684d109b201ec12e840702820e6c02684d7008e10ec26884d900f6097403780490a7a42cc12a8da511720e6c21d8f9d084e10242a585130ace408c0c38aff127a1b9c49f407b808e0e6c0378ea7009a136426b85e303fa14f40008f4f00f642040a98d0f028202842138f9d04aa079445c81551dfe035446588cf0166041c3b9878282ab07f41cd8223042e42b482b91df02aa191a03dc39b1e9e42cc2f183951a1e3e740508e750fa644c4323905711761c7c857870d13ca237432180d5215a0f6c699406f8736011c02684d709b213442f181fd0b6610cc20381531a1e05240d8840d21023e7400f8f4f1cea3bfc3ed82c91a9a1e04120807a809b011c026806f072e427c219839b0a7a3a0485884d3099a277c035846908d60e4c0118ae8872740a47d185c3030e0dee497893f06b318c449c406f8a7a011c1cd8397009a427c74090b109a6133485f80490da2277c0358be11146170c8148fa3030e24d449e86e5127d013629e839b072e0134850806f21650aa60518a90809b01341448047037f31d463e8406809b011c0fe853d073612d4740804d037e1ca440889e92102190c2f390ad04da137c2dc84ff0a02140c5ec82a90c2909b62d385ab0b5216242c8837b080908b631a896c837f0134037c4d3099a011c1ca89df00d606fc11f823d04f609b424184ad096e100c1ac85c7077a177c0378ae90382) (q (ReplayFast.packedGroup 6 0x40648a5b01a6038483e8f4b02ce01e43c08bce81d70e5c1cd909901e62c2a06ec00700261f9424640bb91f223fc31988e4813705f404d402d880600b403580dd0dc610e407580bb0b62072c0efc5e30cb22cdc66441cb839616c40ef87df114a002c24685070a1208b20efc6e30e6a072c78090b70e520b344c382db06de143447f81191fd1072e37186cf07c60d5c85b836f0e6a1ca416681c585b6261a05dc0eb080600b406e86e3087610e422f806b009215c42b5848d091603cc32c865503321cd405d86cf1f3e409436c81c5216902ee0918125017606c408c8f64836304640d840bb9e0602ec782412591b223da075c02d0872100c22f806b0bd603ac092804907e615ac246848b001617341e2412581d6100c01680dd08be01ac09286e3087610e40ef81cb0a0e142411685e30cb23322116c6e30e6a0b6c0ca90871e0a3fb416485d0832b1ca40ca89d30d2a261a0e5c5b10bd61b8c246848b001603cc2e686590caa06641e2873505b6424c38e81cb133a1b1c0ca41df8b621b8c21d84390bce009450a85b5091a122c07986590caa066439a871d03961ca44ce86c713dd072e85d9029038b061c07641b19f820acc7f64125880600b406e840d0bd610e46098643036209540a0843b1f1a2ce416482db130103ae075825500d600b400f840301ba1b8c21d843908be103411d823f1542090425981c5009215ac246848b000e03cc2e6831d078a0ddc1e4812500a207f43ee41c5803e16c41f18425078a004c2e68d1100a503ae20180dd087210340d8402d81ba10e4201840d005a07ac07581b11a6103ae1cd843900d600b421d8f9d03d6009406e86e30806117c36787df1a6610642b880eb1e9d00b606e86e3087610e41cd840308be01ac206802d038a01247ce90811e9e15c412b81b1215a1b3c69980eb81d6035445488cd11ba212437288de805b037421d84390736100c0358f9d2102095c1cd845f081a06c485686cf07c234cc0e58ea718960fbc4668961005a25020e5c39b215a0f8427385b10dc60e5c5ec90af0e3a1c344ed896b13a2268c4f288490aee115c4f883d30e5206d606c881283631b8c21385eb23be190c609887513aa259c43688490c521b944f4419593de273c34b898282ab27bc4b4863313c1037e1ba836101bd037621d84390806117c213806b01ba05540ca81b11f4a06d484485e7004a229450a8c7b2172123424580f30cb21954815819913cd06d600085fb059240ac1dd8c7f01e63b3a0d8c5b100e6141428384a5070605442f1865b064e0b6c481864903622fd465441b192c225944b4895f12ce17b434a90b6832b16c421d8439080609540c0865b070601cc0a884a50bc608fc18c827083033e9412a8257028242220aac0dd08760e6c8598f9d02aa060412b89d6830316c40c084db0f550606213800108760e6c7ce81810e4e18fc43f8171016a061444087ef2302100c1ca831b02c6010c7f38ccd21022d2c63090af177642c20c0c403032a0c6c0c0419d873600943e54195880627ac0c0c705068a2fca0aac19500d6100c06e85b102aa0e6c859843b072a06045168043174635520c0c39b08763e748118c25030e100c0c08934832b01ac20180dd0b62055421d839b1f3a10e40d881950a16143c1e2800b003e24246998fe705ba408a0cac1b100d6100c06e85b102aa0e6c85991d5033a42c40c08195036906060c08900836301ac20180dd0b6205541cd90b3087610e40c281b108c247540ce90b1030206d6488891d0d2224620d8c3c5001624240cc419d93ba27241cd89d923aa1a44858418188760e6c7ce80dd09ce109c0358001030242041b781eb07c21f1c69841818aaa0e6c7438e830732000412b80b502e221fc31f863d0af6148c42286450ec9055621d839b1f3a42cc21c84270b9a179c2f190812162095c0aa87090302072c0da81b10d9606720d8c257000206c449f89330d2e0eea0dac30707363e748408257122206d448e41cb860e0e6c7ce908104ae27244ee81b58d2e31fa0d8c39b216606560988a37204506061ae835f06b6054a0aac59b0e7a2fd41b3815392462594086895e81bb10e41cd840308be01ac0e280490ae215cc2b580dd2166054c2e685e31bd5054e0e2839b00d6100c21c845f009215cc2b580dd1e9e10ec7ce90b30ae215341ca815306e20554811815f12121bec0acc0430ba505561cc839b030e24d44998901126215dc0b384e90a46127c41d884682a70e6c38087050b92195c3298307216242bc44f9057060e0e6c69287e721ae33348408141004a2f9c0ac8c3681bb10ec21c848d00e603cc7d28f571fde40ac0cc809a80d70e541cd853d036206040a983b70872100c21d85c100d642cc7d284d7099a42fc02485710ae60b3417a90f3121242f48158199030e03b416f892680d706c41cd818102a60edc21c840308760eb406e806b0e52055485884d1053a06542b881cb0dca1c344ea90af0c8606d485641cb92b627944ed86330dd625ac11b899482ab0e5426b84cd1f4601242b8857305ea43cc48490bb2052066438681871279054e0c0839b03620374393806b0a7a054c3208155039642cc39490b109a20d445bd81df0459072e0d88181055d054e06e806b02a618dc4aa8b2d1371054e035840d0c5a21bc86b81b101ba14f41cd82ff0e5242cc0e584d302a5) (ReplayFast.packedGroup 6 0x1232016c01b07320e541cb909716ae008c854802d096a134c20f82cd010a0044303847d00d62ba42b88a80810b0e641798fe480d70e641cb90970a7a42ac26684d3096a2d5c8548043090e03cc5c18fe515d6429c77e81230cc100b61cc801b072e425c5ab90a900460e148fa907f0bbe0b2c8528fe518de41546a6824f083d00ae1cb814c803700ac00d806b010a0adc603802d047e2a8418e835b02a601ac00d802b005a021460382b7047e2a8418e835b014626cc497810d12f5028e00d8085056e301c015823f15420c745fe823b165a18dc31a89e8805b00ac00d802d047d00ae01580bd0036021415b8c07072e428480f830f0146098c164907c814709541cb8c7f04c641f2016c5a3234900ae00d8085072e02f4603901f005a3e640d891a515160314035801b005a06c405e83971f320214603802b0f82469454580eb203e0adc850830f0a26119c1f5850d0b52095400081cb02160a5c3c587e91092312c0c680a3233e43544df80dd0ddd00ae00d8085005614bc8d2402b805a06c400d8085180e36ac015825d023900ae09b801b010a301c6d5802d036202f41cb8f991df6143c0b581cb00562664051892a8397238405188f0836311ac45e4137803602146038dab017a0e5c7cc802d026e22f4035801b010a02f41cb8f99180e36ac15b90a1203e0004075818712764694289830f0f160af434a8c050d7a427a0b5c0bd072e006c7cc8085180e031480f411d803602f41cb8f99005a3bec0428c07023a407a09bc02d072e02f477d801b010a301c80f846b082e04767a580d5018b061c46540bd805a006c0358085056e46942978849017a16e4233846908d6105c1df83c116e2177c01181cb0ed21b7c2958f011f3e3d4406a8136817b0214035801b234a14bc1c2802d180e1b4408e8b57018a008c2e385df078214344398ae905b602f40358de5028f1fd41178866823b0214035801b234a1b4415b852f109200b46038dab023a0efc1e08b710b9a177c3b4800b0396192488191090a56409478090b91f3e42dc0d881870e5229c208ec01b00d60e1404291a50a5e301c6d586d1056e21242b2802d04aa16bc285850d1112192408e8307047a2dfc3fa822f128e247c08488e2823b047463f8f8d210604c63218130823b0af435e81e8817b02f46d5402d804e006c0358085056e301c1cb802d04ca407c8508205089216ac2348849028e26cc4cc84eb0239051e1cc8147036a13ac1d28813104e21040b54265803e0f02102c01b00d6021415b8c07072e407c8508c4b10c60e641cb85a909ce212408e814708960f544098827108206d40b5c9f502d602640c387291b5624fa0dac9d30c6227320b5c39b072e15fc2654147934a18c44cf411d87360e5c4df89b3133226e439587290c8a06d41ea402d803602142338147072e00b436883e7023a190c84d414787c6218a08ecc4b08ce006c0428c07072a0e5c0a391a50da22a2c1f18939023a407a0a3c467180e46942b2852f084a2bac4284085803601ac1cd839721320e14840814707920814042825502d603143af85df1a621ebc77f80e107c633fc2c7825c82d7006c102839b072e42640428c4b028e01ac8d2816b003e1b3c1f191f51a6209741c485e30c8616348598585216105ae00d806b072e0e6c84c8385010a46947ce8205189609540a383c9210234cc44487af215a0f842d7854b0b1e05ac8118187125d05ae2c6858f026e05ac098408580364694042839b0036051c2338397213201ac1c2908104ca3e7412b8963119a028c491858f0b5e34c4324864312cd099601180cc810b0814042823a840b051c233801b173d051e1cd83972132006c035838521020f0400f80231a663e7412b820507360e5c84c801b00d60f040118f9d003e34cc1df85df1a6211a423584171e9e190c0a3420587360e5c84c838521020efc1e085df1a621924321820512ce25240e5c27b0a3905f62c788b682d718c4051893e826f235446d863111bd04c64dc89390146236a06ec0eb0262037446a41318e820e6c1cb81a9026226e44d8845b0ab213a48cc413181460d62075c8d71366028c49940dd8c62236a060c8430995026e19f8722805b469400dc01b087a16640168403084e01ac1ca839b072e42647cc86811fc6026c06480f3203e061c2fd80c120fa24a46f287390546249401d816b05c2249c166909e81370e5c1cd90990b4e026c064c493091a19544c7409b872e3f8c7a5839b213203cc04d901e80370e5c016806b08060e6c84c845f00363bec06480431fc603ac84f80dd059a01cc24a856b0f2a012415384a5213903ae1cb8efb1fc604641cd9099072a19642e98d170bba426c609883681bb0e5c8508efb1fc6046484f82cd0e6a1ca447f8c8d130d0326016839707364264201845f00d62a9c5908493091a428484f86550ad6427438e80490e1a141c4e889ed0d2a1a444c286ad13e1006e22f802d0036111a060c403126a00b41cb901f060e0c3c09b90a112022a546f286bf047901e6679828b0fed006e035845f080600b41cb839b21320374206839500360044079901f01d601e484d8c130c86275449c8131027a245c4c9857313d501e61cb839b213203cc80f804300f2030412a8397073642641ca874b04ca41f41648c7f060e0c3c85089731a9101e61cb839b213203cc80f8fe30036))))) (q (q (q (ReplayFast.packedGroup 6 0x1d0400d8131023a0424477411d824a0472098c10911e50496228845511a504760d183971766042447640f78e82006c1cb892d1266232c49589310b0206a422a8bb281db006c15c80550a5e021429284330da213340ef873510ae31b428980ed06de03dc015899712da0d7418e810b870209a207bc4cd06de029607b872921123e94052902a81ef3e8c81480a5210d03b639a84cd00560e541d783b107c2118428680b10c92174c32a819901da03dc4b2810911c903b649f8933125224ec0b6869101da42ea07bc0a302da08dc05d40a3931a0424475408580361024203810b010a08f419c80ba810b006c42b8397080e102407b901f0146428428984270056090404285d50bb20c3c84d873921fa41f44048aff1f3102161cb801b080e102407b8857203e028c850810b0a5e144c213802b180a021423d830f21aa427c537909b0c86259c08ac2371325021607b865503da006c42b8397080e1024292901f014642842898427005602141878db715fe21ec7cc80c50da633ec84f410b88c643a414740f78036101c08590e901ee08ea085c0a30e3e03dc05dc01b0176042c31186271351042e00d89ab0c4a2792083c30f052903de051871f0036215c01583972142407c84e870d12d608dc1878994818b10d414340bb8036256c0e189528057031412a801b00020e6c1cb8407081208fc11d8513060e03dc085868f022a39dc73d90990146215c850901f023a2ae436884e7099e0494673802b13a626b4378893f13d222cc2c184530f72132c0a288410abe1d92015c115072e03141cd909901464284319801b080e102412a823f0216215c08e812515721b44267874d20fa196407b89cd1272041c08480bb0a1a143c01541258b160f3208ec115072e031400d839b2132215c80f840904aa08fc07b84070b16055c7cc844708c6061c49f863312710456085801b018a101c12a839b028231b459c81248217031412a801b0736042c0a08c6d022a04743948181057204962188f9c823b006c062840708660954204823f01ee08ec4d6833919ce27c431089e8822b3e8c12b90868217031412a801b081208fc07b83070a26101c213839b072e426484f80a321421ca437888ab10ee18e400d89ad067218844f840dd899a277a062c25507320e6c1cb90972146031425a853d008e134c26b90ab0e6a290c854872920fe0b3c12b89870d3a3e6c44b889100461e9c8708115030a034421383ad076e17bc31c90a50c82187c30c85d50e7503161cc839b21460e5c84b8255072a0314521907f04ae3e6c01180b101ba03ae2f18cda81bb0e6412a8397212e0314521907f04ae3e6c01180dd0b36034421f80ea81bb0e648548397212e0e6c8518255018a290c83f82571f36008c05882cb01ba177c78b82db132242aa06ec399215209541cb9097018a290c83f82cb0736428c12b8f9b004602c485280dd0c661ca4855823f04760c1c12091391d861f9c82a90d70492326432583351dfa2ec44c040dd873242a483f82cb038903161cc80c520fe095406e40eb9bd208fa06ec2c903fa078433a87d8818b0e641cd90a3072e425c1ca80250bce0dbc05885d30c9e0e641cb909704aa2cf415e80250bce2d9c0fe839b2146196432d865521520e3c8538a7702aa1b1c852821908824152058c043016102f62d58868814b000475c40a380360ae202ac01b0811011600d8406805b0b2c39b401b8036011422f802d18ee106a022c04500360e641cd90a300aa028c005806b0835028e00d8399014601141cb9097070a41fc0168f9b0736428c8fa85e321520b3c05280f305b60bf481040a580360e640228397212e47d42ef85cd078201541cd90a3072a01ac247841d0fc246da051c04500360e641cd90a3072e425c01683710146178c32c86c323ea2c94005858f10c1028e00d802d07323e6c0228397212e0e1483f825700aa42a416780590b4e106a02ac399003601141cb9097070a41fc0168f9b0736428c2d5846716e242a4167825700aa016659288b712bd015600d8399072e425c0228467077e177c852846b08d200b40988f9a808b006c1cc839b21460e5c84b84d72152011c25a802d1f363f94022845f08ce11ac301907f00aa26dc30e80591dfa04640e588c880ab0b3c4bd88cf014a0aa2022c01b07320e6c8518397212e135c854853d2156107c25a802d1f36106c2b882cd05e6015405183b507660112051c399072e425c1cd90a309ae42a4166853d2156180c83f82db0e6d01561cc801b072e425c1cd90a309ae42a4166853d215612d40168f9b076e0ee4022cd23204208a41878187029e0bec3d9402d80360e641cb802d08be028c84b80450a7a011c1d684d7099a107c20d90ab00aa3a045bd85711dfa048c4c48124808b006c0228399072e378c84b404580360e64051802d072e425c21f80bd1106008c22f8395018a01ac247813b109e10743ef84610cb242ac30387e1008a08b2062c3990036028c0168397212e10fc05e888320fe0b241d780431e2e42ac2a0848b0cb242a416d8735132102f61cc801b072e425c01180a3005a117c1e285cd0bc6177c85490a5017a326c24540bd805a0e6400d8397212e10fc051845f0ad6107402484a50a0e14247f290a709461b1c77e811911f500b601680a380361ad204dc13500e502162e684f501361a0a035c5650ad6) (q (ReplayFast.packedGroup 6 0x15601c802d073242a439490ab012e1c9c0008241017606d4339869113c1011e0168399072e425c2ef86432149006e0008399005a0e5c84b80390036016403d90ab00e241fc042804709ae134c5218a6321521cd413082d90e520dfc4d6910500a902161cc802d00b201ec855807120fe0e5c84b8039070a0dbc2b184270cb219548548085057a298c59e83551b4a0652042c001048200ac11e830719f60a5c3f7888080f70e640168397212e00e404b80b11e2d01c61648e6d000101660008241073200b41cb9097004a0c8483f40558c4e27c2000c059073200b402a9055072e425c000907f0bce009401c8fe514760af453187d5008e0e1468c8445141a032202cc399005a015482a8397212e000483f85e70072010c0798f171fca408485582a3061e207a02ac399005a0e5c84b800120fe00941ca805915ca015202cc1b3073200b41cb9097000241fc2f38025007200ac02180f3176a2e2c78b811b2042190c855830f12ce04544ac4055873200b41cb9097000241fc2f380550b962f6a02ac399005a3d34000907f09de0e5c84b85e700723bf402a804709ae08c47cd80e90be501561cc802d1dfa3d34000907f09de0e5c84b85e7004a00e40158385016234642b180f10cb219545c790a91f360b3406a88cf119a1cec0f290e90c360962000c399005a015482a802b0592078c3ec911d00022544149824d049e01640388399005a3bf401c8fe5054e046485388e90caa440c0914071873200b41cb9097072a2d2202cc399005a3d3401c80f31fca05ec209902080ab01c4015802d07320b240f187d322620e5c84b805521fa2fe485283e51df90006015802d07320b240f187d9223a1f4c89887db0f0207641cb909700720e5416d829715120c1c03d902101e6181c10880111f3614cc00f80591dfa056c5fc816520aa146400080d500ed01ee0168399059200ac0f187d9223a0a5c1cb909703b20b6c2f1807100720c3c8558f17008602c410880230a620164015802d07320b240f187d3226207641cb90970046007c7cd8efd030e2fe4491892120aa0d8c124826880e300ac01683990592078c3ec8833072e425c01c84b50a7a135c8558a4d215101561cc802d072e425c015836f20fe43f45fc90a50d9e3bf2022c6b907f21b0a01cc6b5005b01141cb839b2132006c63680850736011400d8e831d0e3e7485984070812109c21984390a26301401690810282096c01c82bd03ca015485882d305a2158418f833b00f6028c18386e7047a0d0c1a082511356246c0508f4f00e22372051c39b1f3a00ac00d8aff20460c5c1898b17068202844688f4e80f7144c1cd80451d0e3a0c015801b000226b431f894d127e25d443f887b030e063c0c882e502e21d8c81180b30dda14b413984550aba012427382ba80ab00ac00d80010e5233ec86a89ad129a21fc440887b061a0c2c0b887ef10661d8c05980b505261a7434c8e8d04e61154172858309da157415d4039808a0e6c01690810bce3e7404290b30036101c21c8c05014607e402383c5028210242898427005600e486a8aff2162408c35e852d08c100e60fc804704c2006c2048407008a0e6c183830f047a408c01c852d00f6118439486bd216100b60158cdd008a0e6c0ec80851f3a08fc11e827904d22fec02a839b216600b48584055873608fc0ec823d04f209a45fd80451f3a021400d8407087230140518433084e10242f180550a5a012414e874f0d79028e022839b004a420400f8d330036101c213802b000206746668bc51a9a1f4c0b88241226202cc5fc80d520ae093c7a740858036101c00d8d6b008a109c042802500a90216022839b003635ac8118439084e068401580010ede1f7c635405587363e7484085fb2045011600d808518da0ae400d8409008a029402a8085003614bc20389df01461294390823c814b015400d80850812277c11f84a50e41011600d808510ae00ac06080450872064c2048c051672050428980a512d90306042804521d202ec21c80a38036021442b8dab109209e4219842700aa277c06e8b39046e19fc283850906de09a45fd80d90182028c49440d9a1123e942fd902a81830c3c0ca902880ab006c203801b00aa149404288570a5e31b415c839b072e10cc36884e7099a077c39a80ed060e064c6e480d907c60f84230850d1112192407b892d127e24cc498893b11961d042c080c081ef006c0d1834d01ee1d042c38109134e270c4e689cf11ea235c2ab845304ee047410780f9063e34f448841098b0e1d0400d839b072e042447788f311f62324060c6910182154207bc9d3021223fa06cc01b0572021442b805508661b442668193060e08f413c852f1b9214940ef873518da0dbc134837506ee2fec06c89d3127e04344c340d9899a0dbc273801b01ee123c0058d3d0fbe03640978131024225e4092890c826325f4092890e825f25fc488812f1b7904862c381a31a7a04844bb890b024b1a5c09790288243155c3a0839b072e114408e8803100a20e440b8843093a1e44265865f004e04643488c23056a1b6c09086a1150903663a0801b07360e5c4968933125624c449389010b02114434b80d9034903de26685cd0caa0f1400f87c501ee144208ec39b0aae472a07bc74109ce006c1cb850f0db617ac07b81a30b0e04744d3899b138604945d9411d8b0e) (ReplayFast.packedGroup 6 0x426468782b31f390f0e02f81dc8567095c03182b286230c442b68707120e1c02167c2cf050d0eee03181dc876705440218330840f0c1c10d41dd82ae2e520c0c5cd229e2fa20a6c041029a17940ee83bb2011053681490210082081c805814d030240ac80f8429007e09547e080a1223a0a8c89d414d8762402c67b814c864702841d981a0840f010480581dd040e17941dd4207a042402c10383b0858f11d471342079f561fbc3e886e3040d08261e88a3e840f387c70d90291f820a8c07381a1040e03b414a8209058e05fe191817e8303179c7df82a303010ef63de8faa83bb0ec481081dd20150ec61d7900b076a3f121d7c0410bc240841d783b107773efc1dac1c3054619e405043b3a23a2be21d8c041029e177481443af8bba177c806834520290e36214838c875b2d9c3c782d88757217c1384351804a0d421d2c2cd01d90d461a8819687370b340ca439989920a3a1c7c4c31c61052e1cb903c808301040a590210e9a0e3a121d14f014101060a58041048640a481081b123161aec5c78f748487407c0a582432041048603284bb02421d720b6c1fd02d90d9e15282228487378c1c7422382ae1fc20b6c21b03860c1c8988e38823b088c52d881907ca0dcc2ea90e90c3103de28d8c568083408c08e814b204205b41b380f70082407c0d88f2f0cda01847ba8f370042099c13182311636090a07bc0f720150d9e810816d02960474805839906ce407a07bc0f71f810d9e1c88065038607147ba91310fde00841b387e28733402c8158659014a009426b806d195e29cc7e086c5204e0a8c3868e19111619a21c9c1570fd905161518144861b10ac4e584bb096a144c590416d82960474810816d061a40921c6cd43192e12ea186d00b07420e34052901f18c220247ba806506ce402c1868ef1003a3cbc335438da0163f041518e191f5505b608e83a10296408463087fd00863dd405280650722407a08ed023023a40a20a2c0a1038a44743e887e2823b0e4c0a29021071a4094805902b038a1f440d4888f10ee052c394811d02d90e5e0e287d1014244743fc40f7854603da1cac2bd03290e4e0a590211e2e20241c7c1271ee9090e1218b32828b05148109029071b0d1480f4145a0460514814437184463ada0a2c14b028a402c81580a3204e0a9409288af03850d9e1518fc081471954051435b912606a20a2c1450296408480f8b310ffa19b47ba4145a016051481480c1204d0d161a2847486b30b34179435580920f7402340b789ae196405b800b1cf90d4615e80ec869b0a8c138414b829640621a2d0e303510d061208270867f055c2d2414ba01607143f782c91f820a8c14940bd85923bc4100814a8083135c32c82110082123c53d8dcd003e02f205bc4d7016e084219dd0250407080c1488fc0831b06340d4433983522e340e1400180021cba19ac00115510cce0008ba6806f000401b432f800219da190c00109110a460008290832f00040cb431f80022c5218cc00122810c360008b1c8617000450242ff80021d4a17ec0011581013e000804e85f7000442e4095800202520f8c00103e10bd60008b4682d300040b442f380022e420a1c00102850b96000913c85c700045a142dd80020cba15bc0011a9d012e000804a856700046da42af8002367a154c00107d90a760008e5c851f0004708428b8002364a144c0011bc10a1e0008e1284ff0004587427780023602139c001248109c60008be284b3000468f42518002322a116c001084108a60008894807f000401f421b80021ada107c001172d0816000875483cb00043a841df8002441a0e5c00122d907160008cba838700048b341b58002437a0d8c0010b8906a600091448007000400141a5800222b20d1c0010eb106860008c9c833b000417141998002448a0cac00115b9064e0008b8483230004518418f88da19320c6c8771ac106060008dbd198505ee000876c82e300043c6416d81ce3f020b5c3c5096a38c20abc00121e90556000912e808f008c02383c482a700045fb414f800238120a6cc6f1f8d052e4268fc0828b0e74608413784020b2c0844135804a0042098c4c30c022932097cbf1166104960008a4314c6095415e803f1c2204862138ac8823b07f45218a6304aa0af45bb411589362b1c4118bd0821b0a9425840e58d8a0392084c0011a3503e62f286f481ef000471940ed8002330a072d0e321ae0ea468481e081bb179c06cc3a1075503060008e2a808f011c1e140bb800200fc4de8cba8167175c48140b18bb23792052c6591109028e2ea8902814300047234097881233c46f3408594d61d72029c5090a0a014a03dc45f155d0146072801d04360142038c51b15990166000919680ab28440b14047899a0e3201cc6a720fd00b62cb87348057196424885c1164100a600090f6803700044178e46800300e400d800100860e5466d802d073200e400d80f32042002c000807b21560c3c1cb9097005642a416687291a4a31fc0a587e720fe12d443b8385084e33ea000c399005a00041208397212e179c2f1907f03d2353200dc399005a0e5c84b80390056006c2e685e70bc641fc85482c903c61f5c87080470c7a18ec39490ab012e123c01c802d07320e5c84b85e321521ca48558097084e011c2ef802b00aa17f4238864b0c9209941c3828904fe16e477e91b30051))) (q (ReplayFast.packedGroup 6 0x291c7f4400380a60bcc0a6805d040a1e140018fe308560c6c5a78255016a0614096ca9700a9000e001882506e6109c096418f948e3fdc5a7851504f2090402e82dd063e1f3c3ed87ed1ff206e421681fd1ff6062c0c780c486db144c4fd40c3818634aa19dc0431c910ce6033838c85e7062413f82b180a63e6a157c4d70422229c24785b9141a369a123d1810fde10b2117cf29011a3f8a101c513042105ee15182f2828f061c0824139a12e3d340468efc818b1774652408d873a436203dc39d141101d603380631ac5014e03a807b066203cc029822f2015014e03d808d066201d40218151027217ac29c80f30016001c04d865b03b203142f484cf06fa122c2ff80530a120db43598146811b01ec03a833101e6402c03d8539011a0cc40218151081233c43af81d900ea04e42f585e907b23cf482d8fcb00be0a9c157408d82f601ec03a808d01e63ccc14e8f70835716441db8446811b0cc403dc24720ae01d603d808d035601ec03a824706760cc432d85390ebe469421e842700860e7c0ec89731b7a28d452c83071f86290471341ab80ea091c811408d8a7e35ac041808d055501ee03d8331008601d4079839f1f82080c738902512e640a204dc3310086054432d81ab0562026a03dc24700ea01ec0ec83cd204501ee15580751eea01d412383c31e6e0ce402e833100f60e9c8144339848e01d41e18f370cb60174198804306720e9c0ee81ab120640e21e1cf391ef201741cf831f074e077481a9037161a40ca123c3c3048e35ac041853f07a6023618d8b4f0a2a031c046815e8157130416480aa87a707641e6cd6b083214fc18d8b4f0f862b4413443c19ad628b40468514848f091c1e0900a87870aac123900b05560f0612383bb876a3f021b0c2c90982331a155c53f06362d3c28a84a105560dac3824339873e0e9c18f81dd206240bc586902c853b0b2414e428d80ba00a2123c22f051a01d409583610672091c82e8fcb1dea01d459881a90386455c41588230776416432183d10bf10eee1cf8973161a09bc82d424788e6091a1b0c075045e0c1412e9052860b053c82e428d87fa08bc03a905304ba01d482e807507b63cf212ec5e31a1d092e1f180ca845f01d41598f828357178c78e417b80ea05ec13f8f1482f701d409587b70051037e8ab918b097e1c4a040c5df1a1d01e609c86f480eb0764095807507460d840bd80c50b720eec29c865b06620ae437a80070016020403c85e9099e0df424585ff0a0e142402986b30e6608bc1828671007a06ac071824b0519020629c91a50cb616e42d8808104ba037c2ff43bb86c205ec1e0812b1fce091c61d8efe85af42bc58690b080a70384029425d8a7246942d485b90b621774040873d0bfd091e1cf83c2818b031420391a50a6a0972062c43d018a09743b7417b86c201d40bd824705ae0f32123c539057210643e191a5084e0cc4021839f12e6352418382d714823e8a0bdc3c11f3a0f4c1b0867107820764095806307763ffc151817b04e23c341208013048d0f4e1e0839f0bd63e7403183df063e42c462e8972879b3e7c6378f64878703d442843c187fa01d21d5c3b51ec90d862028c0b1e510ce61d38605097e0b2c6ef87ef052e455c756432985960bca18fc1570fda0a941d59126826f10bc6cd40cd80be018c790407b8a72195c1d186f5057233c48d283d906c2111a03ac12b026e03341c480751a1e0f342f18171029e3c1203ac07b00ea09fc19c81711dc901ee03a8137073e177c60882b31f4204347714075819a04dc1c4807b06ae01d40a78fa2819b04dc03d81d906520c7c687802318da10ec3af85df0a261fd41e1846708d60f040668255096a1d9a1e1c8a3084a31b2194c13707da04ac00f831f18da10ec451832907d60122194cc6d11460ca218fc13700f60c7c03a83c2863f0e7c2ef8c1104fe3c64177831e87873c641e18f9e879b10ec2d48aeb07a904de1fc83cd073e0f4c09b83ef237a010c42883d687a70e7c1e68c11213a0f4c7a5440580be00a2201c2c905510f361e683f98672426a1f7c14f213d0f7e03183a6879b17741e643d782e23bea1e6d09f059601bc076413784fe3e6203dc3cd00f60f5c2ef85e3026e0f7c1e18f4e87db10e45c443eb88d62ba21efcf5d21960f6e02f83a6826f177c2f1838907b642c409b8efe87b716a409583d5215a0eec7ce843b15d50f5e03d9098874f055c6ef407b879a01ec15c85cd0bc60ac404d8539234a33c41db848b070f1d1421242f98fea219a04dc539071217fc20485a901350ac62e685390562469467883b708720e9a158c4cd181101ee29c807b07ae102420c82b1234a109c2e681d90bd20df406283da856314e403d83d70812106467891a501020f7c12e40818b9a171c25286d509161a0c27a80810e360ac41c382f910590f7e213843d07b717ec7cc43d780f614e40ec82b919e20f5c2f483d98b9a0df421285a70e320e9c358870087af33c42e685dd012e109438387010b4e37a203dc07b21362b6c84e436189aa263c245407b8a7217342ee807b0bfe10248d2859701371cf41ba83610ee101ee2ee853907ae10248d28cf1087a01ec2d8842480f701ec271809a87af14e48d28cf1088e16a44c78591013508ce150823287ab007c2a143d3854a09140d04311944a2a9c32d85390422134c18843cd8766) (q (ReplayFast.packedGroup 6 0xb0c7dd8fbd059a09dc7b742c39f460b347d082bf8e520c820fdc1fb1f4a3e8c2f38655004a0fd40e287ef0352223c692830f029a03cc5e68a7e83f700942f381fb1f160ac61cb8fba83f700942f382bf004a179c15883ad03f50afe7c483971f710ac612a81a9007e223c2138bcd07090abe09380b71f3d09f613b8f6884e3005c691421b824e3e3205bc0b7043607de01284f3151204ee012813b0bbe08640fb83630bae292416c82f70c35086e05b85d708ba01840328bb683bb0e745a440b78bd6077405b41e58efa07920ffc4b5050d07762f583f5018607fa0cbc025032d062e2d48a1482ff162420a411d8b961d82028c5e10239004e009805082ab018433e413b8bc23082004c00914ad011e0d98046815702ac84440c1859a03b41518fe08157062c1fa80c10762148409d8b57084e02aa09dc1550caa1754187852100ce177c01180ab084e47d409d84a71b6e072a0aac30f0a42055410d904e82ab0c3c290815504364252060c5df004603cc060817b8caa05fc53f813b899a04ea060c60715120304827904d059a09dc7e440c18c0e2a240bd80c1210d05ee3038a89212a0b340bd80ec831702dc0ee827109ae42e425a818b00ca072c4198bb9216d062e0c58fb684e300942f383f5070a34642228a0d084e0fd413883b1141642e2138c0f30191077605b81271f2105ee1518fde82f30b340bd40b782f2177c1fa81dd0762019c1388f971f020c3c290821b1f2a02dc1728f9284e3422418784e483bb177c1fa80f304e219640ee4271824e3e04136cf95059a03b41518f6282f30fd40bc81ff83120ec20dec2cd04e506362ef837082f302940c681bc814b03cc05288a5004a177c0bc41bd81e602942b184b51f463e9416681bc831b03cc05288a5004a177c0ff81798b9219540c68ce106e20e84079801102f2134c29980c883ff03cc052802514920e8400888a50bbe158c269811d02f20f740ff8603031a109c36b836d004a0e840798011219e242400c834f02ee00f44fc88b082f301240bc801883ff0f7430184630282187c13088b904422a5c01e41dd816e0aba0dec28f1f45063636e82df0442298a0bfc0f302fd062e166828e830301240798529091a15bc484417f8a5243ca0bcc0f30b4e05e42948908825b1cc40a640e5901a438c3d282d4817f0a7c05f40c381e6030a018c119006101a60ab8b6a808f039403480e5008e0ef47f4406980a601a2072c04700a642946378fe480d3077452380670299012e25f8d9c808f039409680470086003c4b9806900a60b24025814d169e145412a824103c61f6c5e3918b05460b1a025c067009504b607280470086003c03480530e8e04b2072c0470086003c034805301ca04b60a683bd074d039603381808157019c25d4069808e010c007805312e642a4165805314b23f92023c069008e02ac28a8241169e09541de873f1dd502ae28a8241169e0954029873f1df901a60238515048201a418d80c3169e014c09680ab02fe062c0728ad304fa06f20c5c3bd00b63f8a0bfc0c301560c6c5a7812d212e428c7f28d0d214d02ae5a785150482030c19980ab1fce03961518255037a1f2486b82c903c502ae18d8b4f025a02ac12a83bd0baa03942ee8429031903960728fec815704ac3718fe31cee39ec05540c5818a293c0c5412d86e62d84063812c8277177c269835481570a8c0e180a101da44c488e82c3057e039c0de829503fe05fa023c053029a01a402380ab06720e8409d8efd04023f94164886a827717ac4288f4d1fca017c151831f065233144b990a8815702ac029814d0312428a086c31f1e05011e029814d0312011c029810c808f02ac03480532146425c2ef837307ca1b3c21b865b008e135c09d85270ada12a2055c0ab00a608be0c4814c8157014c0a683fd0155063e88e80a08157014c055810da12e3bf41ce8a09021a429a055c47300a605340348027212e04e41ce8b611412429c7f2803b095e2a54152849b15a901a602982f3029a02ac03480030156014c179814d0086003c7b282a305922d3c149897304aa1f9c1368fa28157063c02982f3029a000c05580f30682019413840ab80a60bcc0a68003031e00a403283c3045e0cec05582b087870b2c28a8a470482206a1d3cfe5169e25cc12a8fed0b3a2fb20c7c05305e60534001818f01e6010c007804b00ca3fd44b98e712189063e02982f3029a000c021800f074e01947f282a312e6063c85443a7874e000a138c1570f9e03cc0ee82711ffd0e9e05581808327019402e8f4c8303010c007897302ae0c7c3ed87ed085a427c50490ba81cb12fc1658193035202841ad8307030203920c7c2cb116a063a1a0ca4721850ac652390c0845f291c863418f85962df2034ca471f3d000e03480031f561ef47b240698562000e02982f3029a000c199806500d219b40c78b6b1dd60e441174333876a3f92001c05305e6053400183410cda0cca1bec1851d990d06001805305e605341518f4d00ba0d0428a43338f9e09c615180b59b6206f2001c05300063cac032805305e6053428a8a4704823cb40ab833304e21f3c3ed87ed1dae0a6456781b9085a17540fe8f310bba031437c86851e2e0f9c255400380a60bcc0a6800304020b743e780b4831f14541208332816b3a8c28a400380a60bcc0a6818f1dd6014c179814d0006) (ReplayFast.packedGroup 6 0x141cd8307061e3dc40a081490a762adc0b1409d880602740448003151202947ca85e7151200140bc40a5859a029414780ed032a12d4152830f014e179c0678f72814f001c00283c523ea29fc68c84390caa19fc3cb8f7a814b001c19880051f2e179c0a484330872050c32a82b0813b02240018a89016e3ebc16680ed012b0a8c7b3408d828a3d9a044c0030112100c003808d151200140578095209e179c0a0814904aa109c21984390346050c80a80a5045a41da04ac39d059a0254147839b005212d4183805d013a402479d823d1602215a04ec7290662179c092836f070a34642378427087200b401f867f014e02742468a170a76231a057c33120a2179c0a0814904aa109c21984390346050c80b80a5045a41e2046c0b7011a02dc544906b059a001c057906d012a0a3c092814d096a07f42b1836f0caa02941e4906903e2419a057c0070cb6030c2b181ff0299022613e8088815305040a48255084e00fa044c0031512001c00280b701120b6c05780a9005201740318f49203a152c29d80cf099a31ec24640a9859a02ec394819500520c1c11e823f04aa09e401f826901520da41b58b3e8177001c19880c0809324242b985b50092133424640af815e423a044c003000e00142f380bb017a0224065814102922adc21980eb0a76215c0c0815c81d7001c00285e7029210cc21c81430caa050412a842703462a240a540898bce2a24003800501d605040a48255084e10cc21c81a30286410432a853b10ae4334484831f011201747af40eb8bce001c00280eb029210cc21c81430caa056429d8857121206062b98089084905660028397207d050e2b184cd13be0a8402440eb859a179c0028063040a07ac13a40bd800602ec2f38a89016e02f40658005028a3fea065c39b024a071418381fd1c4902f62f380b7000a05147fe40bb9512001c05b865b0662158c25a80bb0186053205dc287059a42a2035c5e30cb205640654003817601ac00180bd01d6048e2018f8081d703ac82f409580c60c3c04a40eba086048c07980eb2015048e12b8ccd05921f5c63f90e101960c3c82e900b03b633ea075c063061e0a2a05ec0bb000602f402180f302463e94201839d1ee60c3c1cd80eb1f29048e05e80f30176000c0a1812282cb063c14a414384fa40640a18fd4824703cc84482b3205502f605d806b017a3b2400f8123038606a40e2913121ae032c37e82471dcd048e13680cb8bc6135c32c82111672123c2978407077e369c06540bd80d602f4764853b042202ec16d8a29019e215c8d281ed19e20ee421c865503021234484850900760e2c11d8ab7118a0a941518fea817b048c05d8c71003e059405e901882cb018c187828b012a0adc1019086824702ec0358003211233343ec911d0d9a42f432a82b32056033c51481ec8177048c7c185e700d602ec0218cdf000601ac09180bb1f4a03cc01285e702ca05e60a28f6c82cb0b340a28195061e3d820a1c2a300c60c3c19f4123800601ac09185e70176010c0798cdf004a179c0a0814904aa109c0d1803f2051048e05d80f30246405c22181358282109c16c412381e6010c2f3902b1fde018c151835919be42fa05dc0251d91023613e904680d702dc035808c815f0b3417a80ed01230a8c7ec408da0fe09f47cd406b800602dc239806b011a3cfc7c2906d00ba04d47e78cc102ce0c3c0c3819c811b01ac001813501e6053403a808d0086179c1ce8cda811b00942f380b702ae02348648ffb061e0a8c207408d82ae1fb41ac8d2505460c3c7fe406b826a010c0128d23029a179c00180b7073a01ac7c2906d00c60c3c0ab87ed0ba6349432c906a80d7010c01285e7016e0e74142836f070a34642138c7700d63ec47b385d30546196405d8fae80d7018c0d1815704aa1f3c521841b03fa11bc7518092800701ac0018539011a010c8d28d1d057205440d5838700e502361988002811714e432d839d0bce0094193854900860e0c51284a90cde0c42001c65b000602440218326800701ac09a80c3029a01d405b808d02ae1f6c057800320fd01ae04d806b0116024619d80b701e60534046806302ae1f6c04880af999a411a048c047211e05e47ec408d9f1e011c7c2408b80d6010c2f38f1680d7026c05b8135024602342f184d70422022c289814d056e050c0318187060e05940ef91a7047e01ac12a80af0121023605b809b026a048c061808c82473e3c0018f84811b026c0a680b7026a0bcc16d865b059e12d4641848f0a26149c15b83070ce208fc568808d04d20ddc5cc822b0e4a1294051812305f10b3e14382cf059a423a09ac39d02690b3e02382cf20d50c86153904c85ef3f241528fde85e7170c4638c8285cb0c1c0ca41098596042416fcce501d90b1e163854717cd0b1e00f82170846179c6138d3b03f109f618c8ccc816f100c05b4037823200da0fdc70b0926144c746406b80d6106c233845f077d04b61528334816f0e7410d802503f602dc2a48c60816f086c0fd80b7025a179c1ce887d024e0fd413e82c7096a3e8c1858fa084fb049c7db8fb5059a09f2096c12d03f50b6612a81a2825b07141fa80c302590b561668286858f00942f383851a321114506898f00e507ee10d80250bce0e740fd82af8cb20aba161c5e70cb20e7401282af8a92174a0fdc21b024e0abc2f381fb01b2)))) (q (q (ReplayFast.packedGroup 6 0x6c43368fef1fda3d9428d812504c605b2084c7fd00f6049c7d040fd81fa03ac085908281fb0fd40098ef901d7378c01285e7028a06c43368f64814b000c05290568183000c1ce82d6814b02940b880a1223a02941fa801300063bb41518ba881770a8c11140a58006420482b85e7024e3e7411887d503fa0af44268fe6804f01c40528015004e0772052c0710366004c0ee804302b1028e0a28fe480e3004c1999054808341cc165828e8027100c009402780860a22009c0130082009c1ab85e30006420400f839d237a422403890830d9e0f941b984b5084e28f403280611f1a3d0c19587e080e33f542f1839d237a42240019081003e01c484290e5054e05ca038c5e3073a46f48448003210219447b586430386455c4058e3102d612d41e485f5195d009e00981092032010401385cd0bbe420c0019081014642240758de51e8633bc03840a38a2a2d3c18d824104aa070c04dc86d0175009e0099087000642041ce80492086028426182cd229e028c718887d2111004e0968041004e04e41ab8be70bce007c1ce801320b2318482f811b1f963dac0cb864306a2146c34f9157093203f407d8e3114be2a7425a85690e21004e09c85e7073a004c7f48c61054642e428d8c571f3e08c408887d48027007c1ce8c61023e004c28d85e71ed6442c8ab8e31096a0e14213840100c20302009c11f003e0e743f0851b0bce3dac8859157101e38c403284b5070a109c1fd840d0026029412f809a814b3d9428b8fa08027007c3288caf0606004c052809b84ce1f3404d40a58bce02947b2411f8bce02947f74027825a010401340c1828a3ca2013c13b17ce179c1ce802720ba416426182cd0616416c69a91e920bd009e060801f0bce009c0e281b5028a1ea44108fed1eca334426182cd06b6044c7f486af183e155c364811e82731b3c48a86a900d504b60208be70006415c2f3801f0006052a020c1390082010c0a84041901204b4020413982722024021801f073a057409c880900862d847a18fd5048a0a8c0d04139808604e40a8c01f073a05440aeccb32085054600f839d0fc23d0c0308245069a3f5209cc5cb0276050412a81391f06071c82c4139828209542ed865f077a3d940e38b508083171c08485cb008104b600f804302820fa454b88b7156e1ec2084c13902a206241ce81090bc646f485585d30ca2429c7268fe4821304b409c818902a242a40ae9055002a0424854415d8596011c855830f0cc644e425a87e70d9e435c61690a4825b04e40c4812b000641fc0ac815d214e0a94096907521560c3c08387e9233e299a096c189214e04e40a8839d18c242a409d90a515f604b20aed07f0bce0e748f490ab061e01448528395032d056683f8be720a904e60c48043004e0e8c0d882e3027105460c480032145052e0a28fe68287458c7ea413b80063af209ac7b50369042e7d587d11aea3f52075d04300930ed47ea40038006008c1ce80490bc60aba04dc2d3043e298a027c167009d0246572808b80863792024c4030092000c6f190868093053c001809b011602446f185d7059a03b414c80ab20fe07141668731005201840248f2704ee3d1a055c0171c11028e84282771fa901262ef80492031024616680ed0136028c055808b0bd60242055c5df0006008c13183ad0fa9024605580908147000c3fe80a3014d037679e806120a9026e0a7809a8123024482340cb859a03b457b82288183179c74c409b8136000c16682e51bc608fc8449083017b0954197409b829e000c6f1809b0cb60b3405e908b038606544368307047a08fc1208255017502f616680031bc6030c32d8195036a06c41838835047a08fc12082550176280480d40bb8c8605a45e9862a814f0bdc151832081170204001402d9d0200b48fa406d859209ca035cec1031901260798003004605ea001c0a700d6012405e80cb0006100c7b94049817a000c024830f0736100c7ca4049817a02ec7d24003817a029c2f380250116012403680031efa02a47bf4003814e022c03680bd000604ec053808b004a179c7d2830f032a0af405485e7032e3eda05ec27f019602ec060800304fa02f2065c0a7000614ec42b80f31452301c6788de508723f7448440bd817a093c1468f34818309fc053806b0176000c0a084430276012412a84270182110c213814104aa00942f380a9045a40e2060c22d207501ae1ce806a817b08ec11e835d021626ba05dc0a70137026c29c83310572469468e804302a210941db856b00e502de057803f045a42da057c22d217101b6544865909ae178c001802509e601b41b78549195e34645f3818b07e5012601280a701e60122053c0b71f3609f400180a703ee175c05b8de5051a3d12053c27d014e02dc83f80b7058642a2053c0af016e02f405d908b211a029c84840bb8d1e000c16380c1096a02ea060c0250bce383c1c240bb804a000c05b82d5204209c405d40bd815e02dc0018655017a424439482cd035202841cd828f01da223c3b1830f096a0a6434c90210d8a03cc0fd9236817b037400140bb859a06c401487a700ba044c79581191db902be06180b704fe4082053c2cd057d02961518350813b10cc1ee86028093033c02440898bce001409a8148809314ec42b844319e210e402440038006022404e84031f02179c5448f89000e02dc7c283311f16) (q (ReplayFast.packedGroup 6 0x8400f8263047e08ec1838241011d0276261828e811f070c74d81948103066c5884059811e0cf456b405387a22d8a01dc5bb1cb5007e01d801f00b204b401380532086009c2218427028209540bc806b80d61b3c56c83531229016602c8081024e3e0a040c059025a007c084809d0102415204ed055013a0504221825504c2096c213813b071219c41f0818b007a36e40a740a78282052412a813880b304b400f810b07ea029c1178de3169e095482187f500b1029e1fa8de3014e008c2ef80bf065a053205fcde3014e1b8c5a78255025602648218fcb017e3bd2085cde3021341540299042814f029c0299048818f031c53240bf8592046463f81e318521f6c3ec84bd0f4e447408780bf0525037624d88c0807700ac01d40418006032200fc02b003e00ee0019052803f04b401d802701ba010482f801f021209fc7c341099f963e0c726830f2086416c12b813118fe3cf4165854720ba178c750401f81ba417c020812d0076007c01385e70282052412a84270212068c7c34109861e147c57f8f8280830374096803b004e10ec8d2825d1bc6144c82f904320ba0c3c89c83091b8900ee020803b02123e1c13f90108213010482f80dd061e305c7c140dd8076402a020d05f025a008c01d8041201e053418780a720aa019c0e58a9f010a125439685c70215029e05290648083008c21d875f02fe0baa01dc03b025a417c0208027014e06c406e854b06ae060206ecf3d05ba3e0a053c0510103110c213814104aa05e2020c027087631b4306875f04ba144c29b824b04ca12d412184790082412201dc12d0076029482f851b1dea315c7c1812d004600ec053905f014a037434f80a10e5a453c71884b50102178c3288caf1b7e05aa06ec03b025a0294053905f0a3602040528e6902d1020604080dd1ce63f4a06ec10920b9029e052905f1bc6146c0908f8281033f24084904e807704b482a816d0a96056404085b1027a1c8c2d48c0501ba06040bd872d007612bc053827d0245029e82680a7164d0606182904282db0564040816d024505ee2f18b031d4105b6821829d1e7905a63968476810331b4687875f04ba02042e385cd0a262f840e291810fde05a477b904920e62944837416988ee1254396904320ba33d434541598bce00946f18141088635cc12a84270276110c0a08da504b609846f180250bce152c58b85b1031631ec01e90e90e461a1c0a3865d064e176c0a8c3e1029f088430f414785a6134435e413b9f06060477a4139884e08b2096c02b20a503961d180c881bb04ec154905080f313245dc402b80f200ac06183a12016037482a842900ce3cbc899838d179e4174021816881bb030c80583a10a720cc402991a50086410c213816d20ba0d2c0a38f82805700ac1fa842920be0374505814c81bb00ac0a7807901e603740ac8f8281bb01e4079802b029e10a41fa83a1027203744288ef501ca410c164812d20b2182482d82771f9503961318df7043a03920a7c02b08520542072c20920b10386032806d8b3e0d2425d402ba0aa01e4070802b01ca01e4070802b0e9a417c821806d201504ee1649050805703cc29d802a81c3038409d906d20d605ec510413b80f20e8c06480e5a0162cac7c140c981e614ec6038cf1088e164406440e180f20384072906d20d60b2c1cc40e581ca053c83d806d20290396603842702a1038603c905501c2414482780e5201204be187815c81cb301c2138a2081c300840b78263171e08ec55080cf0bc20c741bb837909f60d7c11a825301c21d2a03fc409234a33c45ff844680fb0c1c1ca407980fe003c021905700f2417c03e9055085213045798a532316402c5e780e520860b34630905c80fb01e482f90570086003c0b680530276417482182cd069603947c1807d201501e682b807915ce415203cc043001e13047e58411031e416c82e8651030e0b8403c812f2085063e16682e8831b0b343fd407f80fe415c5778f8280ff01fc82b84c1030e41542148ae714a6417c8058b4f0e9a09541b09042830f13044e0874d23021fbc3559042825b3bd409691711931060606a8f3c82f308b482c413d86ea0e041348aa081ab017406a41058b162a0c2a2401b860e006a03fc07f027a417482a8429020904f6839834520c904163a48105148204f41838179029905ee214848082f31d241be810480ff05e4029817102f613044e087a920ba410c805807f06962cea0bdd073209240441a5807d1f0d05e682b813b20ba417c5dc80df112d05c61e082aa82db014c0b4cc61208503967e580e515e62fbc213808320a9058e2148a0a82bb13241bd415980ca0c320a8d05f144241720a5c5c1092504ee82b84bf20b904e632c84bb0692350a06ac0d510620812098c30f026104de2178d4a8263147c17e412f826e3e0a096cc4307a23bd2092c3d1025d047e1e8889c823719b45b5410b8b9a36da084c2cd026102d603280ba802702d408483f500263c1410082911fd9042605280b5008e0b2c08482011a5a21ac3ed9157071e3fba084c0b5008e02941fa80131ce63c1a05ac3f5002604240528ef9210e02d40118f8d00ca07a460a8fd4816b042484380fd014a02d4085908882230194042c0850975042e0d89157071d02d6052807b210a0a942ef83f5065a07141d787d10169042607e80a50bbe00941cb8109028a) (ReplayFast.packedGroup 6 0x144c17f80db024d048e10c85d7061e0664083812305322d6a093c5f704a101b609580c31f620c3c0368fa103323d9a036c095003e028488e806c80771324166803a812b00a4058809482470c3c2798c47002e0af4788829700be0e4a08ec2cd10f1036611e84590b6e0742061c11d000603647d381890185047632d8123008604740a98079096a019c6958f748247048409183a118c1048e0d8918b023a11d47d1411d9f3603660018f990242036400185390cb63e8c67891a5084e111c2cb83010e110366006865b0bca036437a811c8243100c7c6411d8cb6000c29c8a25154e218449b82331559046e10b8eba821f0f44812410d9bca023a07ec42501f903be00b824f187a2ad40778ad6808f024402340a983ce073a00ac2170b96047400a81d501520bc413181f2813b13bc0844091873e02740488072808f011c00f4109835a0c545014047808e0122081c049003d020e6b5853f01060c6c5a78515156e2d4a07ec40918b2101a07cd08902e639a484240498366023c02440f79e8601747c640eb812a00a2073c0cf01b103962148c030692054a063c225002a08ec11e822710aa075a04bc0410a76215c0638c0680e7196c29c82b919e2025c3f2807307661c0435884a881c7017c0f290f081c317246f240199f3e3e747b28fa1003209bc7d1407b8a2e01ec84e40df9fc63fb409b8f648193286c049817701c600f2062c29902c90306384859b02bd02ee14c81cd098d02d612481d304f608e203ac07502aa4082057c06500c23c8201ac3f5032600d204ac063012a3c62037c31b00dd01ee260847880d701ec03540a988460032053c3f5004d023e047800c814b16ac212409580be3dd2009c58f033d0036009800d005501c6153826a801b00341d5406380c6017479b400d812a004c00680710722018c032805d029a0f1c1da8f2a80e3025400983a3019201c41c84095812a029401480652145029604a800d002600a403280a50bca06a41da90e3026e3fea052c01d028a046a04ac013160e07143de8fe680e3018c1dd406d812a0a5201ac0611e3100361d580a500e2004c006806d0069027e21580e080f3054c1a486a480db03cc032842b0caa01b201ac0a5001a01c4009842f0caa03cc4e580a1038606c425a87992262462c249848f188614ec24a8fe50546039c081802f1df900360938013001a00d457790a2806b0294009839f0052027c0538035161a42c485981a9111e01e201ac1b123161de401a90ac814f0e7c0538b0d03620ed406f8fec814f0e7c32f81b1076a462c3bc80df006a42dc5a882e0813f0ed4775400d8026029403880a9001900d610583d1006a027c621400d8a2a2d3c01480a70bc2304400681451fea1784608800d0a2a090418d8653036207141da81a922ae1f4444781b903fa03140fc82bd02123fea053c255048202bc05383b51fed02be785842f045902a60528653002601c40b880f90d95029e3608a8f04160f4404f8a4a814b02340938191214e01c400980e5011a06448578aef002502760058330811b0bbc1914071876a00a47e080631ec901ae7bc805f1e3d004e009801e80a319540a590ce8027004c035403f859a0272009c013007e014401285e701d60232028c0031f3a00942f38003073a01447d28071014a3e8c5d68b0d1eca35cc7d084af05de03f2052c5e7004a02a2051c22d1f3d014603880511dc501c601285e7014e3e7a01fc03f0006043c009807101ee00942f380a280e342ac05a8fee807f004c0388051007e000c01285e7216605240f58427014a3d3c057902300c609641b3888119f60302052c051014900fe0388013014a02ec2f380250292109c0a08255007e179c0128d73021a3ca460780af1f8104360128003073a0a8c5b5810d015e055c0318ef120522eb45868c1d027d04360128003073a3b6c7aa8bad161a3d4c25780fd893622fa05dc5e7004a0524213814104aa3d5c05781a3205502be0a0825b04c2179c0128149162e152c01e83e10316088452240a58bce00940a484270282095402e80d51e0e02a41ce8f05161a0432038c0710026179c0128149084e050412a822d0176179c0128149084e050412a80af014a0c3c65640bb8bce00940a484270282095402e822d004a179c05d8fe880e3000c2f380250292109c0a0825500e102962f380250292109c0a08da504b6095405b8f51204a152c58b818b028d021e19b8ab480df14fc6b5900102c1006615388868027007c00c801300d7071403787ac8027003c0218c610016179c00991e900d60e5c8534071845a42b2035c00f008631840a0826107da1cf400180f5033e2a1a00cc01f00320eaa034c22d1f650066034802500e23b240b8801900d6021a00cc14104b609840b880251d92179c0a480190ce20e2401e818b18ea05440128ec9010f179c0128149084e050412a8089045a409203dc05d191101c60348071010e3d94012839d054603f403d8f9b014a004c4b9866b1f421e6c24d8d791dc503f60ec80fd1f35021e034808700520a8c08dc0651fc9021e03880250bce088c012839d00c60504008814d0032145418d808702b605f40b040b5804a179c05a4069823605c47f18f99203e018c034411b9fc63e6408d90968187030c7bb4001a1620004856410f814a428a085c69d111e06a2084c4bf10b102fe8f88c80811f))) (q (ReplayFast.packedGroup 6 0x404780430076013e5ed811b042e179414c80c7160e016c854403b80022bc426081b122ae11e42bc85a10a9e462c57084f108961e9c32f804f00762ef46c48d8d1e0a214c16683a501f6044a01dc001098206c48ab8479014244743d38019216e00ec16683ca80770064812808f000e0ab4018c7bb062606b200fc031011641fa00cc403009200ec1d18403003e006400084c108e6010c02985dd1bca0b6c0f484e1012241fc20f8cef18f1024601d808b960e0002029c403003e000401d83a3003213042f580530e2a2ed2029c01f000200ec2018473001e10a45738757211221f4872403b8806007c0008473008641f401d9089011641fc01c80530122410c1ff8f43015602c414c90e501f1024620180488117007c201907d0bbe01de02180491a1e410c6f2805981ee00a2029c403003e03ac000403b8806000400f907d0bbe003c7ea8049208600ec02981e913e6015e43e908480a7007c20180d88077007c2018001098600ce19d9086805f0b2418c81e303c206c40fe825500021304164800b000e462c3d383a915e616fc08983c9084e06140568117005e034402b8ee28063016c000401f8016001c279808e8003100c000804900a6007c0188033007601640058007011e13cc02fc02d216d0166093800b000e023c2798043059a132402c8299052604743f6811905c6379476f4059801613241668007011e13cc021810901560164107812f1e1d0166033805f019a0d2c7ad403b811e00ec08a804f011e016416681c5074a06543d48299060e0c3c0c6810902de3ba202cc12d03620b8c770403b811e016414c803a80b3010c00381d503fa01da01dc119072207143ce87ef196e03fa019c03100020124029801f011e03cc021800700b2022c0ea82990122049c778811907a200ec0d38e37038a06c4076877b0f3a1fbc8c582c1058a2c7c0198d7901fe0a545de8c43041a113c2ad8325098a12e415d40c78016001c26482e718620472048c00b000e023c279903909920b9c08e83c9022e04643df8ef28117002c003808f09e603cc10b808b1de640e4087803a8117023c10b81fd01e63bc403bc1051645016600f804f805a023a01bc0430016001c0f74031800200c40798fc08063007c0058007011e13cc0278037200e023c01882cd00b100de000804900a6007c027808f006e0b347f7805982120a64076404f80020124029801f011e0c3c0ae8031006f023c08a802d1dde06c41e88209231622746218ffb1eda109c50c40318016001c279802d2009007e024801f07ee3f2404584051e4d007e00080490062007c0db8043006e37942028ed8806f06dc02180c7049e04c2018c001009203cc02180072086406472b8e53006e3d0c12781d70532013c0e980d303fa00c43bb8775223a081408380672112024483f404f81e6001c02c4037800201240298043000e017c027816703be0a64153829b053e039c3bf81d703aa421424a824103fa19544ff80e300ee00dc34483430aae035c1e786e9093a0d1c094883e80a703cc00180531fae3f0c7e6802d1fe206f41d281231fe5014e001907d01e6000c00f8115005a407c84f81bd00a64284091c2990211014e0798003038a06c4076879d0fde0b3414a8f09206204640ab813301fd00060008403210100060478001005b002c003804309de048c0eb8b6d09de179464f4001800242640478115216200b426480531dfd00b6047800b000e13cc8564001811e002c00384f3215a00042f3804309de048c5e48350800342c4021808f17ce002c00384f31dfe00b485782cd05be0002016c08f000e0ab40058043011e2f9c2f381bb000e13cc7f390ad09de027408c864b005a42cc39486431545048e2f28122826310147a1412d8116023a084c043000e075c0ea8281042a0422093c08f022b010c08a80148247093464f4115842e11fa082c775035103ae3ad908681b30cec83e40a5861e147c024904305f6421409a80b102863d0a044c4ef001a08640df80d90bc2086430b817516ea06b2038c07f020a101c17585650149018e0068de5013203aa006c0430bb2048440480630112024400681152132407c84e80711fc50456012804d01d502260318121101202247cc8003001902260318089000609fc80f408983660224811902b195604547e040898242018c2ec8043011242648508787213902261cf802501120042031c0630242202403681c50b96175c12c8ef1021e2272054c0a9047501b60368f7480c7048c09085cb10121764031800d023e3bfc7818f070f0e3bc2031c1210362071404e8215101200343f78f2f00c602ec00b90d08247048440485d90bae42d48128f9f024642b40388fe88247175c09085d9216a20247cf90250086172404890b9061e272c1a482fa8243100c80c85d9210a04840489089061e06647ea41218242100c83e8b072101048620185c71a1e3e3413f9018818b03140e8410196ea185a073c1190202072a027c05f009d036e172823c80270584009815a8057012400cc02b2089003600685d90bae02848a7884b0031030e0e981d1000a324415a4095842a32440e8408d81ce0252036c08d031201b2046c08d1f4204ac04a800d02410236061801f0cbe0232061c0c31662036c7b78199060e30f41718f2281b706d48cf81c50fde100c7c6870d02460c3c0cc82fb1ed2) (q (ReplayFast.packedGroup 6 0x5c23f80ab00120a6400881e700324402006c001001a000c277800b00ea173c01b802c801b001c001800100160ddc1bf8baf063a05bc03a400780060004005809d06ee0854002847f002a01d40108b2f04c6321414185ab08ca0202002c00106fe000c277800b1012172c07780748007000427780030bc208642eb847f000a09340ba8007007a09840fa83650075001e2eb804316ea293c20540058002000c10c84ef05da11642db823c800700042778003165e001c002801d001a2ad40bb80130426073c14c823d00330c1c0b2401384c237e2006c007000200740128003165e002c0068f9b00ba3d6c76e811f1eb1003600e802500c201940578ed504123c6a003c0010006001c2e38317047a085418380c4800f0004001800706fe06bc15e80da800f000418b80038002000c13185cf005a07040194003849e002c01a81931f35000600180012101000e001800b00b641fa001c00720f90006001907d0036003484286550006002c83f8001006210347c6801300c200ac7a1824f0bb2005c1388baf0126006405c8df88027003484286550025006e80c800b20fe019c0b1802721110036001802b001a196c8448659001641fc2148a21210d004e005803920fd0036005907f074206c4018879b1f1a008c0a984b5003e125477c86131fa9002e00d800b02063794514800c8017002c00980412032002c009801b008e4224017908510ae10341288241007e08ea017c0410016004c00d802f0a764062020c00b002604c2000c00101c900fe00080968077000402a4039800201e2018c001013d00be0008050805b0004923402780020e32011c001145d007e000848e80230004008401b80164204009c01b011e13bc0df80130112010c0184013803e023c00d810d002a13bc0098023005a2e3c0678026805b01cc0df80e90082023438f8fa1038621b40368f1b1aba3eb4386862b222e18a2011c08f013201040314013811e007c00d810d002a008c018802d00263e72016c039011d008e00f808f003604340318027004606c2013c001011e0054277839f005d008e7d4806b1e5d007e00d808f000618342218141004e109c12a8063011201a200dc001011e0034018837f042a006c01284430282298c0268ab700fa015200dc08f001a28a42e585d70036004e84c90ad023e3bfa005c001003e023c00981c50fde002c0268017049e02ec054400b88e6023c00985d70046002c0d891572316171c00688090bb2172403f85130a6e14b460280fd0b721374022807b01bd004e000802308e6023c277810d005a004c01880711d8e00de0108b2f0382093427d803c8027023c011803f0026043410a8037007500fe00980230e9a2c1c7cc40138002023c0868023073e0264031807f0062144c296837706fe08540c1803f05c217940618a93046e004a01fc03f0051010e10a85e1020100fe02e8f4b186a3d52016c08f021a008c1cf8c61005a2e3c0418063007500b6047809d00460e7c630810d002a13bc2e686cb00c600ec1bb802104c600b201dc07f1f46144c0258f988073085401bc263006705bc03e81f2805f00849238b2f04c6070427d802d9432321421a80f08047023c30684430282109c12a80230256018c04480a2804700040478025009a00b40378023004d00b630680631ee9009e0008025009a050422185e700620dfc04a8ab7046e0152011c001004a3b240a082550886109c2eb800d039200c453182d1016d007e0038b0720f9006e4048f9c80330014064400f835a023a005cc0d0019001e00080070016144c8d284090ebe109c2068f8d0092410c5e18ef9001e08ec12a80d51e860384059822d2105003e120824f034a3d0a005c0032102002c0079089020602c461e801b2109003e00083c10092410c0908de48017002c687805880173d0c00590190bbe420c2e68fd5001e0c1c17e400f8006420411f823d04aa090405281c301364222005c5df2106178c84385cd0d96422400580bd047d002e2f185cd0d9642241039086800f000c840907f000e171c2e685e3210e01248218de51e8601841f8907f0006062480c851300720c6c0608b5d0e0d001e83f80070046086a003c001004e3be4001908120fe0e74024904315ca3d0c0308fd50396021408c87990072037402b4001880600dc000907f003e00b484385e300ed0006000847301ea007c01b802d0806421c2f180190086003c005800707ea029c0178039022202147c6806100923d0c821847f0156093c66b80bf016900be2018037003e00cc016c403006e00b40008c1f210a0b34261839b021600bc0508653229e11e43759088806f007c0008473011e179c07a8037042a00c2016c03b007e00b400c805e807f100c04780190092412a016c4030032420c01680192172007c1668001098600640218b4b216a27cc7f4402d807600b4047403b88060064841402d80020b342618663003e179c01b8215003200c4812401f803e00b400c909a805f000426180430b421254065402d8806007c83e808f005a007c000802f2142010c2618c1f074a08a4668909d05321b1424a86530d1100be00f8001005e023c01f802d805a427a017c01f080641f200fc03b005e007a01dc0010982006401d804f00a62efc04590b5169a3fa2045c1250001014e0008f030b42126c775404f8002023c021804e8077) (ReplayFast.packedGroup 1 0x4030052040c000800b09de000c00380091012172c002800f00ea093c00b808718b50026000800d049e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41674 : (runProg 6 (evenMask 217) (s41674,get4 s41674 0) p41674).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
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
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h11 h25 h34 h50 h51 h54 h55 h57 h69 h74 h75 h85 h89 h98 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u54 (R u49 Z2682 49) 54) 55)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s41674 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3617,(R Z7275 u74 74),(R u1 Z14 1)⟩,⟨Z992,Z4751,Z992,Z992⟩,⟨(R Z1897 u53 53),Z5557,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2665,(R (R (R Z6195 u34 34) u74 74) u98 98),Z2665,Z2665⟩⟩,⟨⟨Z287,Z3825,(R (R Z7590 u34 34) u98 98),Z287⟩,⟨(R u96 Z1238 96),Z4984,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2116,Z5681,Z2116,Z2116⟩,⟨Z2992,(R (R Z6540 u34 34) u98 98),Z2992,Z2992⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4123,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1457 96),Z5164,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2274 112),Z5798,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3152 u117 117),(R (R Z6842 u34 34) u98 98),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z721,Z4499,Z721,Z721⟩,⟨(R u96 Z1649 96),Z5345,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2407 48),(R Z5964 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3378,Z7082,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3665,(R (R Z7445 u34 34) u98 98),(R u65 Z126 65)⟩,⟨Z1024,Z4821,Z1024,Z1024⟩,⟨(R Z1974 u118 118),Z5582,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u54 Z2748 54),(R (R Z6312 u34 34) u98 98),(R u54 Z2748 54),(R u54 Z2748 54)⟩⟩,⟨⟨Z308,Z3861,(R (R Z7740 u34 34) u98 98),Z308⟩,⟨(R u25 Z1314 25),Z5052,(R u25 Z1314 25),(R u25 Z1314 25)⟩,⟨Z2159,Z5705,Z2159,Z2159⟩,⟨Z3030,Z6580,Z3030,Z3030⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z4195,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R u32 Z1520 32),Z5213,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2315,Z5824,Z2315,Z2315⟩,⟨Z3207,Z6895,Z3207,Z3207⟩⟩,⟨⟨Z777,Z4579,Z777,Z777⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5378,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2466 48),Z6026,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3424,(R (R Z7134 u34 34) u98 98),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z180,Z3716,Z7488,Z180⟩,⟨Z1095,Z4879,Z1095,Z1095⟩,⟨(R Z2024 u119 119),Z5612,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2840,(R (R Z6364 u34 34) u98 98),Z2840,Z2840⟩⟩,⟨⟨Z336,Z3880,Z7770,Z336⟩,⟨(R u25 (R u11 Z1363 11) 25),Z5069,(R u25 (R u11 Z1363 11) 25),(R u25 (R u11 Z1363 11) 25)⟩,⟨(R u11 Z2204 11),Z5738,(R u11 Z2204 11),(R u11 Z2204 11)⟩,⟨Z3050,Z6648,Z3050,Z3050⟩⟩,⟨⟨(R Z639 u9 9),Z4259,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1559 96),Z5263,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2342,Z5848,Z2342,Z2342⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6956,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z921,Z4648,Z921,Z921⟩,⟨Z1813,Z5409,Z1813,Z1813⟩,⟨(R u112 Z2485 112),Z6092,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3462,(R (R (R Z7192 u34 34) u74 74) u98 98),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3773,Z7536,(R u1 Z201 1)⟩,⟨(R u85 Z1185 85),Z4921,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u112 Z2061 112),Z5649,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2958,Z6420,Z2958,Z2958⟩⟩,⟨⟨Z380,Z4055,Z380,Z380⟩,⟨(R u32 Z1419 32),Z5133,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2239 u75 75),Z5765,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3104,Z6729,Z3104,Z3104⟩⟩,⟨⟨(R Z669 u69 69),Z4383,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1602 96),Z5293,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2364 48),Z5868,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3325,(R Z7038 u74 74),Z3325,Z3325⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4711,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1852,Z5505,Z1852,Z1852⟩,⟨(R u113 Z2605 113),Z6142,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3512,(R Z7226 u74 74),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3642,Z7398,(R u65 Z23 65)⟩,⟨Z1004,Z4769,Z1004,Z1004⟩,⟨(R (R Z1922 u69 69) u117 117),Z5561,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2669,(R Z6204 u74 74),Z2669,Z2669⟩⟩,⟨⟨Z291,Z3848,(R (R Z7596 u34 34) u98 98),Z291⟩,⟨(R u96 Z1245 96),Z4992,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2128,Z5685,Z2128,Z2128⟩,⟨Z2996,(R (R Z6544 u34 34) u98 98),Z2996,Z2996⟩⟩,⟨⟨(R u11 Z519 11),Z4148,(R u11 Z519 11),(R u11 Z519 11)⟩,⟨(R u25 Z1472 25),Z5184,(R u25 Z1472 25),(R u25 Z1472 25)⟩,⟨(R u112 Z2281 112),Z5803,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3157 u117 117),Z6854,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R u11 Z736 11),Z4519,(R u11 Z736 11),(R u11 Z736 11)⟩,⟨(R u96 Z1653 96),Z5357,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2428 112),(R (R Z5989 u34 34) u98 98),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3388,Z7093,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z158,Z3683,(R (R Z7451 u34 34) u98 98),Z158⟩,⟨Z1031,Z4843,Z1031,Z1031⟩,⟨(R u55 Z1989 55),Z5586,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R u54 (R (R Z2755 u50 50) u53 53) 54),Z6320,(R u54 (R (R Z2755 u50 50) u53 53) 54),(R u54 (R (R Z2755 u50 50) u53 53) 54)⟩⟩,⟨⟨Z315,Z3866,(R (R Z7746 u34 34) u98 98),Z315⟩,⟨Z1327,Z5057,Z1327,Z1327⟩,⟨(R Z2183 u98 98),Z5713,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3035,Z6600,Z3035,Z3035⟩⟩,⟨⟨(R Z617 u74 74),Z4211,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1531 32),Z5231,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2328,Z5828,Z2328,Z2328⟩,⟨(R u55 Z3222 55),(R (R (R Z6907 u34 34) u74 74) u98 98),(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4607,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5388,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2473 112),Z6042,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3430,Z7138,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z184,Z3756,Z7494,Z184⟩,⟨(R u85 Z1122 85),Z4893,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2030,Z5624,Z2030,Z2030⟩,⟨(R (R Z2887 u118 118) u119 119),Z6376,(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩⟩,⟨⟨(R Z347 u69 69),Z3975,Z7817,(R Z347 u69 69)⟩,⟨(R u25 (R u11 Z1374 11) 25),Z5077,(R u25 (R u11 Z1374 11) 25),(R u25 (R u11 Z1374 11) 25)⟩,⟨(R u11 Z2209 11),Z5743,(R u11 Z2209 11),(R u11 Z2209 11)⟩,⟨Z3061,Z6670,Z3061,Z3061⟩⟩,⟨⟨Z645,Z4299,Z645,Z645⟩,⟨(R u32 Z1573 32),Z5269,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2346,Z5853,Z2346,Z2346⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6969,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z925,Z4675,Z925,Z925⟩,⟨Z1818,Z5417,Z1818,Z1818⟩,⟨(R u113 Z2508 113),(R Z6104 u74 74),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3489,(R Z7202 u74 74),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z247,Z3795,Z7543,Z247⟩,⟨(R Z1199 u119 119),Z4927,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u112 Z2070 112),Z5658,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2968 u50 50) u57 57),Z6428,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z400,Z4075,Z400,Z400⟩,⟨(R u32 Z1426 32),Z5139,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2243 48),Z5776,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3115,Z6747,Z3115,Z3115⟩⟩,⟨⟨Z677,Z4411,Z677,Z677⟩,⟨(R u96 Z1606 96),Z5304,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2378 112),Z5872,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3331,(R Z7047 u74 74),Z3331,Z3331⟩⟩,⟨⟨Z969,Z4719,Z969,Z969⟩,⟨(R Z1865 u98 98),Z5524,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R Z2626 u119 119),Z6160,(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3557,(R (R (R Z7251 u34 34) u74 74) u98 98),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3651,Z7404,(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z1015,Z4778,Z1015,Z1015⟩,⟨(R u54 Z1932 54),Z5565,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨Z2673,(R Z6228 u74 74),Z2673,Z2673⟩⟩,⟨⟨(R Z295 u69 69),Z3853,Z7611,(R Z295 u69 69)⟩,⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),Z5007,(R u25 (R (R Z1275 u9 9) u17 17) 25),(R u25 (R (R Z1275 u9 9) u17 17) 25)⟩,⟨Z2134,Z5695,Z2134,Z2134⟩,⟨Z3005,(R (R Z6560 u34 34) u98 98),Z3005,Z3005⟩⟩,⟨⟨(R u11 (R (R Z534 u3 3) u9 9) 11),Z4167,(R u11 (R (R Z534 u3 3) u9 9) 11),(R u11 (R (R Z534 u3 3) u9 9) 11)⟩,⟨(R Z1490 u21 21),Z5189,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2292,Z5811,Z2292,Z2292⟩,⟨(R u54 Z3167 54),(R Z6884 u74 74),(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨(R u11 Z742 11),Z4536,(R u11 Z742 11),(R u11 Z742 11)⟩,⟨(R u96 Z1657 96),Z5363,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2432 112),Z5994,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3397,Z7101,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3701,Z7459,(R (R Z162 u2 2) u3 3)⟩,⟨Z1039,Z4854,Z1039,Z1039⟩,⟨Z1999,Z5592,Z1999,Z1999⟩,⟨(R u55 Z2795 55),Z6328,(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨(R Z322 u3 3),Z3870,(R (R Z7752 u34 34) u98 98),(R Z322 u3 3)⟩,⟨(R (R Z1354 u74 74) u89 89),Z5061,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R (R Z2187 u74 74) u98 98),Z5723,(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨Z3042,Z6608,Z3042,Z3042⟩⟩,⟨⟨Z622,Z4227,Z622,Z622⟩,⟨(R u32 Z1535 32),Z5241,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2333,Z5832,Z2333,Z2333⟩,⟨Z3234,(R Z6915 u74 74),Z3234,Z3234⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4623,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1798,Z5394,Z1798,Z1798⟩,⟨(R u112 Z2477 112),(R (R Z6064 u34 34) u98 98),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3437,Z7151,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z188,Z3761,Z7500,Z188⟩,⟨(R u85 Z1129 85),Z4901,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u48 Z2041 48),Z5635,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2921 113),Z6396,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z352 u69 69),Z4007,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1395,Z5097,Z1395,Z1395⟩,⟨Z2223,Z5747,Z2223,Z2223⟩,⟨Z3080,Z6710,Z3080,Z3080⟩⟩,⟨⟨Z654,Z4323,Z654,Z654⟩,⟨(R u32 Z1577 32),Z5280,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2350 48),Z5858,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3317,(R (R Z6995 u34 34) u98 98),Z3317,Z3317⟩⟩,⟨⟨(R Z931 u81 81),Z4687,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1828,Z5476,Z1828,Z1828⟩,⟨(R u113 Z2518 113),Z6118,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3496,(R Z7208 u74 74),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z262,Z3813,Z7549,Z262⟩,⟨(R u32 Z1215 32),Z4936,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2076 112),Z5666,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2983,Z6444,Z2983,Z2983⟩⟩,⟨⟨Z405,Z4091,Z405,Z405⟩,⟨(R u96 Z1440 96),Z5144,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2253 48),Z5784,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z6783 u34 34) u98 98),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z694,Z4455,Z694,Z694⟩,⟨(R u32 Z1629 32),Z5308,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2388 112),Z5930,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3339,Z7068,Z3339,Z3339⟩⟩,⟨⟨Z980,Z4731,Z980,Z980⟩,⟨Z1869,Z5537,Z1869,Z1869⟩,⟨Z2647,(R Z6174 u74 74),Z2647,Z2647⟩,⟨Z3566,(R Z7263 u74 74),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3656,(R (R Z7413 u34 34) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨Z1019,Z4785,Z1019,Z1019⟩,⟨Z1959,Z5574,Z1959,Z1959⟩,⟨Z2677,Z6300,Z2677,Z2677⟩⟩,⟨⟨Z300,Z3857,(R (R Z7734 u34 34) u98 98),Z300⟩,⟨Z1307,Z5040,Z1307,Z1307⟩,⟨Z2142,Z5701,Z2142,Z2142⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z6568 u34 34) u98 98),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u11 Z567 11),Z4179,(R u11 Z567 11),(R u11 Z567 11)⟩,⟨(R u85 Z1507 85),Z5198,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2310,Z5815,Z2310,Z2310⟩,⟨Z3190,(R (R Z6891 u34 34) u98 98),Z3190,Z3190⟩⟩,⟨⟨(R Z772 u75 75),Z4559,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5370,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u112 Z2436 112),Z6006,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3417,(R (R Z7128 u34 34) u98 98),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z173,Z3708,Z7477,Z173⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4874,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z2014,Z5601,Z2014,Z2014⟩,⟨(R u55 (R (R Z2808 u51 51) u53 53) 55),Z6344,(R u55 (R (R Z2808 u51 51) u53 53) 55),(R u55 (R (R Z2808 u51 51) u53 53) 55)⟩⟩,⟨⟨Z332,Z3875,(R (R Z7758 u34 34) u98 98),Z332⟩,⟨(R (R Z1358 u74 74) u89 89),Z5065,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u11 Z2198 11),Z5729,(R u11 Z2198 11),(R u11 Z2198 11)⟩,⟨Z3046,Z6628,Z3046,Z3046⟩⟩,⟨⟨Z632,Z4239,Z632,Z632⟩,⟨(R u96 Z1549 96),Z5252,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2338,Z5836,Z2338,Z2338⟩,⟨Z3260,Z6939,Z3260,Z3260⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4635,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1809,Z5404,Z1809,Z1809⟩,⟨(R u112 Z2481 112),Z6076,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3447,Z7170,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z192,Z3765,(R (R Z7525 u34 34) u98 98),Z192⟩,⟨(R u55 Z1168 55),Z4910,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R u48 Z2048 48),Z5644,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2933 113),(R (R Z6412 u34 34) u98 98),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z374,Z4031,Z374,Z374⟩,⟨(R (R Z1409 u75 75) u89 89),Z5125,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2232,Z5757,Z2232,Z2232⟩,⟨Z3099,Z6718,Z3099,Z3099⟩⟩,⟨⟨Z663,Z4355,Z663,Z663⟩,⟨(R u32 Z1582 32),Z5287,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2360 48),Z5862,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3321,Z7001,Z3321,Z3321⟩⟩,⟨⟨Z936,Z4699,Z936,Z936⟩,⟨(R Z1842 u34 34),Z5498,(R Z1842 u34 34),(R Z1842 u34 34)⟩,⟨(R u113 Z2557 113),Z6134,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3503,(R Z7219 u74 74),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3821,Z7556,(R Z269 u2 2)⟩,⟨(R u96 Z1229 96),Z4942,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5674,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2988,(R (R Z6534 u34 34) u98 98),Z2988,Z2988⟩⟩,⟨⟨Z472,Z4107,Z472,Z472⟩,⟨(R u96 Z1450 96),Z5151,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2260 48),Z5789,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3141,(R (R Z6808 u34 34) u98 98),Z3141,Z3141⟩⟩,⟨⟨Z706,Z4479,Z706,Z706⟩,⟨(R u96 Z1645 96),Z5330,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2403 48),Z5956,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3357,Z7075,Z3357,Z3357⟩⟩,⟨⟨(R Z986 u81 81),Z4745,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1886,Z5547,Z1886,Z1886⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6182 u74 74),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3613,(R Z7269 u74 74),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z3618,(R Z7276 u74 74),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨Z993,Z4756,Z993,Z993⟩,⟨Z1899,Z5558,Z1899,Z1899⟩,⟨Z2666,(R (R (R Z6196 u34 34) u74 74) u98 98),Z2666,Z2666⟩⟩,⟨⟨Z288,Z3830,(R (R Z7591 u34 34) u98 98),Z288⟩,⟨(R u96 Z1241 96),Z4985,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2121,Z5682,Z2121,Z2121⟩,⟨Z2993,(R (R Z6541 u34 34) u98 98),Z2993,Z2993⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4124,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1458 96),Z5173,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2275 112),Z5799,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3153 u117 117),(R (R Z6845 u34 34) u98 98),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R Z723 u74 74),Z4503,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1650 96),Z5353,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2408 48),Z5970,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3382,(R (R Z7085 u34 34) u98 98),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3668,(R (R Z7446 u34 34) u98 98),(R u65 Z127 65)⟩,⟨Z1025,Z4822,Z1025,Z1025⟩,⟨(R (R Z1975 u98 98) u118 118),Z5583,(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R u54 Z2749 54),Z6314,(R u54 Z2749 54),(R u54 Z2749 54)⟩⟩,⟨⟨Z309,Z3862,(R (R Z7741 u34 34) u98 98),Z309⟩,⟨(R u25 Z1315 25),Z5053,(R u25 Z1315 25),(R u25 Z1315 25)⟩,⟨(R Z2162 u34 34),Z5706,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3031,Z6592,Z3031,Z3031⟩⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z4199,(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,⟨(R u32 Z1521 32),Z5217,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2316,Z5825,Z2316,Z2316⟩,⟨(R Z3208 u118 118),Z6900,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4583,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1765,Z5381,Z1765,Z1765⟩,⟨(R u48 Z2467 48),Z6030,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3425,(R (R Z7135 u34 34) u98 98),Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z181,Z3719,(R (R Z7491 u34 34) u98 98),Z181⟩,⟨(R u54 Z1113 54),Z4880,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨Z2025,Z5613,Z2025,Z2025⟩,⟨(R u55 (R u54 Z2841 54) 55),Z6368,(R u55 (R u54 Z2841 54) 55),(R u55 (R u54 Z2841 54) 55)⟩⟩,⟨⟨Z343,Z3881,Z7797,Z343⟩,⟨(R u25 Z1371 25),Z5070,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨(R u11 Z2205 11),Z5739,(R u11 Z2205 11),(R u11 Z2205 11)⟩,⟨Z3051,Z6652,Z3051,Z3051⟩⟩,⟨⟨(R Z640 u9 9),Z4275,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1560 96),Z5265,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2343,Z5849,Z2343,Z2343⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z6961 u34 34) u98 98),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z922,Z4651,Z922,Z922⟩,⟨Z1814,Z5413,Z1814,Z1814⟩,⟨(R u112 Z2487 112),Z6096,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3465,(R Z7193 u74 74),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3774,Z7538,(R u1 Z205 1)⟩,⟨(R u85 Z1186 85),Z4924,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u112 Z2064 112),Z5651,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2959,Z6422,Z2959,Z2959⟩⟩,⟨⟨Z382,Z4059,Z382,Z382⟩,⟨(R u32 Z1420 32),Z5134,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2240 u75 75),Z5766,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3105,(R (R Z6738 u34 34) u98 98),Z3105,Z3105⟩⟩,⟨⟨(R Z670 u69 69),Z4391,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1603 96),Z5298,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2375 112),Z5869,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3326,(R Z7040 u74 74),Z3326,Z3326⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4712,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1853,Z5506,Z1853,Z1853⟩,⟨(R u113 Z2615 113),Z6144,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3528,(R (R (R Z7248 u34 34) u74 74) u98 98),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3644,(R (R Z7401 u34 34) u98 98),(R u65 Z25 65)⟩,⟨Z1005,Z4772,Z1005,Z1005⟩,⟨(R (R Z1923 u69 69) u117 117),Z5562,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2670,(R Z6208 u74 74),Z2670,Z2670⟩⟩,⟨⟨Z292,Z3849,Z7606,Z292⟩,⟨(R u96 Z1247 96),Z4996,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2130,Z5689,Z2130,Z2130⟩,⟨Z2997,(R (R Z6546 u34 34) u98 98),Z2997,Z2997⟩⟩,⟨⟨(R u11 Z522 11),Z4151,(R u11 Z522 11),(R u11 Z522 11)⟩,⟨(R u25 Z1473 25),Z5185,(R u25 Z1473 25),(R u25 Z1473 25)⟩,⟨(R u112 Z2285 112),Z5805,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3158,Z6857,Z3158,Z3158⟩⟩,⟨⟨(R u11 Z737 11),Z4523,(R u11 Z737 11),(R u11 Z737 11)⟩,⟨(R u96 Z1654 96),Z5359,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2429 112),(R (R Z5990 u34 34) u98 98),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3393,Z7094,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z159,Z3694,(R (R Z7452 u34 34) u98 98),Z159⟩,⟨Z1036,Z4845,Z1036,Z1036⟩,⟨Z1990,Z5588,Z1990,Z1990⟩,⟨(R u54 (R (R Z2756 u50 50) u53 53) 54),Z6322,(R u54 (R (R Z2756 u50 50) u53 53) 54),(R u54 (R (R Z2756 u50 50) u53 53) 54)⟩⟩,⟨⟨Z316,Z3867,(R (R Z7747 u34 34) u98 98),Z316⟩,⟨Z1333,Z5058,Z1333,Z1333⟩,⟨(R (R Z2184 u74 74) u98 98),Z5714,(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨Z3037,Z6602,Z3037,Z3037⟩⟩,⟨⟨Z618,Z4215,Z618,Z618⟩,⟨(R u32 Z1532 32),Z5235,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2329,Z5829,Z2329,Z2329⟩,⟨(R u55 Z3225 55),(R Z6909 u74 74),(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4615,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5389,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2474 112),Z6044,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3433,Z7139,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z185,Z3758,Z7495,Z185⟩,⟨(R u85 Z1124 85),Z4898,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u48 Z2035 48),Z5630,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z2888 u118 118) u119 119),Z6378,(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩⟩,⟨⟨(R Z348 u69 69),Z3983,Z7821,(R Z348 u69 69)⟩,⟨(R u25 Z1375 25),Z5078,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨Z2210,Z5744,Z2210,Z2210⟩,⟨Z3075,Z6672,Z3075,Z3075⟩⟩,⟨⟨Z647,Z4303,Z647,Z647⟩,⟨(R u32 Z1574 32),Z5271,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2347,Z5855,Z2347,Z2347⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z6992 u34 34) u98 98),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z926,Z4676,Z926,Z926⟩,⟨Z1824,Z5453,Z1824,Z1824⟩,⟨(R u113 Z2509 113),Z6110,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3491,(R (R (R Z7205 u34 34) u74 74) u98 98),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z249,Z3800,Z7544,Z249⟩,⟨(R u32 Z1203 32),Z4929,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2071 112),Z5659,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6438,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z401,Z4079,Z401,Z401⟩,⟨(R u32 Z1430 32),Z5141,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2247 48),Z5779,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3121,(R (R (R Z6754 u34 34) u74 74) u98 98),Z3121,Z3121⟩⟩,⟨⟨Z679,Z4415,Z679,Z679⟩,⟨(R u96 Z1607 96),Z5305,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2385 112),(R Z5887 u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3333,(R Z7050 u74 74),Z3333,Z3333⟩⟩,⟨⟨Z971,Z4720,Z971,Z971⟩,⟨(R Z1866 u98 98),Z5525,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2628,Z6164,Z2628,Z2628⟩,⟨Z3559,(R (R (R Z7254 u34 34) u74 74) u98 98),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3652,Z7408,(R u65 Z62 65)⟩,⟨Z1016,Z4779,Z1016,Z1016⟩,⟨(R u54 Z1934 54),Z5568,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2674,(R Z6232 u74 74),Z2674,Z2674⟩⟩,⟨⟨(R Z296 u69 69),Z3854,Z7615,(R Z296 u69 69)⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z5015,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨Z2135,Z5696,Z2135,Z2135⟩,⟨Z3006,(R (R Z6562 u34 34) u98 98),Z3006,Z3006⟩⟩,⟨⟨(R u11 (R (R Z536 u3 3) u9 9) 11),Z4171,(R u11 (R (R Z536 u3 3) u9 9) 11),(R u11 (R (R Z536 u3 3) u9 9) 11)⟩,⟨(R u85 Z1500 85),Z5192,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2295,Z5812,Z2295,Z2295⟩,⟨(R u54 Z3175 54),Z6886,(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨(R u11 Z743 11),Z4539,(R u11 Z743 11),(R u11 Z743 11)⟩,⟨(R u96 Z1658 96),Z5365,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2433 112),Z5996,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3399,Z7104,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3703,Z7468,(R (R Z163 u2 2) u3 3)⟩,⟨Z1040,Z4860,Z1040,Z1040⟩,⟨Z2004,Z5593,Z2004,Z2004⟩,⟨(R u55 Z2796 55),Z6340,(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨(R Z323 u3 3),Z3871,(R (R Z7753 u34 34) u98 98),(R Z323 u3 3)⟩,⟨(R Z1355 u89 89),Z5062,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R (R Z2188 u74 74) u98 98),Z5724,(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨Z3043,Z6618,Z3043,Z3043⟩⟩,⟨⟨Z626,Z4231,Z626,Z626⟩,⟨(R u96 Z1546 96),Z5242,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2334,Z5833,Z2334,Z2334⟩,⟨Z3250,Z6932,Z3250,Z3250⟩⟩,⟨⟨Z883,Z4627,Z883,Z883⟩,⟨Z1799,Z5395,Z1799,Z1799⟩,⟨(R u112 Z2478 112),Z6066,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3443,Z7152,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z189,Z3762,(R (R Z7522 u34 34) u98 98),Z189⟩,⟨(R Z1147 u118 118),Z4903,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u48 Z2044 48),Z5636,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2924 113),(R (R Z6409 u34 34) u98 98),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z353,Z4011,Z353,Z353⟩,⟨Z1404,Z5115,Z1404,Z1404⟩,⟨Z2226,Z5748,Z2226,Z2226⟩,⟨Z3081,Z6712,Z3081,Z3081⟩⟩,⟨⟨Z656,Z4335,Z656,Z656⟩,⟨(R u32 Z1578 32),Z5281,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2351 48),Z5859,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3318,(R (R Z6998 u34 34) u98 98),Z3318,Z3318⟩⟩,⟨⟨(R Z932 u81 81),Z4691,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1839 u34 34),Z5480,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),Z6120,(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩,⟨Z3498,(R Z7213 u74 74),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z263,Z3816,Z7550,Z263⟩,⟨(R u32 Z1218 32),Z4938,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2083,Z5668,Z2083,Z2083⟩,⟨Z2984,Z6446,Z2984,Z2984⟩⟩,⟨⟨(R u65 Z450 65),Z4095,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1444 96),Z5145,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2254 48),Z5785,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3134,Z6787,Z3134,Z3134⟩⟩,⟨⟨Z695,Z4463,Z695,Z695⟩,⟨(R u32 Z1642 32),Z5309,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2389 112),Z5946,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3351,Z7069,Z3351,Z3351⟩⟩,⟨⟨(R Z983 u81 81),Z4732,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R Z1870 u98 98),Z5540,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2648,(R Z6176 u74 74),Z2648,Z2648⟩,⟨Z3589,(R Z7264 u74 74),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3658,Z7417,(R u65 Z115 65)⟩,⟨Z1021,Z4787,Z1021,Z1021⟩,⟨(R (R Z1971 u98 98) u118 118),Z5576,(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨Z2678,(R (R Z6309 u34 34) u98 98),Z2678,Z2678⟩⟩,⟨⟨Z302,Z3858,(R (R Z7735 u34 34) u98 98),Z302⟩,⟨(R u25 Z1310 25),Z5042,(R u25 Z1310 25),(R u25 Z1310 25)⟩,⟨Z2146,Z5702,Z2146,Z2146⟩,⟨(R (R Z3023 u51 51) u57 57),Z6570,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u11 Z573 11),Z4183,(R u11 Z573 11),(R u11 Z573 11)⟩,⟨(R u85 Z1512 85),Z5202,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2312,Z5816,Z2312,Z2312⟩,⟨Z3191,Z6892,Z3191,Z3191⟩⟩,⟨⟨(R Z773 u75 75),Z4567,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5374,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2437 112),Z6008,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3418,(R (R Z7129 u34 34) u98 98),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z174,Z3710,Z7478,Z174⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4875,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z2016,Z5603,Z2016,Z2016⟩,⟨(R u55 (R (R Z2809 u51 51) u53 53) 55),Z6348,(R u55 (R (R Z2809 u51 51) u53 53) 55),(R u55 (R (R Z2809 u51 51) u53 53) 55)⟩⟩,⟨⟨Z333,Z3876,(R (R Z7766 u34 34) u98 98),Z333⟩,⟨(R Z1359 u74 74),Z5066,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2201,Z5730,Z2201,Z2201⟩,⟨Z3047,Z6632,Z3047,Z3047⟩⟩,⟨⟨Z633,Z4243,Z633,Z633⟩,⟨(R u96 Z1556 96),Z5253,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2339,Z5837,Z2339,Z2339⟩,⟨(R Z3261 u119 119),Z6946,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4643,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1810,Z5405,Z1810,Z1810⟩,⟨(R u112 Z2482 112),Z6078,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3452,Z7171,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z193,Z3767,(R (R Z7528 u34 34) u98 98),Z193⟩,⟨(R u85 Z1175 85),Z4915,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u48 Z2050 48),Z5645,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2936 113),Z6414,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z377,Z4035,Z377,Z377⟩,⟨(R (R Z1410 u75 75) u89 89),Z5127,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨Z2236,Z5759,Z2236,Z2236⟩,⟨Z3100,(R (R Z6721 u34 34) u98 98),Z3100,Z3100⟩⟩,⟨⟨(R Z665 u69 69),Z4363,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1599 96),Z5288,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2361 48),Z5863,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3322,Z7010,Z3322,Z3322⟩⟩,⟨⟨Z941,Z4703,Z941,Z941⟩,⟨Z1843,Z5499,Z1843,Z1843⟩,⟨(R (R Z2574 u98 98) u118 118),Z6136,(R (R Z2574 u98 98) u118 118),(R (R Z2574 u98 98) u118 118)⟩,⟨Z3505,(R Z7220 u74 74),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3822,Z7566,(R Z270 u2 2)⟩,⟨(R u96 Z1232 96),Z4946,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2110,Z5677,Z2110,Z2110⟩,⟨Z2989,(R (R Z6535 u34 34) u98 98),Z2989,Z2989⟩⟩,⟨⟨Z475,Z4111,Z475,Z475⟩,⟨(R u96 Z1451 96),Z5152,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2261 48),Z5792,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3144,(R (R Z6839 u34 34) u98 98),Z3144,Z3144⟩⟩,⟨⟨(R Z718 u74 74),Z4483,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1646 96),Z5332,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2404 48),Z5958,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3359,Z7079,Z3359,Z3359⟩⟩,⟨⟨(R Z988 u81 81),Z4746,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1892 u53 53),Z5551,(R Z1892 u53 53),(R Z1892 u53 53)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6184 u74 74),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3614,(R Z7270 u74 74),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3619,(R Z7281 u74 74),(R u65 Z19 65)⟩,⟨Z999,Z4757,Z999,Z999⟩,⟨(R Z1919 u69 69),Z5559,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2667,(R Z6200 u74 74),Z2667,Z2667⟩⟩,⟨⟨Z289,Z3842,(R (R Z7594 u34 34) u98 98),Z289⟩,⟨(R u96 Z1242 96),Z4988,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2122,Z5683,Z2122,Z2122⟩,⟨Z2994,(R (R Z6542 u34 34) u98 98),Z2994,Z2994⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4143,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1463,Z5179,Z1463,Z1463⟩,⟨(R u112 Z2279 112),Z5800,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3155 u117 117),(R (R Z6846 u34 34) u98 98),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z724,Z4507,Z724,Z724⟩,⟨(R u96 Z1651 96),Z5354,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2410 48),Z5974,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3384,Z7087,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3670,(R (R Z7447 u34 34) u98 98),(R u65 Z130 65)⟩,⟨Z1027,Z4839,Z1027,Z1027⟩,⟨(R (R Z1976 u98 98) u118 118),Z5584,(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨(R u54 Z2750 54),Z6316,(R u54 Z2750 54),(R u54 Z2750 54)⟩⟩,⟨⟨Z310,Z3863,(R (R Z7742 u34 34) u98 98),Z310⟩,⟨(R u25 Z1316 25),Z5054,(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨Z2165,Z5707,Z2165,Z2165⟩,⟨Z3032,Z6596,Z3032,Z3032⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z4203,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u32 Z1522 32),Z5227,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2326,Z5826,Z2326,Z2326⟩,⟨(R Z3210 u118 118),(R Z6903 u74 74),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4587,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1770,Z5383,Z1770,Z1770⟩,⟨(R u48 Z2471 48),(R Z6034 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3427,(R (R Z7136 u34 34) u98 98),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z182,Z3733,Z7492,Z182⟩,⟨(R u54 Z1114 54),Z4882,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R Z2027 u119 119),Z5618,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u55 (R u54 Z2843 54) 55),Z6370,(R u55 (R u54 Z2843 54) 55),(R u55 (R u54 Z2843 54) 55)⟩⟩,⟨⟨Z345,Z3885,Z7801,Z345⟩,⟨(R u25 (R u11 Z1372 11) 25),Z5071,(R u25 (R u11 Z1372 11) 25),(R u25 (R u11 Z1372 11) 25)⟩,⟨(R u11 Z2207 11),Z5741,(R u11 Z2207 11),(R u11 Z2207 11)⟩,⟨Z3052,Z6664,Z3052,Z3052⟩⟩,⟨⟨(R Z643 u9 9),Z4283,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1561 96),Z5266,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2344,Z5850,Z2344,Z2344⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6963,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z923,Z4659,Z923,Z923⟩,⟨Z1815,Z5414,Z1815,Z1815⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),Z6100,(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3467,(R Z7196 u74 74),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3793,Z7539,(R u1 Z207 1)⟩,⟨(R u85 Z1188 85),Z4925,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u112 Z2065 112),Z5652,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2962,Z6424,Z2962,Z2962⟩⟩,⟨⟨Z391,Z4067,Z391,Z391⟩,⟨(R u32 Z1424 32),Z5137,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2241 u75 75),Z5767,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3108,Z6742,Z3108,Z3108⟩⟩,⟨⟨Z671,Z4399,Z671,Z671⟩,⟨(R u96 Z1604 96),Z5302,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2376 112),Z5870,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3327,(R (R (R Z7043 u34 34) u74 74) u98 98),Z3327,Z3327⟩⟩,⟨⟨Z967,Z4715,Z967,Z967⟩,⟨Z1854,Z5508,Z1854,Z1854⟩,⟨(R u113 Z2616 113),Z6148,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3553,(R (R (R Z7249 u34 34) u74 74) u98 98),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3647,Z7402,(R u65 Z27 65)⟩,⟨Z1008,Z4775,Z1008,Z1008⟩,⟨Z1924,Z5563,Z1924,Z1924⟩,⟨Z2671,(R Z6212 u74 74),Z2671,Z2671⟩⟩,⟨⟨Z293,Z3850,Z7609,Z293⟩,⟨Z1250,Z4997,Z1250,Z1250⟩,⟨Z2131,Z5692,Z2131,Z2131⟩,⟨Z2998,(R (R Z6548 u34 34) u98 98),Z2998,Z2998⟩⟩,⟨⟨(R u11 Z531 11),Z4155,(R u11 Z531 11),(R u11 Z531 11)⟩,⟨(R u25 Z1479 25),Z5186,(R u25 Z1479 25),(R u25 Z1479 25)⟩,⟨(R u112 Z2286 112),Z5807,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u54 Z3163 54),Z6863,(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨Z739,Z4531,Z739,Z739⟩,⟨(R u96 Z1655 96),Z5360,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2430 112),(R (R Z5991 u34 34) u98 98),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3394,(R (R Z7097 u34 34) u98 98),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z160,Z3697,Z7455,Z160⟩,⟨Z1037,Z4846,Z1037,Z1037⟩,⟨(R u55 Z1993 55),Z5589,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R u54 (R (R Z2757 u50 50) u53 53) 54),Z6324,(R u54 (R (R Z2757 u50 50) u53 53) 54),(R u54 (R (R Z2757 u50 50) u53 53) 54)⟩⟩,⟨⟨Z320,Z3868,(R (R Z7748 u34 34) u98 98),Z320⟩,⟨Z1348,Z5059,Z1348,Z1348⟩,⟨(R Z2185 u74 74),Z5720,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3038,Z6604,Z3038,Z3038⟩⟩,⟨⟨Z620,Z4219,Z620,Z620⟩,⟨(R u32 Z1533 32),Z5239,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2330,Z5830,Z2330,Z2330⟩,⟨(R u55 Z3226 55),(R Z6911 u74 74),(R u55 Z3226 55),(R u55 Z3226 55)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4619,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1796,Z5391,Z1796,Z1796⟩,⟨(R u112 Z2475 112),Z6050,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3434,Z7144,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z186,Z3759,Z7498,Z186⟩,⟨(R u85 Z1126 85),Z4899,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u48 Z2038 48),Z5633,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2890 u118 118) u119 119),Z6380,(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩⟩,⟨⟨(R Z349 u69 69),Z3995,Z7852,(R Z349 u69 69)⟩,⟨(R u25 (R u11 Z1376 11) 25),Z5083,(R u25 (R u11 Z1376 11) 25),(R u25 (R u11 Z1376 11) 25)⟩,⟨Z2217,Z5745,Z2217,Z2217⟩,⟨Z3077,Z6704,Z3077,Z3077⟩⟩,⟨⟨Z650,Z4311,Z650,Z650⟩,⟨(R u32 Z1575 32),Z5272,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2348,Z5856,Z2348,Z2348⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z6993 u34 34) u98 98),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z927,Z4679,Z927,Z927⟩,⟨Z1826,Z5459,Z1826,Z1826⟩,⟨(R u113 Z2512 113),Z6112,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3493,(R Z7206 u74 74),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z256,Z3810,Z7545,Z256⟩,⟨(R u32 Z1209 32),Z4931,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2073 112),Z5661,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6440,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z403,Z4083,Z403,Z403⟩,⟨(R u32 Z1431 32),Z5142,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2248 48),Z5780,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z6757 u74 74),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z680,Z4419,Z680,Z680⟩,⟨(R u96 Z1608 96),Z5306,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2386 112),(R (R Z5914 u34 34) u98 98),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3335,(R Z7051 u74 74),Z3335,Z3335⟩⟩,⟨⟨Z972,Z4723,Z972,Z972⟩,⟨(R Z1867 u98 98),Z5526,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2645,Z6166,Z2645,Z2645⟩,⟨Z3560,(R (R (R Z7255 u34 34) u74 74) u98 98),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3653,Z7409,(R u65 Z64 65)⟩,⟨Z1017,Z4780,Z1017,Z1017⟩,⟨(R u54 Z1940 54),Z5571,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨Z2675,Z6294,Z2675,Z2675⟩⟩,⟨⟨(R Z297 u69 69),Z3855,Z7630,(R Z297 u69 69)⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z5028,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨Z2136,Z5698,Z2136,Z2136⟩,⟨Z3009,(R (R Z6564 u34 34) u98 98),Z3009,Z3009⟩⟩,⟨⟨(R u11 (R (R Z538 u3 3) u9 9) 11),Z4172,(R u11 (R (R Z538 u3 3) u9 9) 11),(R u11 (R (R Z538 u3 3) u9 9) 11)⟩,⟨(R u85 Z1501 85),Z5194,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2303,Z5813,Z2303,Z2303⟩,⟨(R u54 Z3176 54),Z6887,(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨Z748,Z4547,Z748,Z748⟩,⟨Z1659,Z5368,Z1659,Z1659⟩,⟨(R u112 Z2434 112),Z5998,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3412,Z7105,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3704,Z7471,(R (R Z164 u2 2) u3 3)⟩,⟨Z1041,Z4862,Z1041,Z1041⟩,⟨Z2007,Z5594,Z2007,Z2007⟩,⟨(R u55 Z2797 55),Z6342,(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨(R Z326 u3 3),Z3872,(R (R Z7756 u34 34) u98 98),(R Z326 u3 3)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5063,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2189,Z5726,Z2189,Z2189⟩,⟨Z3044,Z6620,Z3044,Z3044⟩⟩,⟨⟨Z627,Z4235,Z627,Z627⟩,⟨(R u96 Z1547 96),Z5243,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2335,Z5834,Z2335,Z2335⟩,⟨(R Z3258 u119 119),Z6933,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z894,Z4631,Z894,Z894⟩,⟨Z1800,Z5396,Z1800,Z1800⟩,⟨(R u112 Z2479 112),Z6070,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3445,Z7160,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z190,Z3763,(R (R Z7523 u34 34) u98 98),Z190⟩,⟨Z1148,Z4904,Z1148,Z1148⟩,⟨(R u48 Z2045 48),Z5637,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2927 113),(R (R Z6410 u34 34) u98 98),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z354,Z4019,Z354,Z354⟩,⟨(R (R Z1407 u75 75) u89 89),Z5120,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2227,Z5749,Z2227,Z2227⟩,⟨Z3092,Z6713,Z3092,Z3092⟩⟩,⟨⟨Z657,Z4339,Z657,Z657⟩,⟨(R u32 Z1580 32),Z5283,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2352 48),Z5860,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3319,(R (R Z6999 u34 34) u98 98),Z3319,Z3319⟩⟩,⟨⟨(R Z933 u81 81),Z4695,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R Z1840 u34 34),Z5482,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u113 Z2550 113),(R (R Z6130 u34 34) u98 98),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3500,(R (R (R Z7217 u34 34) u74 74) u98 98),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z267,Z3818,Z7551,Z267⟩,⟨(R u32 Z1219 32),Z4939,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2107 u9 9) u57 57),Z5669,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2985,Z6448,Z2985,Z2985⟩⟩,⟨⟨(R (R (R Z455 u74 74) u75 75) u89 89),Z4099,(R (R (R Z455 u74 74) u75 75) u89 89),(R (R (R Z455 u74 74) u75 75) u89 89)⟩,⟨(R u96 Z1445 96),Z5146,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2255 48),Z5787,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3135,(R (R Z6796 u34 34) u98 98),Z3135,Z3135⟩⟩,⟨⟨Z697,Z4467,Z697,Z697⟩,⟨(R u96 Z1643 96),Z5310,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2390 112),Z5950,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3352,(R (R Z7072 u34 34) u98 98),Z3352,Z3352⟩⟩,⟨⟨(R Z984 u81 81),Z4735,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1871,Z5541,Z1871,Z1871⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6178 u74 74),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3591,(R Z7265 u74 74),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3660,Z7421,(R u65 Z117 65)⟩,⟨Z1022,Z4793,Z1022,Z1022⟩,⟨(R Z1972 u98 98),Z5580,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2679,(R (R Z6310 u34 34) u98 98),Z2679,Z2679⟩⟩,⟨⟨Z303,Z3859,(R (R Z7738 u34 34) u98 98),Z303⟩,⟨(R u25 Z1311 25),Z5047,(R u25 Z1311 25),(R u25 Z1311 25)⟩,⟨(R Z2157 u34 34),Z5703,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6572,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u11 Z574 11),Z4187,(R u11 Z574 11),(R u11 Z574 11)⟩,⟨(R Z1515 u89 89),Z5203,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2313,Z5819,Z2313,Z2313⟩,⟨(R Z3205 u118 118),Z6893,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z774,Z4572,Z774,Z774⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5376,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2457 48),Z6020,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3420,(R (R Z7130 u34 34) u98 98),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z177,Z3712,Z7486,Z177⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z4877,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z2018,Z5606,Z2018,Z2018⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),Z6350,(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩⟩,⟨⟨Z334,Z3878,(R (R Z7767 u34 34) u98 98),Z334⟩,⟨Z1360,Z5067,Z1360,Z1360⟩,⟨(R u11 Z2202 11),Z5731,(R u11 Z2202 11),(R u11 Z2202 11)⟩,⟨Z3048,Z6644,Z3048,Z3048⟩⟩,⟨⟨Z634,Z4247,Z634,Z634⟩,⟨(R u96 Z1557 96),Z5255,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2340,Z5841,Z2340,Z2340⟩,⟨(R Z3262 u119 119),(R (R Z6949 u34 34) u98 98),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4644,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1811,Z5407,Z1811,Z1811⟩,⟨(R u112 Z2483 112),Z6080,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3456,Z7172,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3769,(R (R Z7529 u34 34) u98 98),(R u1 Z195 1)⟩,⟨(R u85 Z1177 85),Z4916,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2053,Z5646,Z2053,Z2053⟩,⟨(R Z2942 u89 89),Z6416,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z378,Z4043,Z378,Z378⟩,⟨(R Z1411 u75 75),Z5129,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R Z2237 u75 75),Z5760,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3101,Z6723,Z3101,Z3101⟩⟩,⟨⟨(R Z666 u69 69),Z4367,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1600 96),Z5289,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2362 48),Z5864,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3323,Z7016,Z3323,Z3323⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4707,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1850,Z5501,Z1850,Z1850⟩,⟨(R u113 Z2603 113),Z6138,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3506,(R Z7221 u74 74),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3823,(R (R Z7588 u34 34) u98 98),(R Z272 u2 2)⟩,⟨(R u96 Z1235 96),Z4969,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2113,Z5679,Z2113,Z2113⟩,⟨Z2990,(R (R Z6536 u34 34) u98 98),Z2990,Z2990⟩⟩,⟨⟨Z478,Z4115,Z478,Z478⟩,⟨(R u96 Z1452 96),Z5160,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2269 112),Z5793,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3147,(R (R Z6840 u34 34) u98 98),Z3147,Z3147⟩⟩,⟨⟨(R Z719 u74 74),Z4487,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1647 96),Z5336,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2405 48),Z5960,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3372,Z7080,Z3372,Z3372⟩⟩,⟨⟨Z989,Z4747,Z989,Z989⟩,⟨(R Z1894 u53 53),Z5554,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2660,(R (R (R Z6193 u34 34) u74 74) u98 98),Z2660,Z2660⟩,⟨Z3615,(R Z7271 u74 74),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R Z7282 u74 74),(R u65 Z21 65)⟩,⟨Z1002,Z4763,Z1002,Z1002⟩,⟨(R (R Z1920 u69 69) u117 117),Z5560,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2668,(R Z6202 u74 74),Z2668,Z2668⟩⟩,⟨⟨Z290,Z3847,(R (R Z7595 u34 34) u98 98),Z290⟩,⟨(R u96 Z1244 96),Z4989,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2125,Z5684,Z2125,Z2125⟩,⟨Z2995,(R (R Z6543 u34 34) u98 98),Z2995,Z2995⟩⟩,⟨⟨(R u11 Z518 11),Z4147,(R u11 Z518 11),(R u11 Z518 11)⟩,⟨Z1466,Z5183,Z1466,Z1466⟩,⟨(R u112 Z2280 112),Z5801,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3156 u117 117),(R (R Z6847 u34 34) u98 98),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R u11 Z735 11),Z4511,(R u11 Z735 11),(R u11 Z735 11)⟩,⟨(R u96 Z1652 96),Z5355,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2411 48),Z5978,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3385,Z7088,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z141,Z3680,(R (R Z7450 u34 34) u98 98),Z141⟩,⟨Z1029,Z4840,Z1029,Z1029⟩,⟨Z1977,Z5585,Z1977,Z1977⟩,⟨(R u54 Z2754 54),Z6318,(R u54 Z2754 54),(R u54 Z2754 54)⟩⟩,⟨⟨Z314,Z3864,(R (R Z7745 u34 34) u98 98),Z314⟩,⟨(R u25 Z1317 25),Z5056,(R u25 Z1317 25),(R u25 Z1317 25)⟩,⟨Z2168,Z5712,Z2168,Z2168⟩,⟨Z3033,Z6598,Z3033,Z3033⟩⟩,⟨⟨(R Z616 u75 75),Z4207,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1523 32),Z5230,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2327,Z5827,Z2327,Z2327⟩,⟨Z3211,(R Z6904 u74 74),Z3211,Z3211⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4599,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5386,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2472 112),(R Z6036 u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3428,Z7137,Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z183,Z3737,Z7493,Z183⟩,⟨(R Z1116 u21 21),Z4884,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R Z2028 u119 119),Z5621,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u55 (R u54 Z2844 54) 55),Z6372,(R u55 (R u54 Z2844 54) 55),(R u55 (R u54 Z2844 54) 55)⟩⟩,⟨⟨Z346,Z3886,Z7806,Z346⟩,⟨(R u25 Z1373 25),Z5072,(R u25 Z1373 25),(R u25 Z1373 25)⟩,⟨(R u11 Z2208 11),Z5742,(R u11 Z2208 11),(R u11 Z2208 11)⟩,⟨Z3054,Z6668,Z3054,Z3054⟩⟩,⟨⟨(R Z644 u9 9),Z4291,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1572,Z5267,Z1572,Z1572⟩,⟨Z2345,Z5852,Z2345,Z2345⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6968,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z924,Z4671,Z924,Z924⟩,⟨Z1817,Z5416,Z1817,Z1817⟩,⟨(R u113 Z2506 113),(R Z6102 u74 74),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3488,(R Z7200 u74 74),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3794,Z7540,(R u1 Z212 1)⟩,⟨Z1191,Z4926,Z1191,Z1191⟩,⟨(R u112 Z2067 112),Z5657,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2965,Z6426,Z2965,Z2965⟩⟩,⟨⟨Z392,Z4071,Z392,Z392⟩,⟨(R u32 Z1425 32),Z5138,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2242,Z5775,Z2242,Z2242⟩,⟨Z3109,Z6746,Z3109,Z3109⟩⟩,⟨⟨Z676,Z4407,Z676,Z676⟩,⟨(R u96 Z1605 96),Z5303,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2377 112),Z5871,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3328,(R Z7045 u74 74),Z3328,Z3328⟩⟩,⟨⟨Z968,Z4716,Z968,Z968⟩,⟨Z1864,Z5513,Z1864,Z1864⟩,⟨(R u113 Z2617 113),Z6158,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3555,(R (R (R Z7250 u34 34) u74 74) u98 98),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3649,Z7403,(R u65 Z32 65)⟩,⟨Z1014,Z4776,Z1014,Z1014⟩,⟨(R u54 Z1927 54),Z5564,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2672,(R Z6224 u74 74),Z2672,Z2672⟩⟩,⟨⟨(R Z294 u69 69),Z3852,Z7610,(R Z294 u69 69)⟩,⟨(R u25 Z1255 25),Z5001,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨Z2133,Z5694,Z2133,Z2133⟩,⟨Z2999,(R (R Z6558 u34 34) u98 98),Z2999,Z2999⟩⟩,⟨⟨(R u11 (R (R Z533 u3 3) u9 9) 11),Z4163,(R u11 (R (R Z533 u3 3) u9 9) 11),(R u11 (R (R Z533 u3 3) u9 9) 11)⟩,⟨(R u25 Z1485 25),Z5188,(R u25 Z1485 25),(R u25 Z1485 25)⟩,⟨(R u112 Z2287 112),Z5809,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u54 Z3166 54),Z6873,(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨(R u11 Z741 11),Z4535,(R u11 Z741 11),(R u11 Z741 11)⟩,⟨(R u96 Z1656 96),Z5362,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2431 112),(R (R Z5992 u34 34) u98 98),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3395,Z7099,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z161,Z3699,Z7458,Z161⟩,⟨Z1038,Z4848,Z1038,Z1038⟩,⟨(R u55 Z1996 55),Z5591,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R u54 (R (R Z2759 u50 50) u53 53) 54),Z6326,(R u54 (R (R Z2759 u50 50) u53 53) 54),(R u54 (R (R Z2759 u50 50) u53 53) 54)⟩⟩,⟨⟨(R Z321 u3 3),Z3869,(R (R Z7751 u34 34) u98 98),(R Z321 u3 3)⟩,⟨Z1351,Z5060,Z1351,Z1351⟩,⟨(R (R Z2186 u74 74) u98 98),Z5721,(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨Z3041,Z6606,Z3041,Z3041⟩⟩,⟨⟨Z621,Z4223,Z621,Z621⟩,⟨(R u32 Z1534 32),Z5240,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2332,Z5831,Z2332,Z2332⟩,⟨(R u55 Z3228 55),(R Z6914 u74 74),(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4620,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1797,Z5393,Z1797,Z1797⟩,⟨(R u112 Z2476 112),(R (R Z6062 u34 34) u98 98),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3436,Z7150,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z187,Z3760,Z7499,Z187⟩,⟨(R u85 Z1127 85),Z4900,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u48 Z2039 48),Z5634,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2892 u118 118),Z6392,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R Z350 u69 69),Z4003,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u11 Z1380 11),Z5091,(R u11 Z1380 11),(R u11 Z1380 11)⟩,⟨Z2218,Z5746,Z2218,Z2218⟩,⟨Z3078,Z6708,Z3078,Z3078⟩⟩,⟨⟨Z651,Z4315,Z651,Z651⟩,⟨(R u32 Z1576 32),Z5274,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2349 48),Z5857,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z6994 u34 34) u98 98),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z930 u81 81),Z4683,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1827,Z5473,Z1827,Z1827⟩,⟨(R u113 Z2513 113),Z6114,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3495,(R Z7207 u74 74),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z261,Z3811,Z7546,Z261⟩,⟨(R u32 Z1212 32),Z4932,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2074 112),Z5662,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2978,Z6442,Z2978,Z2978⟩⟩,⟨⟨Z404,Z4087,Z404,Z404⟩,⟨(R u32 Z1432 32),Z5143,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2249 48),Z5783,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z6762 u74 74),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z689,Z4423,Z689,Z689⟩,⟨(R u32 Z1628 32),Z5307,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2387 112),Z5918,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3337,(R Z7052 u74 74),Z3337,Z3337⟩⟩,⟨⟨Z979,Z4727,Z979,Z979⟩,⟨(R Z1868 u98 98),Z5529,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2646,Z6168,Z2646,Z2646⟩,⟨Z3561,(R (R (R Z7256 u34 34) u74 74) u98 98),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3654,Z7410,(R u65 Z67 65)⟩,⟨Z1018,Z4783,Z1018,Z1018⟩,⟨Z1954,Z5573,Z1954,Z1954⟩,⟨Z2676,Z6298,Z2676,Z2676⟩⟩,⟨⟨(R Z298 u69 69),Z3856,(R (R Z7733 u34 34) u98 98),(R Z298 u69 69)⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z5030,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨Z2139,Z5700,Z2139,Z2139⟩,⟨Z3018,(R (R Z6566 u34 34) u98 98),Z3018,Z3018⟩⟩,⟨⟨Z565,Z4175,Z565,Z565⟩,⟨(R u85 Z1506 85),Z5196,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2304,Z5814,Z2304,Z2304⟩,⟨Z3181,Z6888,Z3181,Z3181⟩⟩,⟨⟨(R Z771 u75 75),Z4551,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5369,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2435 112),Z6002,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3413,Z7106,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3706,Z7472,(R (R Z165 u2 2) u3 3)⟩,⟨(R u85 Z1070 85),Z4865,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z2010,Z5596,Z2010,Z2010⟩,⟨(R u55 Z2807 55),Z6343,(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨Z331,Z3874,(R (R Z7757 u34 34) u98 98),Z331⟩,⟨(R (R Z1357 u74 74) u89 89),Z5064,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u11 Z2193 11),Z5727,(R u11 Z2193 11),(R u11 Z2193 11)⟩,⟨Z3045,Z6624,Z3045,Z3045⟩⟩,⟨⟨Z628,Z4236,Z628,Z628⟩,⟨(R u96 Z1548 96),Z5248,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2336,Z5835,Z2336,Z2336⟩,⟨(R Z3259 u119 119),(R (R Z6936 u34 34) u98 98),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4632,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1808,Z5399,Z1808,Z1808⟩,⟨(R u112 Z2480 112),Z6074,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3446,Z7161,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z191,Z3764,(R (R Z7524 u34 34) u98 98),Z191⟩,⟨(R u55 Z1167 55),Z4909,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u48 Z2047 48),Z5643,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2930 113),(R (R Z6411 u34 34) u98 98),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z365,Z4027,Z365,Z365⟩,⟨(R Z1408 u89 89),Z5122,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2229,Z5752,Z2229,Z2229⟩,⟨Z3093,(R Z6714 u74 74),Z3093,Z3093⟩⟩,⟨⟨Z660,Z4351,Z660,Z660⟩,⟨(R u32 Z1581 32),Z5286,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2359 48),Z5861,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3320,(R (R Z7000 u34 34) u98 98),Z3320,Z3320⟩⟩,⟨⟨(R Z934 u81 81),Z4696,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1841 u34 34),Z5492,(R Z1841 u34 34),(R Z1841 u34 34)⟩,⟨(R u113 Z2552 113),(R (R Z6132 u34 34) u98 98),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3501,(R Z7218 u74 74),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3820,Z7555,(R Z268 u2 2)⟩,⟨(R u32 Z1221 32),Z4940,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5671,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2986,(R (R Z6533 u34 34) u98 98),Z2986,Z2986⟩⟩,⟨⟨Z471,Z4103,Z471,Z471⟩,⟨(R u96 Z1446 96),Z5147,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2259 48),Z5788,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3138,Z6799,Z3138,Z3138⟩⟩,⟨⟨Z705,Z4475,Z705,Z705⟩,⟨(R u96 Z1644 96),Z5312,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2402 48),Z5954,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3355,Z7073,Z3355,Z3355⟩⟩,⟨⟨(R Z985 u81 81),Z4737,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1873,Z5543,Z1873,Z1873⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6180 u74 74),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3595,(R Z7266 u74 74),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3663,(R (R Z7444 u34 34) u98 98),(R u65 Z118 65)⟩,⟨Z1023,Z4816,Z1023,Z1023⟩,⟨(R (R Z1973 u98 98) u118 118),Z5581,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨Z2680,(R (R Z6311 u34 34) u98 98),Z2680,Z2680⟩⟩,⟨⟨Z304,Z3860,(R (R Z7739 u34 34) u98 98),Z304⟩,⟨(R u25 Z1313 25),Z5049,(R u25 Z1313 25),(R u25 Z1313 25)⟩,⟨(R Z2158 u34 34),Z5704,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z3028,Z6576,Z3028,Z3028⟩⟩,⟨⟨Z591,Z4191,Z591,Z591⟩,⟨Z1519,Z5211,Z1519,Z1519⟩,⟨Z2314,Z5823,Z2314,Z2314⟩,⟨(R Z3206 u118 118),Z6894,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R Z775 u75 75),Z4575,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5377,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2461 48),Z6024,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3422,(R (R Z7131 u34 34) u98 98),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z179,Z3715,Z7487,Z179⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z4878,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z2021,Z5610,Z2021,Z2021⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),(R (R Z6362 u34 34) u98 98),(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩⟩,⟨⟨Z335,Z3879,(R (R Z7768 u34 34) u98 98),Z335⟩,⟨(R u25 Z1362 25),Z5068,(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨Z2203,Z5733,Z2203,Z2203⟩,⟨Z3049,Z6646,Z3049,Z3049⟩⟩,⟨⟨Z638,Z4251,Z638,Z638⟩,⟨(R u96 Z1558 96),Z5257,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2341,Z5845,Z2341,Z2341⟩,⟨Z3264,Z6951,Z3264,Z3264⟩⟩,⟨⟨Z920,Z4647,Z920,Z920⟩,⟨Z1812,Z5408,Z1812,Z1812⟩,⟨(R u112 Z2484 112),Z6090,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3460,(R Z7189 u74 74),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3771,(R (R Z7530 u34 34) u98 98),(R u1 Z199 1)⟩,⟨Z1180,Z4917,Z1180,Z1180⟩,⟨(R u112 Z2058 112),Z5648,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2946,Z6418,Z2946,Z2946⟩⟩,⟨⟨Z379,Z4047,Z379,Z379⟩,⟨(R (R Z1412 u75 75) u89 89),Z5132,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨(R Z2238 u75 75),Z5764,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3103,Z6725,Z3103,Z3103⟩⟩,⟨⟨(R Z668 u69 69),Z4375,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1601 96),Z5291,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2363 48),Z5865,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3324,Z7036,Z3324,Z3324⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4708,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1851,Z5503,Z1851,Z1851⟩,⟨(R u113 Z2604 113),Z6140,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3510,(R Z7224 u74 74),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z285,Z3824,(R (R Z7589 u34 34) u98 98),Z285⟩,⟨(R u96 Z1236 96),Z4979,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2115,Z5680,Z2115,Z2115⟩,⟨Z2991,(R (R Z6538 u34 34) u98 98),Z2991,Z2991⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4119,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1456 96),Z5161,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2273 112),Z5794,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3150,(R (R Z6841 u34 34) u98 98),Z3150,Z3150⟩⟩,⟨⟨(R Z720 u74 74),Z4491,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1648 96),Z5339,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2406 48),(R Z5962 u74 74),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3375,Z7081,Z3375,Z3375⟩⟩,⟨⟨Z990,Z4749,Z990,Z990⟩,⟨(R Z1896 u53 53),Z5555,(R Z1896 u53 53),(R Z1896 u53 53)⟩,⟨Z2664,(R (R (R Z6194 u34 34) u74 74) u98 98),Z2664,Z2664⟩,⟨Z3616,(R Z7272 u74 74),Z3616,Z3616⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41674 ok41674)

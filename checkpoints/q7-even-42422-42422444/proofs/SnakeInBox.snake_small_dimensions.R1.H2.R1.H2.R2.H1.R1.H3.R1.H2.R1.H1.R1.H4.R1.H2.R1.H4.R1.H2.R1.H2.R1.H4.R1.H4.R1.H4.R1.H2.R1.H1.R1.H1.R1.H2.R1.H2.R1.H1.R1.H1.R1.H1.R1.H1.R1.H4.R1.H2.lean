import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s40290 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 3359023) (lf 8781532975879558823974) (lf 1204363)) (node (lf 131403519221903) (lf 9298140881439586730008) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306155323533) (lf 9371873831031705026614) (lf 130306155323533) (lf 130306155323533)) (node (lf 132506789159081) (lf 141303216980018) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 113810124972175) (lf 3473791) (lf 9076743947946906239044) (lf 113810124972175)) (node (lf 1107989974287310998) (lf 9372062967922403770396) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 120410953375891) (lf 9298113888429124780108) (lf 120410953375891) (lf 120410953375891)) (node (lf 62129722695729) (lf 1126035157578367094) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 118208171548823) (lf 1144046259834699888) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228341807) (lf 9150566932148176764958) (lf 4228341807) (lf 4228341807)) (node (lf 5973401685) (lf 725162012505718792) (lf 5973401685) (lf 5973401685)) (node (lf 1144050661371592886) (lf 8559928838321111941132) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1319057) (lf 5829873772398985314328) (lf 1319057) (lf 1319057)) (node (lf 1630279) (lf 8855256906177794457646) (lf 1630279) (lf 1630279)) (node (lf 6376087639) (lf 1044923633766301710) (lf 6376087639) (lf 6376087639)) (node (lf 69827243729007) (lf 7305793436785970806798) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 40134926082057) (lf 3424585) (lf 8781695105466144456742) (lf 40134926082057)) (node (lf 7583703085) (lf 7822131141761518780444) (lf 7583703085) (lf 7583703085)) (node (lf 7449862223) (lf 9298059835337991585850) (lf 7449862223) (lf 7449862223)) (node (lf 68726792233005) (lf 1071964474259128388) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 44531361898505) (lf 878297595049787416) (lf 8781695129655400267858) (lf 44531361898505)) (node (lf 16711622839) (lf 6715398556030482104350) (lf 16711622839) (lf 16711622839)) (node (lf 14832804051) (lf 9298140911126400680014) (lf 14832804051) (lf 14832804051)) (node (lf 16443662547) (lf 7305550239107557474312) (lf 16443662547) (lf 16443662547))) (node (node (lf 10330573028833030774792) (lf 7822122127965194256400) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12819226783) (lf 8043618178033072422952) (lf 12819226783) (lf 12819226783)) (node (lf 14564368537) (lf 1098966828892192776) (lf 14564368537) (lf 14564368537)) (node (lf 136905775554777) (lf 1044912086343630860) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1384489) (lf 7822131139562495524888) (lf 1384489) (lf 1384489)) (node (lf 57730333745223) (lf 9371864819434403758126) (lf 57730333745223) (lf 57730333745223)) (node (lf 14967038111) (lf 88520752775190) (lf 14967038111) (lf 14967038111)) (node (lf 140204310257855) (lf 9224317870850037137422) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 42333143965709) (lf 3375457) (lf 945864778902454322) (lf 42333143965709)) (node (lf 3624304691) (lf 8043564128240474112028) (lf 3624304691) (lf 3624304691)) (node (lf 8781650092566125265038) (lf 9150566947541339553850) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1080994218401956012) (lf 1157562556476244038) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 7674638256168252833928) (lf 927848736225869854) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8254873651) (lf 9371765731446508404766) (lf 8254873651) (lf 8254873651)) (node (lf 52232641470535) (lf 9371927891819419615318) (lf 52232641470535) (lf 52232641470535)) (node (lf 139104664576213) (lf 9002758780282980319240) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10478164998020239958028) (lf 9371657637358869921808) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1056817) (lf 9298239969427482083368) (lf 1056817) (lf 1056817)) (node (lf 8255135827) (lf 1157533965281181708) (lf 8255135827) (lf 8255135827)) (node (lf 139105067229371) (lf 8560235083095773691916) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 12416524425) (lf 7379481339386699038744) (lf 12416524425) (lf 12416524425)) (node (lf 114912455614601) (lf 7379517383576880857140) (lf 114912455614601) (lf 114912455614601)) (node (lf 663585) (lf 1125988427595989014) (lf 663585) (lf 663585)) (node (lf 3449251) (lf 882787994900512790) (lf 3449251) (lf 3449251)))) (node (node (node (lf 918820095555379338) (lf 3424633) (lf 1126027458379579442) (lf 918820095555379338)) (node (lf 30239992635415) (lf 9371783744745506291740) (lf 30239992635415) (lf 30239992635415)) (node (lf 16174948557) (lf 9298113886230101524552) (lf 16174948557) (lf 16174948557)) (node (lf 140203907735727) (lf 1157560359734657128) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 116560313385106) (lf 918844288233209928) (lf 116560313385106) (lf 116560313385106)) (node (lf 4094009373) (lf 9150485867354883948574) (lf 4094009373) (lf 4094009373)) (node (lf 135804653068499) (lf 9372081032898448162936) (lf 135804653068499) (lf 135804653068499)) (node (lf 69277286588502) (lf 9076680864566774104072) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 105014031999119) (lf 8043681215233716191248) (lf 105014031999119) (lf 105014031999119)) (node (lf 2105505) (lf 8043699245025388494892) (lf 2105505) (lf 2105505)) (node (lf 8389369941) (lf 1157507577135939598) (lf 8389369941) (lf 8389369941)) (node (lf 68727329366109) (lf 7748380186566983991310) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 15906349229) (lf 9298059816646293913624) (lf 15906349229) (lf 15906349229)) (node (lf 6040436812) (lf 9371900851529957670964) (lf 6040436812) (lf 6040436812)) (node (lf 9445732885817342951584) (lf 1157555957258895398) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3391773) (lf 9076870023447705403414) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 106505) (lf 3391797) (lf 8560181054193896308774) (lf 106505)) (node (lf 131404458745999) (lf 9298275989428408090648) (lf 131404458745999) (lf 131404458745999)) (node (lf 130306960629901) (lf 9298122883533751631926) (lf 130306960629901) (lf 130306960629901)) (node (lf 131957033337000) (lf 141304022384690) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 113811198697611) (lf 878287698908119056) (lf 9003074065242245660740) (lf 113811198697611)) (node (lf 1515577) (lf 6862945487022662680606) (lf 1515577) (lf 1515577)) (node (lf 8929206032956583854226) (lf 8855419052257054507084) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 111225898279995991730552880) (lf 6124949611188743929864) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 118209782145171) (lf 5756068777307456864272) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228309023) (lf 9298239963929923944478) (lf 4228309023) (lf 4228309023)) (node (lf 5973385289) (lf 882794046778015752) (lf 5973385289) (lf 5973385289)) (node (lf 66528440393817) (lf 7231799293808627335180) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1474728) (lf 7526974227183351070744) (lf 1474728) (lf 1474728)) (node (lf 5235081287) (lf 8043618181331607306286) (lf 5235081287) (lf 5235081287)) (node (lf 6376054863) (lf 1157554856136638478) (lf 6376054863) (lf 6376054863)) (node (lf 115457138711704186634747998) (lf 8781532962685419290638) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 110512261243017) (lf 3391821) (lf 9076861025044543668262) (lf 110512261243017)) (node (lf 11879702701) (lf 9150296715071022415900) (lf 11879702701) (lf 11879702701)) (node (lf 61029271330831) (lf 9150503897146556252218) (lf 61029271330831) (lf 61029271330831)) (node (lf 68177036410924) (lf 1157562556342026308) (lf 68177036410924) (lf 68177036410924))) (node (node (lf 82209907429036952849072140) (lf 963877532842246168) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416524441) (lf 8043564129339985739806) (lf 12416524441) (lf 12416524441)) (node (lf 14564368581) (lf 9372026966613175435342) (lf 14564368581) (lf 14564368581)) (node (lf 1126035163149394130) (lf 9002650693891923230728) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 14563877001) (lf 6346391609265000529936) (lf 14563877001) (lf 14563877001)) (node (lf 516157) (lf 7600959370658021179432) (lf 516157) (lf 516157)) (node (lf 1794139) (lf 1125988426656464904) (lf 1794139) (lf 1794139)) (node (lf 9445854497302006923448) (lf 1107962482066341900) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 89464347826477860678582280) (lf 9150296712871999160344) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 57730333745221) (lf 9150512897748741242926) (lf 57730333745221) (lf 57730333745221)) (node (lf 778333) (lf 1157533965952270358) (lf 778333) (lf 778333)) (node (lf 9445881521099197104318) (lf 9076870019049658892302) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 42334217805837) (lf 3490145) (lf 1098987168514752562) (lf 42334217805837)) (node (lf 1387141674337476658) (lf 6863008536317934354460) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 5436465169) (lf 9372026955618059157562) (lf 5436465169) (lf 5436465169)) (node (lf 69826572574799) (lf 1071972167417741345) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10537345171) (lf 927848737299611694) (lf 10537345171) (lf 10537345171)) (node (lf 137451705696443) (lf 7822257243650597011486) (lf 137451705696443) (lf 137451705696443)) (node (lf 47834326425623) (lf 9298276023513268551766) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905641074869) (lf 891787497708077064) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 990895282853224588) (lf 9371720687753653223440) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1564849) (lf 9372080988917983051816) (lf 1564849) (lf 1564849)) (node (lf 1126021967399051474) (lf 1157540562351046668) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 9372081034555501134042) (lf 6124994650483552600078) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 3959808045) (lf 7379508360984463310872) (lf 3959808045) (lf 3959808045)) (node (lf 128107132035269) (lf 7527172400960118521908) (lf 128107132035269) (lf 128107132035269)) (node (lf 1827025) (lf 882796790993436705) (lf 1827025) (lf 1827025)) (node (lf 3375377) (lf 1062931982679687190) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1171471) (lf 3539321) (lf 1099009158747635762) (lf 1171471)) (node (lf 65425170161687) (lf 8855355975473992138780) (lf 65425170161687) (lf 65425170161687)) (node (lf 16174948497) (lf 9150548940839411433544) (lf 16174948497) (lf 16174948497)) (node (lf 131407411798191) (lf 1157555961956515948) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 30238650343447) (lf 1135017070347386952) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685107373) (lf 9150503881753393463326) (lf 12685107373) (lf 12685107373)) (node (lf 135804116164759) (lf 141302814277665) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204444672243) (lf 9002902895471056437256) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 999887088878010510) (lf 8855364976076177129488) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1728707) (lf 9371864818334892130348) (lf 1728707) (lf 1728707)) (node (lf 8389369885) (lf 88520215904270) (lf 8389369885) (lf 8389369885)) (node (lf 114852675792889672658288700) (lf 9002758783581515202574) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3288719399) (lf 9298077831044803428376) (lf 3288719399) (lf 3288719399)) (node (lf 1679437) (lf 9298140896832749518900) (lf 1679437) (lf 1679437)) (node (lf 16242262210) (lf 1157562554328760358) (lf 16242262210) (lf 16242262210)) (node (lf 3359007) (lf 891803990382493734) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1677860873) (lf 3375425) (lf 9224263840848648126502) (lf 1677860873)) (node (lf 1071961176731410574) (lf 6346391615862070296604) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8707854109071898083468) (lf 9150666024534118629430) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040960235) (lf 1157533969039278148) (lf 16040960235) (lf 16040960235))) (node (node (lf 927837190414786698) (lf 927848735286345744) (lf 9076870048736472842308) (lf 927837190414786698)) (node (lf 3825639449) (lf 9150341752166807830558) (lf 3825639449) (lf 3825639449)) (node (lf 12544200349672429731908) (lf 9150666036628746534988) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 132507192107185) (lf 8559919828922833928200) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 963870386017198226) (lf 6715299469142098378768) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 8523341855) (lf 9372080983420424912926) (lf 8523341855) (lf 8523341855)) (node (lf 5973286937) (lf 945844441561317384) (lf 5973286937) (lf 5973286937)) (node (lf 66528306077785) (lf 7748380185467472363532) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3087335463) (lf 6346391613663047041048) (lf 3087335463) (lf 3087335463)) (node (lf 963883583378350274) (lf 7600959373956556062766) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 6375989279) (lf 1098966829294845966) (lf 6375989279) (lf 6375989279)) (node (lf 115457138711701987074490430) (lf 7748524301755060109326) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 109962438312073) (lf 3440975) (lf 891820483057057842) (lf 109962438312073)) (node (lf 11879686313) (lf 8043537106642709839900) (lf 11879686313) (lf 11879686313)) (node (lf 131406606491847) (lf 8855364999165921312826) (lf 131406606491847) (lf 131406606491847)) (node (lf 139104127639725) (lf 1062958374515998790) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 97316511015053) (lf 878304192388087836) (lf 97316511015053) (lf 97316511015053)) (node (lf 4094124083) (lf 6862999530218191224862) (lf 4094124083) (lf 4094124083)) (node (lf 16443482325) (lf 9298122900026426048596) (lf 16443482325) (lf 16443482325)) (node (lf 66528305913909) (lf 7231799291609604079624) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 6107389981) (lf 7379409277394614468624) (lf 6107389981) (lf 6107389981)) (node (lf 1056831) (lf 9371864816135868874792) (lf 1056831) (lf 1056831)) (node (lf 8255152219) (lf 675616912134291468) (lf 8255152219) (lf 8255152219)) (node (lf 69827377979451) (lf 8560172032700990390284) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 11342766217) (lf 6715371531134182948888) (lf 11342766217) (lf 11342766217)) (node (lf 99135164195684672269221896) (lf 9298140893534214635566) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 761945) (lf 1062938032812687382) (lf 761945) (lf 761945)) (node (lf 1056893) (lf 7305658333195195957270) (lf 1056893) (lf 1056893)))) (node (node (node (lf 95118293049483) (lf 3408241) (lf 1062964968028782642) (lf 95118293049483)) (node (lf 16443187381) (lf 7527109337371195686940) (lf 16443187381) (lf 16443187381)) (node (lf 7583965257) (lf 8855355999663247949896) (lf 7583965257) (lf 7583965257)) (node (lf 69276749652046) (lf 1157559258746617938) (lf 69276749652046) (lf 69276749652046))) (node (node (lf 14295474323) (lf 1144021519816441908) (lf 14295474323) (lf 14295474323)) (node (lf 16778772667) (lf 9150422816960100646942) (lf 16778772667) (lf 16778772667)) (node (lf 103366625961301253300994070) (lf 9298239996915272777818) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1117027414004367540) (lf 1071931485487251464) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 6375596055) (lf 9150368766067990708240) (lf 6375596055) (lf 6375596055)) (node (lf 1548465) (lf 9371729710346070769708) (lf 1548465) (lf 1548465)) (node (lf 137453719216338) (lf 1157555955514064908) (lf 137453719216338) (lf 137453719216338)) (node (lf 9298289549712696230074) (lf 7748308128972945932302) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1417261) (lf 8043591147639215128600) (lf 1417261) (lf 1417261)) (node (lf 128106595131529) (lf 9371846808334429126708) (lf 128106595131529) (lf 128106595131529)) (node (lf 1810641) (lf 891803996489564198) (lf 1810641) (lf 1810641)) (node (lf 3490065) (lf 7305793441184017317910) (lf 3490065) (lf 3490065)))) (node (node (node (lf 43433863667727) (lf 3441021) (lf 1126035154961088562) (lf 43433863667727)) (node (lf 101717107859607) (lf 8043735265026314502172) (lf 101717107859607) (lf 101717107859607)) (node (lf 5772050515) (lf 9372026963314640552008) (lf 5772050515) (lf 5772050515)) (node (lf 1080995317913600174) (lf 1157562559026380908) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 29688827412503) (lf 963883583041880142) (lf 29688827412503) (lf 29688827412503)) (node (lf 12685058205) (lf 8855364983772758523934) (lf 12685058205) (lf 12685058205)) (node (lf 135804116066455) (lf 134151224172660) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204444672183) (lf 9002956938666584981512) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1318945) (lf 9298140877041540218896) (lf 1318945) (lf 1318945)) (node (lf 5704851525) (lf 8855419034664868462636) (lf 5704851525) (lf 5704851525)) (node (lf 14832853149) (lf 891790796242821134) (lf 14832853149) (lf 14832853149)) (node (lf 139105067245789) (lf 891790796242960398) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 7449468967) (lf 7896161310237346398232) (lf 7449468967) (lf 7449468967)) (node (lf 7315497029) (lf 9372080995515052818484) (lf 7315497029) (lf 7315497029)) (node (lf 62129453998121) (lf 115454224252961) (lf 62129453998121) (lf 62129453998121)) (node (lf 3424553) (lf 1071947978161668134) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 4899151881) (lf 3506497) (lf 9002956955159259398182) (lf 4899151881)) (node (lf 3288719377) (lf 6862900449926877265948) (lf 3288719377) (lf 3288719377)) (node (lf 5436465167) (lf 9372080996614564446262) (lf 5436465167) (lf 5436465167)) (node (lf 1941613) (lf 1157540566109143108) (lf 1941613) (lf 1941613))) (node (node (lf 9346855575561) (lf 1144021517400522768) (lf 8781596043866528170054) (lf 9346855575561)) (node (lf 8120639513) (lf 8043555122140730982430) (lf 8120639513) (lf 8120639513)) (node (lf 119311307530437) (lf 9372062994310682837068) (lf 119311307530437) (lf 119311307530437)) (node (lf 9445818464106941382832) (lf 5534662808028219293704) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 48929945346057) (lf 6420169578360718196752) (lf 48929945346057) (lf 48929945346057)) (node (lf 17114325179) (lf 9150368779262130241576) (lf 17114325179) (lf 17114325179)) (node (lf 16711885015) (lf 1062938031873163272) (lf 16711885015) (lf 16711885015)) (node (lf 113643749955258445950812216) (lf 9224119711366920847372) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 100067236446375) (lf 6862900447727854010392) (lf 100067236446375) (lf 100067236446375)) (node (lf 1646665) (lf 7600977388355065577518) (lf 1646665) (lf 1646665)) (node (lf 17114587355) (lf 1125988427059118094) (lf 17114587355) (lf 17114587355)) (node (lf 140204578824383) (lf 8560235084195285319694) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 9530605707) (lf 3424597) (lf 1071964470836232242) (lf 9530605707)) (node (lf 16174686377) (lf 9297933718055750565916) (lf 16174686377) (lf 16174686377)) (node (lf 1071978771065200838) (lf 8043744288718243676218) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 132507057627309) (lf 1071965571623272518) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 97316510998665) (lf 1135014318951071772) (lf 97316510998665) (lf 97316510998665)) (node (lf 516155) (lf 6863008537417445982238) (lf 516155) (lf 516155)) (node (lf 48934106587207) (lf 9372026969911710318676) (lf 48934106587207) (lf 48934106587207)) (node (lf 65978550091828) (lf 747672308289945608) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 6040272926) (lf 8043492064049366286352) (lf 6040272926) (lf 6040272926)) (node (lf 466993) (lf 8855401018067335692328) (lf 466993) (lf 466993)) (node (lf 778331) (lf 88520081686540) (lf 778331) (lf 778331)) (node (lf 68177976049722) (lf 7748524300655548481548) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 101716168335497) (lf 9371720692151699734552) (lf 101716168335497) (lf 101716168335497)) (node (lf 119310502125765) (lf 9372026949020989390894) (lf 119310502125765) (lf 119310502125765)) (node (lf 729169) (lf 1098966829831716886) (lf 729169) (lf 729169)) (node (lf 2105597) (lf 8781397859094644441110) (lf 2105597) (lf 2105597)))) (node (node (node (lf 112710479126669) (lf 3506545) (lf 1126015363751493682) (lf 112710479126669)) (node (lf 2007221) (lf 8043618171436002656284) (lf 2007221) (lf 2007221)) (node (lf 14027448521) (lf 8855365006862502707272) (lf 14027448521) (lf 14027448521)) (node (lf 140203907735787) (lf 1157554862176436328) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14295670937) (lf 1144021519950659638) (lf 14295670937) (lf 14295670937)) (node (lf 8389107771) (lf 7600959365160463040542) (lf 8389107771) (lf 8389107771)) (node (lf 119311441748119) (lf 9372081016405773746266) (lf 119311441748119) (lf 119311441748119)) (node (lf 69827109511255) (lf 7305793433487435923464) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 34636696838159) (lf 7527109330774125920272) (lf 34636696838159) (lf 34636696838159)) (node (lf 1515681) (lf 8043618180232095678508) (lf 1515681) (lf 1515681)) (node (lf 6241869901) (lf 1125988426924900364) (lf 6241869901) (lf 6241869901)) (node (lf 68727732084829) (lf 9224047654872394416142) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 11068532865974057410572) (lf 7600896311467144855576) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 8560262138234951729288) (lf 9298077846437966217268) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 2105561) (lf 1062940778772611105) (lf 2105561) (lf 2105561)) (node (lf 3424537) (lf 8781541974282720559126) (lf 3424537) (lf 3424537)))) (node (node (node (lf 87420906365067) (lf 3359103) (lf 8781541999571487998020) (lf 87420906365067)) (node (lf 135802505322647) (lf 9150566931048665137180) (lf 135802505322647) (lf 135802505322647)) (node (lf 133605092925651) (lf 8855365009061525962828) (lf 133605092925651) (lf 133605092925651)) (node (lf 62129856946281) (lf 1126030759531855982) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 87421443301523) (lf 981901280086278228) (lf 87421443301523) (lf 87421443301523)) (node (lf 16980091037) (lf 9371900839435329765406) (lf 16980091037) (lf 16980091037)) (node (lf 9076770979996205891734) (lf 725156514947497992) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204310192311) (lf 639588116256112652) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 270353) (lf 9372026932528314974224) (lf 270353) (lf 270353)) (node (lf 954875284611965122) (lf 9298276000423524368428) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 16980353229) (lf 945844441963970574) (lf 16980353229) (lf 16980353229)) (node (lf 9445872513900345000124) (lf 1071934784022134798) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 61026049777679) (lf 8043744270026546003992) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551661581) (lf 9371783759039157452854) (lf 59928551661581) (lf 59928551661581)) (node (lf 61579698176040) (lf 141302814277682) (lf 61579698176040) (lf 61579698176040)) (node (lf 3391789) (lf 7305793449980110340134) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 1597579) (lf 3457327) (lf 9076680881059448520742) (lf 1597579)) (node (lf 105015105872015) (lf 9371927857734559154200) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306960629957) (lf 9371900852629469298742) (lf 130306960629957) (lf 130306960629957)) (node (lf 136904835670185) (lf 141303619682354) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 113811198713999) (lf 3506559) (lf 9224317900536851087428) (lf 113811198713999)) (node (lf 1107986675685179542) (lf 9372080982320913285148) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 8929206034056162730178) (lf 9371900864724097204300) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 111225898279995991999184976) (lf 1157562559697469558) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 118209782161559) (lf 1135043458626453624) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228341791) (lf 9298140884738121613342) (lf 4228341791) (lf 4228341791)) (node (lf 5973401673) (lf 1157507576733286408) (lf 5973401673) (lf 5973401673)) (node (lf 1144050111280234678) (lf 9076437672385918910476) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 12148121769) (lf 6346382606463792283672) (lf 12148121769) (lf 12148121769)) (node (lf 47834058006599) (lf 9150404811357684154414) (lf 47834058006599) (lf 47834058006599)) (node (lf 6376087631) (lf 1157552657113350158) (lf 6376087631) (lf 6376087631)) (node (lf 69827243728991) (lf 7748515294555805351950) (lf 69827243728991) (lf 69827243728991)))) (node (node (node (lf 92919001391241) (lf 3457353) (lf 9003056034351061729318) (lf 92919001391241)) (node (lf 3288670225) (lf 7895918118056491204636) (lf 3288670225) (lf 3288670225)) (node (lf 6375989263) (lf 9371846811632964010042) (lf 6375989263) (lf 6375989263)) (node (lf 68177238007884) (lf 1157555959272161348) (lf 68177238007884) (lf 68177238007884))) (node (node (lf 26939175837705) (lf 878304192119652376) (lf 9076843034835289964626) (lf 26939175837705)) (node (lf 12416622761) (lf 6862972508620426952734) (lf 12416622761) (lf 12416622761)) (node (lf 134704470319301) (lf 9371927887421373104206) (lf 134704470319301) (lf 134704470319301)) (node (lf 16846348531) (lf 7748272096877392019464) (lf 16846348531) (lf 16846348531))) (node (node (lf 10268893321) (lf 7895909104260166680592) (lf 10268893321) (lf 10268893321)) (node (lf 17114325167) (lf 9297996775047603634216) (lf 17114325167) (lf 17114325167)) (node (lf 16711885001) (lf 1157559253780561928) (lf 16711885001) (lf 16711885001)) (node (lf 9445854497302812360920) (lf 1062926485121548300) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 57727112241161) (lf 7895918115857467949080) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933166964745) (lf 7896134300734210031662) (lf 48933166964745) (lf 48933166964745)) (node (lf 17114587343) (lf 141297310908438) (lf 17114587343) (lf 17114587343)) (node (lf 140203773386943) (lf 8781695092272004923406) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 42334217707533) (lf 3408225) (lf 1044943972181000242) (lf 42334217707533)) (node (lf 3892740147) (lf 8855220867485170778140) (lf 3892740147) (lf 3892740147)) (node (lf 1071978770998018190) (lf 9298140900131284402234) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1135037413930401964) (lf 1044950573076250706) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1237139) (lf 963877533244899358) (lf 1237139) (lf 1237139)) (node (lf 8254873651) (lf 7379535385880762466334) (lf 8254873651) (lf 8254873651)) (node (lf 65427317907539) (lf 9150666042126304673878) (lf 65427317907539) (lf 65427317907539)) (node (lf 134706483601589) (lf 9076545756577952743432) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12684861581) (lf 6420223621556246741008) (lf 12684861581) (lf 12684861581)) (node (lf 96718788214909369626001440) (lf 9372026945722454507560) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1007707) (lf 945832893064945676) (lf 1007707) (lf 1007707)) (node (lf 140204578791643) (lf 8707809035685718540300) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 15637881001) (lf 7600842268271616311320) (lf 15637881001) (lf 15637881001)) (node (lf 128107668906183) (lf 7527091336166825705524) (lf 128107668906183) (lf 128107668906183)) (node (lf 106390194915959185433296928) (lf 1157562553255018518) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3482023) (lf 891795194289471510) (lf 3482023) (lf 3482023)))) (node (node (node (lf 918828891648401546) (lf 3449251) (lf 1071986461069115442) (lf 918828891648401546)) (node (lf 65424633258023) (lf 8043681221830785957916) (lf 65424633258023) (lf 65424633258023)) (node (lf 14027432081) (lf 9371900862525073948744) (lf 14027432081) (lf 14027432081)) (node (lf 132507191861423) (lf 1126027460996972648) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 116560313417874) (lf 927851487487967304) (lf 116560313417874) (lf 116560313417874)) (node (lf 8389107757) (lf 9298059819944828796958) (lf 8389107757) (lf 8389107757)) (node (lf 122609976631447) (lf 88520082333708) (lf 122609976631447) (lf 122609976631447)) (node (lf 69277286588470) (lf 9224254817156718952456) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 122606218043535) (lf 9371846788543219826704) (lf 122606218043535) (lf 122606218043535)) (node (lf 9445588753034933305504) (lf 8855355984270085161004) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6241820701) (lf 747675606019481614) (lf 6241820701) (lf 6241820701)) (node (lf 68727329366077) (lf 8560036925811680657422) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 15906218125) (lf 9371846792941266337816) (lf 15906218125) (lf 15906218125)) (node (lf 639052) (lf 8043744285419708792884) (lf 639052) (lf 639052)) (node (lf 1990891) (lf 1098969576328445985) (lf 1990891) (lf 1990891)) (node (lf 3440925) (lf 9076897045045469675542) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 565257) (lf 3424565) (lf 8707755006783841157158) (lf 565257)) (node (lf 855780697969049742) (lf 9372062965723380514840) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1062970472298815684) (lf 9371909859828724056118) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 136355079848104) (lf 891820483057057825) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 113811198828687) (lf 878288798419763216) (lf 9076861041537218084932) (lf 113811198828687)) (node (lf 3825655861) (lf 7379454321087469649950) (lf 3825655861) (lf 3825655861)) (node (lf 8929206034056095482002) (lf 9150566957436944203852) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 111225898279994892218925104) (lf 630578717978099720) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 118209782210711) (lf 5829855753602429288464) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523341879) (lf 9372026940224896368670) (lf 8523341879) (lf 8523341879)) (node (lf 8120901717) (lf 1157532865501102088) (lf 8120901717) (lf 8120901717)) (node (lf 66528440393785) (lf 9076473701182937939980) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1474732) (lf 7600761203478323494936) (lf 1474732) (lf 1474732)) (node (lf 5771952199) (lf 8855274920576303972398) (lf 5771952199) (lf 5771952199)) (node (lf 8523604055) (lf 1071934784021995534) (lf 8523604055) (lf 8523604055)) (node (lf 115457138711704186634747966) (lf 9002893891570336563214) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 92369178460297) (lf 3457357) (lf 9076870032243798425638) (lf 92369178460297)) (node (lf 11879702697) (lf 9297870667660967264284) (lf 11879702697) (lf 11879702697)) (node (lf 100949364644900102929432590) (lf 9298077849736501100602) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104396091627) (lf 1157540566243360838) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 82209907429036952849072136) (lf 981891931351760920) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16711622825) (lf 8855220868584682405918) (lf 16711622825) (lf 16711622825)) (node (lf 16443449557) (lf 9372062995410194464846) (lf 16443449557) (lf 16443449557)) (node (lf 2007157) (lf 9076437670186895654920) (lf 2007157) (lf 2007157))) (node (node (lf 7969822190145161576584) (lf 6420178585559972954128) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 516153) (lf 7896107275837910876200) (lf 516153) (lf 516153)) (node (lf 6241869907) (lf 1157562552315494408) (lf 6241869907) (lf 6241869907)) (node (lf 9445854496202495295672) (lf 1125976880844259340) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10920940896786848227336) (lf 9297870665461944008728) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 57729259970569) (lf 9298086850338686091310) (lf 57729259970569) (lf 57729259970569)) (node (lf 778329) (lf 945838390623084566) (lf 778329) (lf 778329)) (node (lf 9445881518900173848766) (lf 9224480000436622770190) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 86321394720907) (lf 3514795) (lf 1107994367903711282) (lf 86321394720907)) (node (lf 11363716799950966136882) (lf 8043600157037493141532) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 5436448841) (lf 9298276008120105762874) (lf 5436448841) (lf 5436448841)) (node (lf 69826572574767) (lf 1071972170840522834) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12147957907) (lf 963877534318641198) (lf 12147957907) (lf 12147957907)) (node (lf 137451705696443) (lf 7896044219945569435678) (lf 137451705696443) (lf 137451705696443)) (node (lf 65426781003799) (lf 9372062999808240975958) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104664330421) (lf 945830694041829384) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1302559) (lf 7379481334988652527632) (lf 1302559) (lf 1302559)) (node (lf 1564833) (lf 7600842279266732589100) (lf 1564833) (lf 1564833)) (node (lf 122060556427474) (lf 1157552656979132428) (lf 122060556427474) (lf 122060556427474)) (node (lf 9372081034555501134010) (lf 675618012786769934) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 376876) (lf 7527082313574408159256) (lf 376876) (lf 376876)) (node (lf 114912455598217) (lf 7896107282434980642868) (lf 114912455598217) (lf 114912455598217)) (node (lf 2105567) (lf 882796795087323174) (lf 2105567) (lf 2105567)) (node (lf 3408145) (lf 1071939182068645910) (lf 3408145) (lf 3408145)))) (node (node (node (lf 25840603766799) (lf 3375485) (lf 1108016358136594482) (lf 25840603766799)) (node (lf 65424633159703) (lf 9298077833243826683932) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728595) (lf 9298122893429356281928) (lf 1728595) (lf 1728595)) (node (lf 140203773255855) (lf 1157559260491448428) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 47830836387863) (lf 1144024269602144328) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685107357) (lf 9298077834343338311710) (lf 12685107357) (lf 12685107357)) (node (lf 135804653068487) (lf 141303082745889) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905775538391) (lf 8560235080896750436360) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 999903581619609750) (lf 9150512881256066826256) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1613893) (lf 8855364991469339918380) (lf 1613893) (lf 1613893)) (node (lf 14832853205) (lf 882783596853862414) (lf 14832853205) (lf 14832853205)) (node (lf 114852675792889672121417788) (lf 9076545759876487626766) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 7449485359) (lf 9371864807339775852568) (lf 7449485359) (lf 7449485359)) (node (lf 5436448837) (lf 9371927873127721943092) (lf 5436448837) (lf 5436448837)) (node (lf 1908841) (lf 107762944606258) (lf 1908841) (lf 1908841)) (node (lf 3408159) (lf 945847186716246054) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 2751602697) (lf 3408193) (lf 8560235097389424853030) (lf 2751602697)) (node (lf 8781505959783715618958) (lf 6420178592157042720796) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1695823) (lf 9372026953419035902006) (lf 1695823) (lf 1695823)) (node (lf 16846266603) (lf 945863679390810145) (lf 16846266603) (lf 16846266603))) (node (node (lf 927837191354318991) (lf 963877532305375248) (lf 9224480030123436720196) (lf 927837191354318991)) (node (lf 8120639541) (lf 6862963501421172195358) (lf 8120639541) (lf 8120639541)) (node (lf 12544308438262711230546) (lf 9298239989218691383372) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 132507057856689) (lf 9002641686692668473352) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 963870386419859607) (lf 6862873421732043227152) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12819325111) (lf 7379481348182792060968) (lf 12819325111) (lf 12819325111)) (node (lf 8120901657) (lf 1157540562082611208) (lf 8120901657) (lf 8120901657)) (node (lf 66528306077753) (lf 8560036924712169029644) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3624206375) (lf 6420178589958019465240) (lf 3624206375) (lf 3624206375)) (node (lf 113263121064130) (lf 8855337970971087274030) (lf 113263121064130) (lf 113263121064130)) (node (lf 8523603999) (lf 1157559254183215118) (lf 8523603999) (lf 8523603999)) (node (lf 140204578889967) (lf 8560181040999756775438) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 900812294652559497) (lf 3457359) (lf 945863679390810162) (lf 900812294652559497)) (node (lf 11879686289) (lf 6862963500321660567580) (lf 11879686289) (lf 11879686289)) (node (lf 122609439662223) (lf 9298086856935755857978) (lf 122609439662223) (lf 122609439662223)) (node (lf 130307900154029) (lf 1157554859894734918) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 114908697059469) (lf 900827138327379996) (lf 114908697059469) (lf 114908697059469)) (node (lf 4094124083) (lf 7379508364282998194206) (lf 4094124083) (lf 4094124083)) (node (lf 16443416773) (lf 9371909876321398472788) (lf 16443416773) (lf 16443416773)) (node (lf 68727329169461) (lf 7748308125674411048968) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 6107389983) (lf 7526983229984559317008) (lf 6107389983) (lf 6107389983)) (node (lf 499769) (lf 8855364989270316662824) (lf 499769) (lf 499769)) (node (lf 6376087635) (lf 1157507577001721868) (lf 6376087635) (lf 6376087635)) (node (lf 68727731871803) (lf 9002893890470824935436) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 15637749927) (lf 6862945483724127797272) (lf 15637749927) (lf 15637749927)) (node (lf 99135754527527676485877768) (lf 9371927869829187059758) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 761937) (lf 1157554856673509398) (lf 761937) (lf 761937)) (node (lf 1056889) (lf 7748380190965030502422) (lf 1056889) (lf 1056889)))) (node (node (node (lf 112710479093899) (lf 3441009) (lf 1071972167417741362) (lf 112710479093899)) (node (lf 1548469) (lf 7600896313666168111132) (lf 1548469) (lf 1548469)) (node (lf 5436416017) (lf 9150503904843137646664) (lf 5436416017) (lf 5436416017)) (node (lf 69276749652014) (lf 1157560358258262098) (lf 69276749652014) (lf 69276749652014))) (node (node (lf 14295670931) (lf 927848737836482614) (lf 14295670931) (lf 14295670931)) (node (lf 4094124085) (lf 9297996769550045495326) (lf 4094124085) (lf 4094124085)) (node (lf 103367511432038939215151126) (lf 9372026973210245202010) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1135041812513849524) (lf 1098953083654127624) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 4228112399) (lf 9297942718657935556624) (lf 4228112399) (lf 4228112399)) (node (lf 1548449) (lf 9371756731943835041836) (lf 1548449) (lf 1548449)) (node (lf 137453853434066) (lf 1098966829160628236) (lf 137453853434066) (lf 137453853434066)) (node (lf 9372076526007534436538) (lf 8559964868217642598414) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 7315267629) (lf 9371756720948718764056) (lf 7315267629) (lf 7315267629)) (node (lf 8560262142083443769540) (lf 7822338320538517733428) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 2105565) (lf 1157533967026012198) (lf 2105565) (lf 2105565)) (node (lf 3522833) (lf 7748515298953851863062) (lf 3522833) (lf 3522833)))) (node (node (node (lf 25290780835855) (lf 3473789) (lf 7748524331441874059332) (lf 25290780835855)) (node (lf 135802102669479) (lf 9371900838335818137628) (lf 135802102669479) (lf 135802102669479)) (node (lf 6040485971) (lf 9298276015816687157320) (lf 6040485971) (lf 6040485971)) (node (lf 1144046262788145326) (lf 1099009158747635745) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 47282624069655) (lf 981897981551394894) (lf 47282624069655) (lf 47282624069655)) (node (lf 16980091061) (lf 9298086841542593069086) (lf 16980091061) (lf 16980091061)) (node (lf 9076798002144061571270) (lf 141303753916449) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775308983) (lf 9003056017858387312648) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 270367) (lf 9371927853336512643088) (lf 270367) (lf 270367)) (node (lf 5704884293) (lf 9298140892434703007788) (lf 5704884293) (lf 5704884293)) (node (lf 14832804045) (lf 891801246435426318) (lf 14832804045) (lf 14832804045)) (node (lf 139105067245757) (lf 945833992576712718) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 4228243471) (lf 8043735262827291246616) (lf 4228243471) (lf 4228243471)) (node (lf 5167947789) (lf 8043618185729653817398) (lf 5167947789) (lf 5167947789)) (node (lf 66527500509225) (lf 115459526115378) (lf 66527500509225) (lf 66527500509225)) (node (lf 3457321) (lf 1098969576328544294) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 22541666230281) (lf 3522881) (lf 9076743931454231822374) (lf 22541666230281)) (node (lf 7583703087) (lf 7379409283991684235292) (lf 7583703087) (lf 7583703087)) (node (lf 6375989319) (lf 7527172404258653405242) (lf 6375989319) (lf 6375989319)) (node (lf 68727060930637) (lf 1044942876494856260) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 26939175854093) (lf 878287699444989976) (lf 9002956972751445442630) (lf 26939175854093)) (node (lf 12416639157) (lf 8855211861385427648542) (lf 12416639157) (lf 12416639157)) (node (lf 14564368595) (lf 9372081008709192351820) (lf 14564368595) (lf 14564368595)) (node (lf 9445818463007429755056) (lf 6124958618387998687240) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10330428900450345598984) (lf 6862891436130552741904) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12819292335) (lf 9371729708147047514152) (lf 12819292335) (lf 12819292335)) (node (lf 14564384921) (lf 1157554855733985288) (lf 14564384921) (lf 14564384921)) (node (lf 113643749955258445145505848) (lf 882782497342373900) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 11678318759) (lf 7379409281792660979736) (lf 11678318759) (lf 11678318759)) (node (lf 57729259987013) (lf 8043699246124900122670) (lf 57729259987013) (lf 57729259987013)) (node (lf 14967070879) (lf 1157562552718147598) (lf 14967070879) (lf 14967070879)) (node (lf 140204578693311) (lf 8781596013080202592270) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 1155085) (lf 3359063) (lf 1098986069003108402) (lf 1155085)) (node (lf 16174686353) (lf 9371720694350722990108) (lf 16174686353) (lf 16174686353)) (node (lf 999913480378695822) (lf 9298122885732774887482) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 139104127393965) (lf 1157555959406379078) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 114908697043081) (lf 1144021518205829148) (lf 114908697043081) (lf 114908697043081)) (node (lf 8254906427) (lf 7379517371482252951582) (lf 8254906427) (lf 8254906427)) (node (lf 65426915254355) (lf 9372062998708729348180) (lf 65426915254355) (lf 65426915254355)) (node (lf 68177573347380) (lf 7231871349203642138632) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 1286173) (lf 8855148803294062952464) (lf 1286173) (lf 1286173)) (node (lf 466977) (lf 9150548923247225389096) (lf 466977) (lf 466977)) (node (lf 8255168603) (lf 141296639819788) (lf 8255168603) (lf 8255168603)) (node (lf 69277487677498) (lf 8707754992490189996044) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 128104447402121) (lf 6641611576436974796824) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595147973) (lf 9298276001523035996206) (lf 128106595147973) (lf 128106595147973)) (node (lf 1056857) (lf 1157559254720086038) (lf 1056857) (lf 1056857)) (node (lf 2105593) (lf 9002758787979561713686) (lf 2105593) (lf 2105593)))) (node (node (node (lf 112711552868493) (lf 3539313) (lf 1062977062656868402) (lf 112711552868493)) (node (lf 1499191) (lf 8855274910680699322396) (lf 1499191) (lf 1499191)) (node (lf 16174948559) (lf 9150512912042392404040) (lf 16174948559) (lf 16174948559)) (node (lf 132507192090831) (lf 1071984265468428392) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14295670941) (lf 918841538850160698) (lf 14295670941) (lf 14295670941)) (node (lf 4094074925) (lf 7822320294045380313118) (lf 4094074925) (lf 4094074925)) (node (lf 135804250415303) (lf 9298276037806919712880) (lf 135804250415303) (lf 135804250415303)) (node (lf 69827109511223) (lf 7748515291257270468616) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 52231030431767) (lf 8043618164838932889616) (lf 52231030431767) (lf 52231030431767)) (node (lf 2105529) (lf 7527172396562072010796) (lf 2105529) (lf 2105529)) (node (lf 8389369947) (lf 1157562552583929868) (lf 8389369947) (lf 8389369947)) (node (lf 68727732084797) (lf 747675606824828942) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 11879686285) (lf 8043618169236979400728) (lf 11879686285) (lf 11879686285)) (node (lf 8560262142083443769480) (lf 9371864822732938641460) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1777825) (lf 1062940780182470694) (lf 1777825) (lf 1777825)) (node (lf 3473689) (lf 8560235088593331830806) (lf 3473689) (lf 3473689)))) (node (node (node (lf 96216999387275) (lf 3383707) (lf 8560235113882099269700) (lf 96216999387275)) (node (lf 135801968320663) (lf 9298140883638609985564) (lf 135801968320663) (lf 135801968320663)) (node (lf 118211795902611) (lf 9150512914241415659596) (lf 118211795902611) (lf 118211795902611)) (node (lf 62129856913489) (lf 1157562559160598638) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 100615582834835) (lf 981902379597906006) (lf 100615582834835) (lf 100615582834835)) (node (lf 9298010295745849426076) (lf 8043744273325080887326) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9076798002144061472918) (lf 1157502079175065608) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1144050661371822294) (lf 7231763265011608305676) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 1319071) (lf 9298275985030361579536) (lf 1319071) (lf 1319071)) (node (lf 112163609419970) (lf 9372062976718496792620) (lf 112163609419970) (lf 112163609419970)) (node (lf 14832738461) (lf 945833995731091470) (lf 14832738461) (lf 14832738461)) (node (lf 9445872513899808129212) (lf 1098956382189010958) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 91277957943850287122137102) (lf 9150548914451132366872) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100344827939109294114897932) (lf 9371846809433940754486) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 65977744687144) (lf 141303082745906) (lf 65977744687144) (lf 65977744687144)) (node (lf 3440941) (lf 7748515307749944885286) (lf 3440941) (lf 3440941)))))) (node (node (node (node (node (lf 1597587) (lf 3506479) (lf 9224254833649393369126) (lf 1597587)) (node (lf 131404458746023) (lf 9150666008041444212760) (lf 131404458746023) (lf 131404458746023)) (node (lf 121509793800333) (lf 8855401025763917086774) (lf 121509793800333) (lf 121509793800333)) (node (lf 136355549880520) (lf 135250735710258) (lf 136355549880520) (lf 136355549880520))) (node (node (lf 96217938911371) (lf 3539327) (lf 9076843027138708570180) (lf 96217938911371)) (node (lf 9076653869361651826838) (lf 6641584558137745408030) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8043744303020015894674) (lf 9150548943038434689100) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 111225898279995991999184944) (lf 5239505895649074839560) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 100615985488019) (lf 1144050657881211000) (lf 100615985488019) (lf 100615985488019)) (node (lf 8523341883) (lf 9371927861033094037534) (lf 8523341883) (lf 8523341883)) (node (lf 8120901719) (lf 1157516372826439688) (lf 8120901719) (lf 8120901719)) (node (lf 2039929) (lf 9224011624975863758860) (lf 2039929) (lf 2039929))) (node (node (lf 12081004712) (lf 6420169582758764707864) (lf 12081004712) (lf 12081004712)) (node (lf 47284235075655) (lf 9371765740242601426990) (lf 47284235075655) (lf 47284235075655)) (node (lf 8523604059) (lf 1062927584633036814) (lf 8523604059) (lf 8523604059)) (node (lf 69826975227999) (lf 8560172033800502018062) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 110511187435657) (lf 3490121) (lf 8781713119864653971494) (lf 110511187435657)) (node (lf 7583703081) (lf 8043492070646436053020) (lf 7583703081) (lf 7583703081)) (node (lf 7449731087) (lf 8043699252721969889338) (lf 7449731087) (lf 7449731087)) (node (lf 68177238007852) (lf 1157559257807093828) (lf 68177238007852) (lf 68177238007852))) (node (node (lf 44533509398537) (lf 918841536568459288) (lf 9224435001823744327762) (lf 44533509398537)) (node (lf 12416622745) (lf 7379481342685233922078) (lf 12416622745) (lf 12416622745)) (node (lf 14295916741) (lf 9150666037728258162766) (lf 14295916741) (lf 14295916741)) (node (lf 16577880275) (lf 8559928836122088685576) (lf 16577880275) (lf 16577880275))) (node (node (lf 12416393367) (lf 8043483056850111528976) (lf 12416393367) (lf 12416393367)) (node (lf 17114325151) (lf 9371783751342576058408) (lf 17114325151) (lf 17114325151)) (node (lf 14564270233) (lf 1107974028146950152) (lf 14564270233) (lf 14564270233)) (node (lf 9445854497302812360888) (lf 1071933684510507020) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 57728185999369) (lf 8043492068447412797464) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259986953) (lf 8043708253324154880046) (lf 57729259986953) (lf 57729259986953)) (node (lf 14966972575) (lf 882787994900373526) (lf 14966972575) (lf 14966972575)) (node (lf 9445881521099734106334) (lf 9076842997451894620174) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 5167620109) (lf 3440993) (lf 1062958370958917682) (lf 5167620109)) (node (lf 3892756531) (lf 6862999529118679597084) (lf 3892756531) (lf 3892756531)) (node (lf 5436465229) (lf 9371927876426256826426) (lf 5436465229) (lf 5436465229)) (node (lf 1135039063399170220) (lf 1157552661676752978) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 1728659) (lf 981891931754414110) (lf 1728659) (lf 1728659)) (node (lf 1007675) (lf 7527109338470707314718) (lf 1007675) (lf 1007675)) (node (lf 52232641470487) (lf 9298239994716249522262) (lf 52232641470487) (lf 52232641470487)) (node (lf 139104933028053) (lf 9224119709167897591816) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14832345229) (lf 6715371526736136437776) (lf 14832345229) (lf 14832345229)) (node (lf 1564861) (lf 9298275998224501112872) (lf 1564861) (lf 1564861)) (node (lf 138003542139091) (lf 945844441829752844) (lf 138003542139091) (lf 138003542139091)) (node (lf 138005018534075) (lf 8781596011980690964492) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 15637749897) (lf 8043564126041450856472) (lf 15637749897) (lf 15637749897)) (node (lf 119310502125705) (lf 9371765743541136310324) (lf 119310502125705) (lf 119310502125705)) (node (lf 1827037) (lf 91270270042150) (lf 1827037) (lf 1827037)) (node (lf 3514795) (lf 945838390623223830) (lf 3514795) (lf 3514795)))) (node (node (node (lf 918828892453707914) (lf 3473785) (lf 1108015258624950322) (lf 918828892453707914)) (node (lf 65424633258007) (lf 9371846795140289593372) (lf 65424633258007) (lf 65424633258007)) (node (lf 16174948553) (lf 8043744296414825070664) (lf 16174948553) (lf 16174948553)) (node (lf 140203773485263) (lf 1157562558757945448) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 116560313417880) (lf 981894683016511560) (lf 116560313417880) (lf 116560313417880)) (node (lf 8389107741) (lf 8043699237328807100446) (lf 8389107741) (lf 8389107741)) (node (lf 135804116164807) (lf 88520216551438) (lf 135804116164807) (lf 135804116164807)) (node (lf 65978684325942) (lf 7748524298456525225992) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 122608365592719) (lf 9150503874056812068880) (lf 122608365592719) (lf 122608365592719)) (node (lf 1614019) (lf 9150503889449974857772) (lf 1614019) (lf 1614019)) (node (lf 8389369933) (lf 747686058359308302) (lf 8389369933) (lf 8389369933)) (node (lf 114852675792889672658419804) (lf 8707610878401625505806) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1062952877965025420) (lf 8043699234030272217112) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 737356) (lf 9371909858729212428340) (lf 737356) (lf 737356)) (node (lf 1925315) (lf 1157559255793827878) (lf 1925315) (lf 1925315)) (node (lf 3473693) (lf 9224480004834669281302) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 565261) (lf 3359031) (lf 8781541983078813581350) (lf 565261)) (node (lf 1071961176731410598) (lf 9372080980121890029592) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 990906280989720716) (lf 9298140897932261146678) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1117024664621220008) (lf 891820489163980868) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 783713206245908618) (lf 878304191582781456) (lf 9224434994127162933316) (lf 783713206245908618)) (node (lf 3825655833) (lf 7822176178857304195102) (lf 3825655833) (lf 3825655833)) (node (lf 1744981) (lf 9298140910026889052236) (lf 1744981) (lf 1744981)) (node (lf 132507192107241) (lf 7231754255613330292744) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 819742003801809042) (lf 6346364587667236257808) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 4228243487) (lf 9298275992726942973982) (lf 4228243487) (lf 4228243487)) (node (lf 5973385241) (lf 891801246032773128) (lf 5973385241) (lf 5973385241)) (node (lf 66528440295513) (lf 747674507313201164) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1368103) (lf 8043483061248158040088) (lf 1368103) (lf 1368103)) (node (lf 5772001351) (lf 9297996778346138517550) (lf 5772001351) (lf 5772001351)) (node (lf 6376054815) (lf 1071945231530573838) (lf 6376054815) (lf 6376054815)) (node (lf 115457138711704186634616894) (lf 9076680867865308987406) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 109961364504713) (lf 3490125) (lf 9224443984833743274022) (lf 109961364504713)) (node (lf 11879702673) (lf 9371657643955939688476) (lf 11879702673) (lf 11879702673)) (node (lf 131405666967751) (lf 9371864826031473524794) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507057873101) (lf 1044943976006484038) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 82209907429036952849055752) (lf 878288799225069596) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16711622809) (lf 9150368773764572102686) (lf 16711622809) (lf 16711622809)) (node (lf 134705007206597) (lf 9372081009808703979598) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727597867093) (lf 9224011622776840503304) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3959676957) (lf 6641539514444890226704) (lf 3959676957) (lf 3959676957)) (node (lf 516145) (lf 9371846801737359360040) (lf 516145) (lf 516145)) (node (lf 6241869907) (lf 639588115115261964) (lf 6241869907) (lf 6241869907)) (node (lf 2056315) (lf 7305793435686459179020) (lf 2056315) (lf 2056315))) (node (node (lf 11879653543) (lf 9371657641756916432920) (lf 11879653543) (lf 11879653543)) (node (lf 57729796874249) (lf 9371873826633658515502) (lf 57729796874249) (lf 57729796874249)) (node (lf 778321) (lf 1044923634303172630) (lf 778321) (lf 778321)) (node (lf 2105473) (lf 747680004871340054) (lf 2105473) (lf 2105473)))) (node (node (node (lf 95117487743115) (lf 3539297) (lf 1126008766681628722) (lf 95117487743115)) (node (lf 1387172460931514421) (lf 9371765730346996776988) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 7583965261) (lf 9372062984415078187066) (lf 7583965261) (lf 7583965261)) (node (lf 62129856700463) (lf 1071972168693039186) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14295441555) (lf 981891932828155950) (lf 14295441555) (lf 14295441555)) (node (lf 137451705696443) (lf 8043618172535514284062) (lf 137451705696443) (lf 137451705696443)) (node (lf 65427317907479) (lf 9372081014206750490710) (lf 65427317907479) (lf 65427317907479)) (node (lf 1135043461982863572) (lf 1044909887320375304) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 2080563215) (lf 7600842263873569800208) (lf 2080563215) (lf 2080563215)) (node (lf 2105535) (lf 8855220876281263800364) (lf 2105535) (lf 2105535)) (node (lf 1126021967399051474) (lf 1157554856002420748) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 9372081034555501002938) (lf 7231799294908138962958) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 475180) (lf 7600869289869380583448) (lf 475180) (lf 475180)) (node (lf 128107668906181) (lf 8043681235024925491252) (lf 128107668906181) (lf 128107668906181)) (node (lf 1826977) (lf 1157532867514368038) (lf 1826977) (lf 1826977)) (node (lf 3440913) (lf 1107967979624480790) (lf 3440913) (lf 3440913)))) (node (node (node (lf 43432789811215) (lf 3391869) (lf 1126030756914511922) (lf 43432789811215)) (node (lf 93696104730989123407855638) (lf 9371864809538799108124) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 50033618231379) (lf 9371909869724328706120) (lf 50033618231379) (lf 50033618231379)) (node (lf 1144046262788374734) (lf 1157560360003092588) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 47832447000599) (lf 981896882039767116) (lf 47832447000599) (lf 47832447000599)) (node (lf 16980091067) (lf 9371864810638310735902) (lf 16980091067) (lf 16980091067)) (node (lf 122609976533143) (lf 141303216980001) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905775538359) (lf 8707809033486695284744) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 999903581619609742) (lf 9371873810140984098832) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 46734412161093) (lf 9371873825534146887724) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832853197) (lf 882794047180668942) (lf 14832853197) (lf 14832853197)) (node (lf 114852675792886373586534460) (lf 9224119712466432475150) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 4228243495) (lf 8043708241229526974488) (lf 4228243495) (lf 4228243495)) (node (lf 7315529805) (lf 9372026952319524274228) (lf 7315529805) (lf 7315529805)) (node (lf 66528037642313) (lf 141300398063666) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490079) (lf 1044926379994791974) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 4899086345) (lf 3440961) (lf 8707809049979369701414) (lf 4899086345)) (node (lf 1071961176664227982) (lf 6641539521041959993372) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5436465223) (lf 9298276005921082507318) (lf 5436465223) (lf 5436465223)) (node (lf 16846282987) (lf 945863684692525124) (lf 16846282987) (lf 16846282987))) (node (node (lf 927837191354310794) (lf 981891930814890000) (lf 8560235114981610897478) (lf 927837191354310794)) (node (lf 3825541145) (lf 7379472335485979164702) (lf 3825541145) (lf 3825541145)) (node (lf 12544308438262509879364) (lf 9372026965513663807564) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9445818464107210014928) (lf 9076428662987640897544) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 963870386419851410) (lf 7600743184681767469072) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12819325103) (lf 7600842277067709333544) (lf 12819325103) (lf 12819325103)) (node (lf 14564384981) (lf 1044923633363648520) (lf 14564384981) (lf 14564384981)) (node (lf 66528305946681) (lf 8707610877302113878028) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3624255527) (lf 6641539518842936737816) (lf 3624255527) (lf 3624255527)) (node (lf 117661167575234) (lf 9150485876150976970798) (lf 117661167575234) (lf 117661167575234)) (node (lf 14967070935) (lf 1107974028549603342) (lf 14967070935) (lf 14967070935)) (node (lf 140204578889919) (lf 8781541969884674048014) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 900812294652559497) (lf 3539279) (lf 1044942872669356082) (lf 900812294652559497)) (node (lf 16174686381) (lf 7527046286976412385308) (lf 16174686381) (lf 16174686381)) (node (lf 131405532684431) (lf 9371873833230728282170) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104396091597) (lf 1071965570347876385) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 97316511015049) (lf 963877533110681628) (lf 97316511015049) (lf 97316511015049)) (node (lf 499771) (lf 8043591150937750011934) (lf 499771) (lf 499771)) (node (lf 9003002018649834406084) (lf 9298140914424935563348) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68177774944340) (lf 9002686722688942260232) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 3892559900) (lf 7600770206279531741200) (lf 3892559900) (lf 3892559900)) (node (lf 499761) (lf 9150512894450206359592) (lf 499761) (lf 499761)) (node (lf 6376087635) (lf 747686058225090572) (lf 6376087635) (lf 6376087635)) (node (lf 69827243499579) (lf 9076680866765797359628) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 97318121824393) (lf 7600815246673852039192) (lf 97318121824393) (lf 97318121824393)) (node (lf 99135754527527676485861384) (lf 9150666020136072118318) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1056861) (lf 1071945232067444758) (lf 1056861) (lf 1056861)) (node (lf 1056881) (lf 8560036930209727168534) (lf 1056881) (lf 1056881)))) (node (node (node (lf 112711552835723) (lf 3457393) (lf 1098993765584617522) (lf 112711552835723)) (node (lf 16443220149) (lf 7822257242551085383708) (lf 16443220149) (lf 16443220149)) (node (lf 7583965201) (lf 9298077857433082495048) (lf 7583965201) (lf 7583965201)) (node (lf 61580100878382) (lf 1126015366369067090) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 12147990681) (lf 963877534855512118) (lf 12147990681) (lf 12147990681)) (node (lf 4094124077) (lf 9371783745845017919518) (lf 4094124077) (lf 4094124077)) (node (lf 103367511432038939215052822) (lf 9298276025712291807322) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1135043461982617780) (lf 1107960283043086344) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 6375596047) (lf 9371756716550672252944) (lf 6375596047) (lf 6375596047)) (node (lf 2105533) (lf 9371765739143089799212) (lf 2105533) (lf 2105533)) (node (lf 1810525) (lf 1157559254048997388) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 8781325797102559870990) (lf 2072701) (lf 2072701))) (node (node (lf 7315365933) (lf 7600878297068635340824) (lf 7315365933) (lf 7315365933)) (node (lf 7969930299079227113608) (lf 7896125296833490157620) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1810593) (lf 1157540564095877158) (lf 1810593) (lf 1810593)) (node (lf 3375385) (lf 8707745990788493377558) (lf 3375385) (lf 3375385)))) (node (node (node (lf 42882966880271) (lf 3506557) (lf 8560181070686570725444) (lf 42882966880271)) (node (lf 105015642742935) (lf 8043744272225569259548) (lf 105015642742935) (lf 105015642742935)) (node (lf 6040502355) (lf 9372062992111659581512) (lf 6040502355) (lf 6040502355)) (node (lf 1144045712696787118) (lf 1157559260625666158) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 387339256781275159) (lf 1117005970372755534) (lf 387339256781275159) (lf 387339256781275159)) (node (lf 12684992669) (lf 9371873817837565493278) (lf 12684992669) (lf 12684992669)) (node (lf 8191327264458147414166) (lf 141304022384673) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204310421687) (lf 9076897037348888281096) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 270365) (lf 9150666003643397701648) (lf 270365) (lf 270365)) (node (lf 46184589230149) (lf 9150666019036560490540) (lf 46184589230149) (lf 46184589230149)) (node (lf 16980353237) (lf 1157533965415399438) (lf 16980353237) (lf 16980353237)) (node (lf 9445872513900345131228) (lf 1044913185855258638) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 7449600047) (lf 9298113859841822457880) (lf 7449600047) (lf 7449600047)) (node (lf 7315628109) (lf 9150422830154240180278) (lf 7315628109) (lf 7315628109)) (node (lf 65978214719560) (lf 141301337702450) (lf 65978214719560) (lf 65978214719560)) (node (lf 3506473) (lf 1107976775717503014) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 40133852274697) (lf 3547567) (lf 9224317884044176670758) (lf 40133852274697)) (node (lf 3288703017) (lf 7526983236581629083676) (lf 3288703017) (lf 3288703017)) (node (lf 7449731143) (lf 8043681238323460374586) (lf 7449731143) (lf 7449731143)) (node (lf 68727060930605) (lf 1157552660737228868) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 44531361898509) (lf 878288798956634136) (lf 8781695123058330501190) (lf 44531361898509)) (node (lf 12416639145) (lf 9297933719155262193694) (lf 12416639145) (lf 12416639145)) (node (lf 121510330785989) (lf 8855401038958056620110) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577896691) (lf 639585917232857096) (lf 16577896691) (lf 16577896691))) (node (node (lf 10330573028833030774806) (lf 7379400270195359711248) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12819292319) (lf 9371765736944066543656) (lf 12819292319) (lf 12819292319)) (node (lf 14564368585) (lf 1071945231127920648) (lf 14564368585) (lf 14564368585)) (node (lf 113643749955257345633878072) (lf 891789696731332620) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12215189671) (lf 7526983234382605828120) (lf 12215189671) (lf 12215189671)) (node (lf 40136939708425) (lf 8855355985369596788782) (lf 40136939708425) (lf 40136939708425)) (node (lf 14967038159) (lf 747686058896179222) (lf 14967038159) (lf 14967038159)) (node (lf 140204310388959) (lf 9002956941965119864846) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 3020038157) (lf 3424599) (lf 1107993268392067122) (lf 3020038157)) (node (lf 32439284441139) (lf 6862972507520915324956) (lf 32439284441139) (lf 32439284441139)) (node (lf 1071971074416623758) (lf 9371909862027747311674) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1135039063399416012) (lf 1157559257941311558) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 7674638256168252850316) (lf 878304192522305566) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8254906427) (lf 7527091324072197799966) (lf 8254906427) (lf 8254906427)) (node (lf 48934106587159) (lf 9372081013107238862932) (lf 48934106587159) (lf 48934106587159)) (node (lf 139104933028083) (lf 7748380183268449107976) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 4093878285) (lf 9150296708473952649232) (lf 4093878285) (lf 4093878285)) (node (lf 1056825) (lf 9298140890235679752232) (lf 1056825) (lf 1056825)) (node (lf 8255135827) (lf 882794047046451212) (lf 8255135827) (lf 8255135827)) (node (lf 140204713140467) (lf 9002902897670079692812) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 11879653513) (lf 6715398552731947221016) (lf 11879653513) (lf 11879653513)) (node (lf 110514274869385) (lf 9372062977818008420398) (lf 110514274869385) (lf 110514274869385)) (node (lf 729121) (lf 1107974029086474262) (lf 729121) (lf 729121)) (node (lf 2105585) (lf 9076545764274534137878) (lf 2105585) (lf 2105585)))) (node (node (node (lf 112711552966797) (lf 3375481) (lf 1071984262045827122) (lf 112711552966797)) (node (lf 65424767508519) (lf 9150422815860589019164) (lf 65424767508519) (lf 65424767508519)) (node (lf 14027448465) (lf 9371873840927309676616) (lf 14027448465) (lf 14027448465)) (node (lf 132507192090799) (lf 1157555961688080488) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 98966516727954) (lf 927848738104918074) (lf 98966516727954) (lf 98966516727954)) (node (lf 4094074909) (lf 7896107270340352737310) (lf 4094074909) (lf 4094074909)) (node (lf 119311441649815) (lf 9372063014101892137072) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528440148023) (lf 8707745983091911983112) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 52231030431759) (lf 7600959357463881646096) (lf 52231030431759) (lf 52231030431759)) (node (lf 1450145) (lf 9371846803936382615596) (lf 1450145) (lf 1450145)) (node (lf 6241869853) (lf 675618011645919246) (lf 6241869853) (lf 6241869853)) (node (lf 68727732019261) (lf 7231871352502177021966) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 15906250925) (lf 9150422813661565763608) (lf 15906250925) (lf 15906250925)) (node (lf 8560262142083443753096) (lf 8855364995867386429492) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 2105553) (lf 1157554857747251238) (lf 2105553) (lf 2105553)) (node (lf 3490073) (lf 9224317875248083648534) (lf 3490073) (lf 3490073)))) (node (node (node (lf 113809185431691) (lf 3408255) (lf 8781596042767016542276) (lf 113809185431691)) (node (lf 855785096552431766) (lf 9371927859933582409756) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 133605361361107) (lf 9298086866831360507980) (lf 133605361361107) (lf 133605361361107)) (node (lf 62129856913457) (lf 1157560360539963508) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 118207768879251) (lf 1135024766928781398) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564735) (lf 9150548917749667250206) (lf 1564735) (lf 1564735)) (node (lf 9076798001593970114710) (lf 725157614459142152) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1144050661371822262) (lf 7305550241306580729868) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 1319069) (lf 9372062961325334003728) (lf 1319069) (lf 1319069)) (node (lf 116561655931074) (lf 9372080991117006307372) (lf 116561655931074) (lf 116561655931074)) (node (lf 16980353181) (lf 1157540562485264398) (lf 16980353181) (lf 16980353181)) (node (lf 9445872510601273245884) (lf 1107963581577969678) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 97318524477583) (lf 9298122867041077215256) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306155323589) (lf 9298077847537477845046) (lf 130306155323589) (lf 130306155323589)) (node (lf 136905372803273) (lf 130849266090017) (lf 136905372803273) (lf 136905372803273)) (node (lf 3457325) (lf 8560172046994641551398) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 13020315786) (lf 3522863) (lf 7748524314949199642662) (lf 13020315786)) (node (lf 131403384938639) (lf 9372026936926361485336) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886822541) (lf 9150548930943806783542) (lf 130305886822541) (lf 130305886822541)) (node (lf 136355549880488) (lf 141303753916466) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 113810124955787) (lf 878285499884830736) (lf 9224416979728653418564) (lf 113810124955787)) (node (lf 1107989974220062870) (lf 6715371534432717832222) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8929188018558074372242) (lf 9298122895628379537484) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 111225898279995991998988336) (lf 5534653800828964536328) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 118208171532435) (lf 1144052856904466556) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228309039) (lf 9150666011339979096094) (lf 4228309039) (lf 4228309039)) (node (lf 5973401625) (lf 88519813251080) (lf 5973401625) (lf 5973401625)) (node (lf 66528440393833) (lf 675616913275142156) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1409192) (lf 6862891440528599253016) (lf 1409192) (lf 1409192)) (node (lf 47284235075655) (lf 7600896323561772761134) (lf 47284235075655) (lf 47284235075655)) (node (lf 6376087583) (lf 1062938032275816462) (lf 6376087583) (lf 6376087583)) (node (lf 69826975227967) (lf 8707745986390446866446) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 110512261177481) (lf 3539273) (lf 9003074048749571244070) (lf 110512261177481)) (node (lf 7583703057) (lf 8855148809891132719132) (lf 7583703057) (lf 7583703057)) (node (lf 61028197523471) (lf 8855355991966666555450) (lf 61028197523471) (lf 61028197523471)) (node (lf 61579966644268) (lf 1157560357318737988) (lf 61579966644268) (lf 61579966644268))) (node (node (lf 82208726765350394861289480) (lf 927848735823216664) (lf 9003083080138081812562) (lf 82208726765350394861289480)) (node (lf 16711622837) (lf 7600842271570151194654) (lf 16711622837) (lf 16711622837)) (node (lf 16443416787) (lf 9298239990318203011150) (lf 16443416787) (lf 16443416787)) (node (lf 16846315731) (lf 8781289765007005958152) (lf 16846315731) (lf 16846315731))) (node (node (lf 119307280507017) (lf 9371648630159615164432) (lf 119307280507017) (lf 119307280507017)) (node (lf 9371806279240076607646) (lf 7527172394363048755240) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16711884953) (lf 1157560353292206088) (lf 16711884953) (lf 16711884953)) (node (lf 9445854497302812229816) (lf 1098955282677383180) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10920724719606218145800) (lf 8855148807692109463576) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 57729796874309) (lf 8855364992568851546158) (lf 57729796874309) (lf 57729796874309)) (node (lf 17114587295) (lf 1157532866440626198) (lf 17114587295) (lf 17114587295)) (node (lf 9445881521099733975230) (lf 9224434964440348983310) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 5167751181) (lf 3473761) (lf 1071965570347876402) (lf 5167751181)) (node (lf 1482805) (lf 8043591149838238384156) (lf 1482805) (lf 1482805)) (node (lf 7583965263) (lf 9298239979323086733370) (lf 7583965263) (lf 7583965263)) (node (lf 1957999) (lf 1157554860700041298) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 900827139535339566) (lf 14161207443) (lf 14161207443)) (node (lf 12752224443) (lf 7600896314765679738910) (lf 12752224443) (lf 12752224443)) (node (lf 65426781003847) (lf 9372026971011221946454) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104933028021) (lf 882780298319118344) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14832607389) (lf 6862963493724590800912) (lf 14832607389) (lf 14832607389)) (node (lf 1564857) (lf 9372062974519473537064) (lf 1564857) (lf 1564857)) (node (lf 138003676356819) (lf 945832896219463692) (lf 138003676356819) (lf 138003676356819)) (node (lf 138004481663163) (lf 9224317869750525509644) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 8560118009301034123400) (lf 9371729699350954491928) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128106595147913) (lf 8043618184630142189620) (lf 128106595147913) (lf 128106595147913)) (node (lf 1827033) (lf 141298384650278) (lf 1827033) (lf 1827033)) (node (lf 3547567) (lf 1044917583901769750) (lf 3547567) (lf 3547567)))) (node (node (node (lf 918828892453732493) (lf 3506553) (lf 1126029657402867762) (lf 918828892453732493)) (node (lf 65425170161703) (lf 8043699236229295472668) (lf 65425170161703) (lf 65425170161703)) (node (lf 14027399313) (lf 8855401035659521736776) (lf 14027399313) (lf 14027399313)) (node (lf 140203773485231) (lf 1071986464491683948) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1237015) (lf 1080973874818842696) (lf 1237015) (lf 1237015)) (node (lf 12685107381) (lf 8855355976573503766558) (lf 12685107381) (lf 12685107381)) (node (lf 118211661586583) (lf 141300398063649) (lf 118211661586583) (lf 118211661586583)) (node (lf 69277219209270) (lf 8781541966586139164680) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 855771900802154638) (lf 9371864802941729341456) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1630403) (lf 9298077842039919706156) (lf 1630403) (lf 1630403)) (node (lf 6241755165) (lf 1157516373229092878) (lf 6241755165) (lf 6241755165)) (node (lf 114852675792889672658419772) (lf 8781397854696597929998) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1433647) (lf 9150503878454858579992) (lf 1433647) (lf 1433647)) (node (lf 737358) (lf 8855419039062914973748) (lf 737358) (lf 737358)) (node (lf 1990851) (lf 1157560355305472038) (lf 1990851) (lf 1990851)) (node (lf 3490077) (lf 882796790993535014) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1122313) (lf 3522871) (lf 9076689888258703278118) (lf 1122313)) (node (lf 1071953480082833550) (lf 6198817663272125448220) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1062970472298815628) (lf 9371927874227233570870) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 1117024664621220008) (lf 891820487016497220) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 927828394321764490) (lf 900827137522073616) (lf 9003083072441500418116) (lf 927828394321764490)) (node (lf 8120639543) (lf 8043537107742221467678) (lf 8120639543) (lf 8120639543)) (node (lf 64327135158341) (lf 9371927886321861476428) (lf 64327135158341) (lf 64327135158341)) (node (lf 132507192107217) (lf 7305541231908302716936) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 963857191877664914) (lf 6420151563962208682000) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 8523341871) (lf 9372062969021915398174) (lf 8523341871) (lf 8523341871)) (node (lf 8120901705) (lf 1157533965012746248) (lf 8120901705) (lf 8120901705)) (node (lf 66528440295481) (lf 7231871351402665394188) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 29689901285415) (lf 6198817661073102192664) (lf 29689901285415) (lf 29689901285415)) (node (lf 118211393167559) (lf 9371783754641110941742) (lf 118211393167559) (lf 118211393167559)) (node (lf 8523604047) (lf 1157555955648282638) (lf 8523604047) (lf 8523604047)) (node (lf 115457138711704186097745982) (lf 9224254820455253835790) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 109962438246537) (lf 3359055) (lf 9224480013630762303526) (lf 109962438246537)) (node (lf 16174686383) (lf 6862945485923151052828) (lf 16174686383) (lf 16174686383)) (node (lf 114912858267791) (lf 8043708259921224646714) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507057873069) (lf 1157552660871446598) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 79724190736521) (lf 878300893853155356) (lf 79724190736521) (lf 79724190736521)) (node (lf 1531963) (lf 9297942726354516951070) (lf 1531963) (lf 1531963)) (node (lf 14832804037) (lf 8043744303011894837332) (lf 14832804037) (lf 14832804037)) (node (lf 68727597867061) (lf 675614714251886600) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 6107160605) (lf 6862900443329807499280) (lf 6107160605) (lf 6107160605)) (node (lf 516129) (lf 9150503887250951602216) (lf 516129) (lf 516129)) (node (lf 761947) (lf 725157614727577612) (lf 761947) (lf 761947)) (node (lf 69827377979483) (lf 7748515293456293724172) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 12416524455) (lf 6420223625954293252120) (lf 12416524455) (lf 12416524455)) (node (lf 99135754527527676485877828) (lf 9150566940944269787182) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 778273) (lf 1157552657650221078) (lf 778273) (lf 778273)) (node (lf 1056895) (lf 7231871356900223533078) (lf 1056895) (lf 1056895)))) (node (node (node (lf 112709673787531) (lf 3375473) (lf 1044950569250865202) (lf 112709673787531)) (node (lf 1515701) (lf 7379535384781250838556) (lf 1515701) (lf 1515701)) (node (lf 5436448785) (lf 9372080998813587701818) (lf 5436448785) (lf 5436448785)) (node (lf 69826438094895) (lf 1157555960211685458) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 12147990675) (lf 1135014320561684532) (lf 12147990675) (lf 12147990675)) (node (lf 16778756283) (lf 8855274911780210950174) (lf 16778756283) (lf 16778756283)) (node (lf 65426780905495) (lf 9150666044325327929434) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135043461982863540) (lf 1062924286098292744) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 4228112407) (lf 8855220860888101011472) (lf 4228112407) (lf 4228112407)) (node (lf 1548473) (lf 9297942734051098345516) (lf 1548473) (lf 1548473)) (node (lf 137453853442267) (lf 1071945231396356108) (lf 137453853442267) (lf 137453853442267)) (node (lf 9372081034554964132026) (lf 7305586271203111387150) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 475182) (lf 7896017195049270280216) (lf 475182) (lf 475182)) (node (lf 119310502109321) (lf 9298059832039456702516) (lf 119310502109321) (lf 119310502109321)) (node (lf 1810649) (lf 891803990382395425) (lf 1810649) (lf 1810649)) (node (lf 3457297) (lf 1125982378402398230) (lf 3457297) (lf 3457297)))) (node (node (node (lf 43433863553039) (lf 3416479) (lf 1126034055449444402) (lf 43433863553039)) (node (lf 93696104730989123407757334) (lf 8043708243428550230044) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 49483795300435) (lf 9298239987019668127816) (lf 49483795300435) (lf 49483795300435)) (node (lf 1144046262788374702) (lf 1126029660020228204) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 47832447049751) (lf 1144026468625399884) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685058221) (lf 8043708244528061857822) (lf 12685058221) (lf 12685058221)) (node (lf 135804653068439) (lf 141303619682337) (lf 135804653068439) (lf 135804653068439)) (node (lf 140204444672215) (lf 8781596009781667708936) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 8191210140627843072142) (lf 9371900831738748370960) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 5167980613) (lf 8043735273822407524396) (lf 5167980613) (lf 5167980613)) (node (lf 16980353243) (lf 1157532865903755278) (lf 16980353243) (lf 16980353243)) (node (lf 139105067245805) (lf 882783596854001678) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 3154436111) (lf 9371873814539030609944) (lf 3154436111) (lf 3154436111)) (node (lf 6241755205) (lf 9372062981116543303732) (lf 6241755205) (lf 6241755205)) (node (lf 66528037642281) (lf 141300532297778) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375401) (lf 1062940778772709414) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 2751668233) (lf 3473729) (lf 8781596026274342125606) (lf 2751668233)) (node (lf 3288719405) (lf 6715326497336932417564) (lf 3288719405) (lf 3288719405)) (node (lf 7449747535) (lf 9372062982216054931510) (lf 7449747535) (lf 7449747535)) (node (lf 137454927315179) (lf 945863682545041476) (lf 137454927315179) (lf 137454927315179))) (node (node (lf 1187857) (lf 1135014318145765392) (lf 8707809067571555745862) (lf 1187857)) (node (lf 8120639529) (lf 7527046288075924013086) (lf 8120639529) (lf 8120639529)) (node (lf 12544308438262711230532) (lf 9298276018015710412876) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 9445818464107209818288) (lf 9224002615577585745928) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1253401) (lf 5829873768000938803216) (lf 1253401) (lf 1253401)) (node (lf 12819325087) (lf 8855220874082240544808) (lf 12819325087) (lf 12819325087)) (node (lf 14564384969) (lf 1157552656710696968) (lf 14564384969) (lf 14564384969)) (node (lf 113643749955258445950943288) (lf 9076545758776975998988) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 100617059377319) (lf 6715326495137909162008) (lf 100617059377319) (lf 100617059377319)) (node (lf 117661570228418) (lf 9371846805035894243374) (lf 117661570228418) (lf 117661570228418)) (node (lf 14967070927) (lf 1157560353694859278) (lf 14967070927) (lf 14967070927)) (node (lf 140204578824415) (lf 9076689875064563744782) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 9597722763) (lf 3391829) (lf 1062957271447273522) (lf 9597722763)) (node (lf 11879653521) (lf 8043555121041219354652) (lf 11879653521) (lf 11879653521)) (node (lf 131406606491791) (lf 8043735281518988918842) (lf 131406606491791) (lf 131406606491791)) (node (lf 139104396091565) (lf 1071965573770756166) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 114908697059465) (lf 981891931620196380) (lf 114908697059465) (lf 114908697059465)) (node (lf 8254890043) (lf 9371756724247253647390) (lf 8254890043) (lf 8254890043)) (node (lf 1761367) (lf 9371927890719907987540) (lf 1761367) (lf 1761367)) (node (lf 68177774944308) (lf 9076473698983914684424) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 6040272924) (lf 7822131135164449013776) (lf 6040272924) (lf 6040272924)) (node (lf 499745) (lf 9371873823335123632168) (lf 499745) (lf 499745)) (node (lf 8255168603) (lf 1157516373094875148) (lf 8255168603) (lf 8255168603)) (node (lf 69277555056698) (lf 9224254819355742208012) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 128104984289447) (lf 8043537104443686584344) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912455614661) (lf 9298239972726016966702) (lf 114912455614661) (lf 114912455614661)) (node (lf 761889) (lf 1157555956185153558) (lf 761889) (lf 761889)) (node (lf 2105599) (lf 8707610882799672016918) (lf 2105599) (lf 2105599)))) (node (node (node (lf 95118293082253) (lf 3482023) (lf 1108000964973576242) (lf 95118293082253)) (node (lf 16443220149) (lf 7896044218846057807900) (lf 16443220149) (lf 16443220149)) (node (lf 14027448525) (lf 9371864833728054919240) (lf 14027448525) (lf 14027448525)) (node (lf 69276682272814) (lf 1157562557281550418) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 14295474329) (lf 1135014320695902262) (lf 14295474329) (lf 14295474329)) (node (lf 4094124061) (lf 7527172388865490616350) (lf 4094124061) (lf 4094124061)) (node (lf 119311441748167) (lf 9372063002007264231514) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023543) (lf 1125974681821003784) (lf 2023543) (lf 2023543))) (node (node (lf 6375858207) (lf 9371765723749927010320) (lf 6375858207) (lf 6375858207)) (node (lf 1515697) (lf 7527109346167288709164) (lf 1515697) (lf 1515697)) (node (lf 6241869909) (lf 1157560353560641548) (lf 6241869909) (lf 6241869909)) (node (lf 68727732084845) (lf 9076473702282449567758) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 7315234829) (lf 9371765728147973521432) (lf 7315234829) (lf 7315234829)) (node (lf 8560226109437932765320) (lf 8043699249423435006004) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1777873) (lf 1157552658723962918) (lf 1777873) (lf 1777873)) (node (lf 3408153) (lf 9076680872263355498518) (lf 3408153) (lf 3408153)))) (node (node (node (lf 42884040736783) (lf 3539325) (lf 8707755023276515573828) (lf 42884040736783)) (node (lf 135802505322663) (lf 8855419025868775440412) (lf 135802505322663) (lf 135802505322663)) (node (lf 120410953392339) (lf 9372081006510169096264) (lf 120410953392339) (lf 120410953392339)) (node (lf 1974385) (lf 1157560360137310318) (lf 1974385) (lf 1974385))) (node (node (lf 47282624118807) (lf 1144027568137027662) (lf 47282624118807) (lf 47282624118807)) (node (lf 16980091053) (lf 8043735266125826129950) (lf 16980091053) (lf 16980091053)) (node (lf 9076798002144061571222) (lf 137449759055994) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 135805995245751) (lf 6124958620587021942796) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 270361) (lf 9298239956233342550032) (lf 270361) (lf 270361)) (node (lf 117111747322053) (lf 9372026947921477763116) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832803997) (lf 945833992576573454) (lf 14832803997) (lf 14832803997)) (node (lf 9445872513900345131196) (lf 1062927584633176078) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 7449468943) (lf 9371900836136794882072) (lf 7449468943) (lf 7449468943)) (node (lf 7315496973) (lf 9297996782744185028662) (lf 7315496973) (lf 7315496973)) (node (lf 65978214719528) (lf 127554154201138) (lf 65978214719528) (lf 65978214719528)) (node (lf 3522857) (lf 1125991174495420454) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 40134926016521) (lf 3408201) (lf 8707908129171172032550) (lf 40134926016521)) (node (lf 3288702993) (lf 7600770212876601507868) (lf 3288702993) (lf 3288702993)) (node (lf 5302181903) (lf 9150485882748046737466) (lf 5302181903) (lf 5302181903)) (node (lf 62129722466349) (lf 1157554859760517188) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 26939175854089) (lf 878296495538143256) (lf 9003083073541012045894) (lf 26939175854089)) (node (lf 12416639129) (lf 9371720695450234617886) (lf 12416639129) (lf 12416639129)) (node (lf 134705007206611) (lf 9371909873022863589454) (lf 134705007206611) (lf 134705007206611)) (node (lf 16846332147) (lf 7231763262812585050120) (lf 16846332147) (lf 16846332147))) (node (node (lf 84628054252200188107210760) (lf 7600761199080276983824) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 17114325175) (lf 7379535391378320605224) (lf 17114325175) (lf 17114325175)) (node (lf 16711885013) (lf 1157555955245629448) (lf 16711885013) (lf 16711885013)) (node (lf 136905775554793) (lf 945832893065084940) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12215238823) (lf 7600770210677578252312) (lf 12215238823) (lf 12215238823)) (node (lf 57729796874311) (lf 9298077843139431333934) (lf 57729796874311) (lf 57729796874311)) (node (lf 17114587351) (lf 1157516373765963798) (lf 17114587351) (lf 17114587351)) (node (lf 140204310388927) (lf 9076743918260092289038) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 24740957921293) (lf 3539287) (lf 1126007667169984562) (lf 24740957921293)) (node (lf 31889461510195) (lf 7600842270470639566876) (lf 31889461510195) (lf 31889461510195)) (node (lf 1071978771065200782) (lf 8855419042361449857082) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 1135039063399415980) (lf 1157560357452955718) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 7674638256168252850312) (lf 918841536971112478) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 483379) (lf 8043600158137004769310) (lf 483379) (lf 483379)) (node (lf 65426915254343) (lf 9298140915524447191126) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905641320661) (lf 8781397851398063046664) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 6241361933) (lf 9297870661063897497616) (lf 6241361933) (lf 6241361933)) (node (lf 401441) (lf 9371927866530652176424) (lf 401441) (lf 401441)) (node (lf 745555) (lf 1157532865769537548) (lf 745555) (lf 745555)) (node (lf 140204713140459) (lf 9224263826554996965388) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 15637815465) (lf 6862972505321892069400) (lf 15637815465) (lf 15637815465)) (node (lf 128107132035271) (lf 9372080992216517935150) (lf 128107132035271) (lf 128107132035271)) (node (lf 1056849) (lf 1157560354231730198) (lf 1056849) (lf 1056849)) (node (lf 3416479) (lf 9224119716864478986262) (lf 3416479) (lf 3416479)))) (node (node (node (lf 774704907479523466) (lf 3408249) (lf 1108013059601662002) (lf 774704907479523466)) (node (lf 65425170161715) (lf 9297996768450533867548) (lf 65425170161715) (lf 65425170161715)) (node (lf 14027432137) (lf 9150539933640156676168) (lf 14027432137) (lf 14027432137)) (node (lf 140203907735759) (lf 1157559260223012968) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 116558702772370) (lf 981891933633462330) (lf 116558702772370) (lf 116558702772370)) (node (lf 8389107765) (lf 8043681222930297585694) (lf 8389107765) (lf 8389107765)) (node (lf 122609976631495) (lf 9372081028500401651824) (lf 122609976631495) (lf 122609976631495)) (node (lf 69826975031351) (lf 8781532959386884407304) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 86441664369572614550765582) (lf 7822320286348798918672) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 2105521) (lf 7600977387255553949740) (lf 2105521) (lf 2105521)) (node (lf 6241820749) (lf 725162012908371982) (lf 6241820749) (lf 6241820749)) (node (lf 68727731888189) (lf 7305658328797149446158) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 12684992653) (lf 7600959361861928157208) (lf 12684992653) (lf 12684992653)) (node (lf 6107553869) (lf 9371873829932193398836) (lf 6107553869) (lf 6107553869)) (node (lf 1712289) (lf 1071947981584711718) (lf 1712289) (lf 1712289)) (node (lf 3522841) (lf 9076861016248450646038) (lf 3522841) (lf 3522841)))) (node (node (node (lf 96217938927759) (lf 3441023) (lf 9002956971651933814852) (lf 96217938927759)) (node (lf 1107989974287311014) (lf 9372026939125384740892) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 133605361377491) (lf 8043735291414593568844) (lf 133605361377491) (lf 133605361377491)) (node (lf 62129722695761) (lf 1157562559563251828) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 100615985504407) (lf 1144031966183538774) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228341815) (lf 8855419026968287068190) (lf 4228341815) (lf 4228341815)) (node (lf 1777753) (lf 1157503178686709768) (lf 1777753) (lf 1777753)) (node (lf 1117028513516011702) (lf 7748272099076415275020) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1319065) (lf 9372080975723843518480) (lf 1319065) (lf 1319065)) (node (lf 116561924366530) (lf 7600878309163263246382) (lf 116561924366530) (lf 116561924366530)) (node (lf 1826911) (lf 1044913185855119374) (lf 1826911) (lf 1826911)) (node (lf 2089087) (lf 1125977980355887118) (lf 2089087) (lf 2089087))) (node (node (lf 131403519221927) (lf 9371909843336049639448) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912724033677) (lf 9371864823832450269238) (lf 114912724033677) (lf 114912724033677)) (node (lf 136905372803241) (lf 130852689133618) (lf 136905372803241) (lf 136905372803241)) (node (lf 3506477) (lf 8707745999584586399782) (lf 3506477) (lf 3506477)))))))
set_option maxRecDepth 524288 in
private def p40290 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16d23a0c09702760004030805f02f201a44e2916122ce263c4cd813b018a45ac0c1813b132a03943a09163133145ae0c1845f01ca14742b9837707ba12d430186cf0c76102a8b3d13522ce032c29282dd156545a60bf91350bb20d8a8b0c13b13b20b5c8b3898f1336060c22f80e50a3a45828b3d13501960334292852715662b6c57082930ac61ac48b2c141049a1f8c8acc8631015454635185e8938b01a40bd89c502cd26ce0a680e70022004c04f817900d200244d9909385120d1c1a7915b058e453416b9149131e0a8c14e89950b6a265a4d9c9b3221e04ec0a680e7002a0044009809f02f2025c034800b0012003c849834b22a227144c7915913351d0616e834505fa0b3c1898741132e26ac1459120a2b3037c06e86c30a3a060c033845f0ae60ddc1ee84b503661a9c80249c5937e04c44e251518bce04ec89a85c70b9e175c290852502d2038c5458adb06fa158c0c18067152a0b848a850938276039c8ad9159131e266c06f80dd0d8614740c180670ae60ddc22f84b507ba1a9435384790c060a0484989a313521b744cb51598bce04ec89a89ed0b9e175c290852500ce2a5456d837d05c2158c8a8c40b028218643f381d90f8a1ffa8a4c2d705120a94154829f150a2a1c2dac23d05fe16d412451338c6217a24f6c17f226a1764290852501c62a2c177823106c527668ad89b705d245424d9d10f0276005400880130016003c4d991590276025c02f800300ce04ec0a680e700d244f4899813113b227144f680df1336147422f837722960f740d9898e93db036489a851b090e171c2e785250a962b7a4e2c34b00d205a419085c70b36169489a89c500de27b24ecd15b229244f44ec80df1336458e28e845f22c30ddc8a581b307b92766129817f226a27642ec9138a2b705ec0b3513381ce44f4129814d00d226dc4df914901ce44f412989b722b606cc89980df1336457e28e845f22bb0ddc1ee51338692039c06c91350a36121c2e385cf0a4a152c1be8add15862b6c56f82cf062611b48998abb20660994840515b93b2037c4cc899b0ae60b3c22f83770816455630985e893b3036489a851b090e171c2e785250a960df456e8adb15be11b47fd49bf869601a40b483170642171c2d2913513b201bc4df49b7858e26dc0b39151933244dc561514d95120aa44cc49b782f605fc4cc49b383b6077c887813b029a0054008801300d2002c0079155000601548ac80e7027626cc098913d030645444db914b229a06724dbc37f095e036425289b7131e166c2a55159849e03748abc2a90311455604b813b00c20fa400780690026004400a80e7029a077c4d9813107c9454e2bc877ca2a345440b38363131e176489a515182f605fc4c7514f8f3219ba8a6c31d2291452e15f8fe6a2671c0c0cf83230f2608424d9d13313660d1c1ac824f02ce03741548a88a2670b1c8998347227a060c8a4ca8b226e263a8a3c29f01b92c7e18982c6936744f40c189b3226e2c7a8a2c24f228706bc0c4513d81ba44f40715141954a44dc4c9511786ca445a89fc1d1039544f62909134a2770d940035139835a0d8a89bc17f0a4a04aa89ac17f025544ce0bd831702cd44c617291208f231ebc2c58790898b131425e85c2a25f1e4c381512d818a001a895c26b01e144a630a85e8a24f0d9c1c8512590ae1f92891c7af0f2144863d8856906860504409911f90de1f8288ec7b50d12446e1a1885510ae205a88cc7b10f6a189288bc4a5091144564378850a22721ec41d482f90f620ba888c2590315443e00981ef032116d6404880b0f7e1f0440987e3068616d40a0510d8f7a1ee43db8cad0c96329a885c5dd06c20d7c02d80bca1c71a94871510983de073a880c41307cd43ee3de87bb220143b620f83e6970b0d345c286150f721edc1aa90ed21f5441e3de87bb220b18141cc8388a2070e641cd837b1c4d43b61a68b850c2a1ee43db85d30b960d54876854aa20317c42f98cc2a1db1a9c87650ff818e001a87ec61521cf1ef43db866c970b1ee43db8355069a2e1487390fb858e1d3a87cc48f08e543de3578242a1cf439c2e985cb0a9543d61dd8604a1e70afc86f50f183e2072a877c0c3000d43b6163874aa1d7030c08a50e983f20652873cb850f721edc35390bd0e95439673b841d1c7d438e3dd87b706b60d3437d86fd09d209f2870c2611b7d437e1318244a1b7031486d50dd819e001a86dc4a501c543663dd87b9094e1b3286ac36921a9435e01b8090a1ab12941bf50d187d20f92861c41d07cd2d3e3de87b921862d3a865c3f107c92e163dc87b70bc6184c85e874d0ba6172c2a58529031a0d341af820d0bca178c8658e6903e20f9c0c687bd0f6e0d6c1a68413083a38cc86983971cda139c6d9828504d62e043248b84a19714a40c6834d06be08342f183e521aa07c486590d0a1ab430c0e550d38f761edc27286faa1a33804867c2bf0489433601b80af0121432e3dd87b704b61bf4864ce7704c63802863c377081543162ee85cb018e139c1cb8115087e021c00350c38f7a1ee430f8621176d2d3e5a7861b169943062f290bf806e001a85ec355069a0b1a85dc53f1c9d42e671e841d1ce942de0eb83f716c142d62f285e309ce122a859c61f0c423342858c1f11b6d42be0f881cea15b07c472e50ab88a208942f88688a15317742ec838f07a5) (ReplayFast.packedGroup 6 0x1fec8a0806f133e26040be8145026a0abc4e0832704b603c24e6c50108da170c2488843138b21bc41b49c188b20d3417e831f0b46265c2f082490a461ecc4d448498f8a21242e147fb862a1fec4cc49bf829a13144dec2d3026926ee2a18138935b0b6c1a2814d0022003c00581790142027c0098015098a07cc0b3898102fa22742bb80d10fff052402880068ff70bf418d8323132e26b43d7824885b70534008800f0012002c0bc80a1013e004c00a84c503e6059c4c082db05e205f44c7889d00d2033c06d89a1030626443fd83630472269c3ff89b5133a26de2bd89a3934605224dac55f0c3e1d024d1c053000d20b62e3843a8fff003c008801501ce004c4c7898105e2060c4c882d5136d1fee3dc87bb0f7a26ac4d489a70ac20b8c356850b0c3a125c0ec883910c61fea16dc14d0022003c00581790142027c0098015098a07cc0b3898105b60bd40c5474183b20fec3ff85b5909620b216dc179013e00440a684c5001e002400580a1002600540f98167132a1d044c0817d1336263c0738363046208e41158991134e450416d87b500de267c4d185b5029215542bb857b0afa26844ce89ab0d6618840ec876d0ffa215c43945b582fa05142da49a38f6a0b6c2bf85a30b3a26b44d1830f0c9603c414586df0686448c4d9c811135f21ec43c45b588b226542f084ff0a2e148c28e89a3135203844d08293018a1ac42da85570a9626923a0c7ad0f6e1ee43dd89ad135626a416f86af0526093440487bf10260d0c182813482cf003c00581790142027c0098011002a053426281f301ce01a40bd816702d20c741908325137e0bf41a285c50b8e17242d085a5136605244de89c50f5e09244dd89c10e8226bc03789b49383270403789de8e830d3406d80cf0022002c007825922c61d041ee81b30e02452c895826120791d061b2913b00a60dfa124c2d3051608f41a187410491271e4378808938b271c03789ee937b26f403789d4937726ec03789cc93672614037898a83e7039c034817f226a13fc2e385cf0bb2148429285270a3605a45458add15b62b8450d87b301aa2acc358829303e616d42af856115ae2b8c17c836302920bf402e8a9505b609341a18741901221bc40945b58f66125c41b87bf1086217c2e184cd0e3107ce118822b152a450416d824d10121efc40981f3068513160a680e70022004c04f817900d20024262872d0e820a241a3834f22b626cc4c782a3053a26544cb85b5059a45324d9c34f068e0aa48a482cd15111d06262910f029a039c00a80110026027c050817900d2002c004800f138a1d044c789b313b13c56291872893b3266c0058009001e276478c834d06920d14396813b0306264479980df1e2a3c6c78782c313320c4c18a819e9e330d341a483450e5a04ec06e80e51e32031428e8f151e5e06cc2a083dd134a17242e8854c93b300240079093001e062c16289d89367003c00880e7138a053400a8009001605e40508013098a1d048a9834513653c561a68349068a12bc2598f150ef20b944d549b38e5a0b3c4d95153801e00444e2915722a60b9c4d951538e5a454a8abc0110e5a062c0ef9153859a26ce16289988e83039c89a91670a4a26cc1a2872d059e0b1456144c5a21e053407380150022004c050817900d2002c0048741098a0d1c1a7835706b6456c69d898f13360a8c0d78f19932a0b7409d8f0f1e2a039269dc2a522ad13163a0910f029a039c00a80110026027c05081790016002400789c51a760d141a4834d098a459c4c7899b1e3226440c58f3385c2001406280d31342158c0a087e50f861ff479981d8a273142c24b4f338c32096489c81b31e6626741bf86211e5e14fc4d589a50ade1df2799c61908be454c34d8f32a273186478781c706fe18048a98f33934e18744d54f198306053407391671336265416e8005069a0d241a2813b018a039428e8f151e6e3c3c78c81b307ba17442f4869f09693c661a483450c26079278ac4af06ee12cc4ce856702821f943e1882b07f618643be89ab0c36269c23286010d3513160078009001605e4050809f0026004400a910f0e82039c4e28d3b069a0d241a2814d098a263c4cd91390276037406f851d1322227412c8f1503661cac4d48f191e660f641ee8f310ba2116438384b5072e139479a4f1985c212bc1bb899d0ace05043f287c30ffa076430c86210efa26aa78ac9911e1e071c78c83770c0226744d3861f13da3c5289cc011001e039c4e2814d00260024005817901420054262898f0306003c00880e7138a0534004800b02f202840098015098a04ec06e44c58276039c89a84ff0a421494293851b01c62a2c56e8adb15c2158c3d98183152a0b842624d3b829a039c034913922ce263c69d9093031534ee8b3899b027601a40c1899505ba458469d82f713561ec42b481410fce1f1443a87690d561acc35789a1135214748b1c6030e5545864ca87b90f7634fc4d589a901ca1abc2598d54a27304ec07389b3131e424c06e5125a24a1ff2849c2531a7726dc69d909322720afc69c5093857e3c3269dc2bf1a7527b63098640936704ec073913513da13fc29085250a4e146c54a8add15b62b8417085630f6613160a087e10fc61efc3e08843107213142484741a21e053407380150022004c04f817900d2002c004800f1366424c3a045b585ba)) (q (ReplayFast.packedGroup 6 0x467438e885f10c2219c3df87c10f8a21b442987dd2346275c0bb8121001e465c4ab91a5844e115434551a38f721edc60c87ad01ae03546018bc50ac2467e16f876ca33b0a6414989d701aa2f128cdc2e50ad21c743b6919990be45ce437886c938b1edc3dd8c1722e62c7414b846b0f7a1ee43fe863d0c7e2fe460c87ad138a300c8cc919b0e3a1abc5e2919d233e465c4ab801b234303644eb51978bba0d841af9196a33f1ef43dd86071a2d46763db87bd182608943dd8c17052e2fe430c87ad001e06ac3f887f30f821f0c42987db0d161704228845502422fec4ab802513ad466e3d687b90f6e30643dd8c1717f211ac8b98b1d052e271460187fd11b2141460584790bd146663db87bd182608943dd8c17052e1ee43fe863d0c7e2fe430c87ad0bba0d841af886110ca1f043e188530fe61a2c0d58455001e255c8cbc05b01812716356850b0ac21c7424989c510bd463e3dd87bd0c0d461635090d8a2e71ef43dc87fd0c7e1edc3dd8c17183223641aa834d22e617a43538183178a1abc8bf918497f31ff43db88d9231e2fe48b9c6a10bd12fe68c787b70f7a304c3dd8c170bde2c743fe87b91832236431f8183178a1abc2f491730d4e45fc5fc42db8d0e01a416d519590c621c28bcc7b90f6e30643dd8c1718061ab43de8c130bda2fec2f78b1d00520ef48bc818301c146463e387dea31f463c3db87bd18261eec60b85ed17f617bc58e87fd0c321ee460c87ad0c7e18f40c18bc50d5e0b7c8c8836b06ee300c28585610eda21c43e08839092d46463db87bb182e1ef460985ed17f617bc58e85eb0bba17642e984b507ba00a4072805d22f9463e3db87fd0c3223648c785e90f6e1eec60b87bd182617b45fd85ef163a17742f585d907ba00a44eb85130532009c4ab8455044e05e400786ab0f7230643d685d306c20d548c886c3178a0b7c09087d70fb21efc3e0886d0f9a1db405685690076464e0a48a4ca3231edc3dd8c170a260a643de8c1308aa089c0bc86ab0f723064601856102421f5c3ec87bf0f8220dc3e68497001a02b28c7c7bd0f721ff431e863f0f6e304c3dd8c170bda2fec2f78b1d06ee462e0c186d48ffb18643db87bb182e1ee460c87ad0ffa2f140c586af05be0a4c319824d17fe202c2b287c110e21db23fed18b0ffa184c3db87bb182e1ef460987b9183217741aa834d05922fe48bf86ad1806463c4ef864503062c7430385ef2319463e3db834d06aa0b245fc87bb182e1ef46098bfb0c0a17b48c6cdf9058239928c5c5e323131eec3dc918784b21b3a8c2c2c917f1460e25986cca30330042c88ac08ffb184c01d86190f6e1eec60b87bd18261ee460c8355069a078c5aa818b04420b8c0ec87fd05921f0c5fc87e522fe1ab460180d901b6275c52681770ad205028bfce7f0582380a8bcc0c5018645e28bec5d306c20d540a4517b818605aa8bccdbb1ca21edc2ec85cb1c7a13d42648c0aa2ef364c3db85dd06c20d7c69180bf0132255a8bac355069a2e14165517386aa0d3435382c8a2e3390420e8e7aa2df1ef43dd8c8b0c36333a8b6c7bd0f72184431e49b78f7a1eec3db89b70cd945ae73887bb0f6e0d541a682cd058a2fcc62286db1881459e37e8e6ca2c3139c88751578f6e168c2f051538ae205228a6c31702d945262ff872a9473452416c82d51471452651982e314bd45063d985050b02170a895c2891029443e1b38396950f117c543426984d20502849c5cb08753cce1a685cb02d926d616a89b495c7170c571878c9e33170c8918ae3935e2102570c36909e92b763df880904992b6e18d8ada951711645454adb84562b660cb820a90f321e443d886a95af05f4175831306c52ace18d8494954b26b42a54a9580de01b44c94a918d3e17a2546c22903c92a2e2ce838f08752a1e1bb83d48d371ef4232869a950b34f469f836293bf0ddc2b9840c93b31ef434d49d5933e01ac4e149cd90260d0a4e0c1e7039526fe12d8240937b19e432a49b78bc61bea4d9c1df06c526b624284870d4e153a4d4c9a900de01b455249a995b201ac5c849a786ca0df24cbc9b30685263e34e86fc82d305ec0b447fb86ce001a3a0c6a30df513163e3884c892b065c13e42db8c8e0842144c7c110c109a62e187e110de210a0b3c5570b02273200ac179013e004c008814d098a005403480e7068e456c0b3898f055626a41518995053a265c3d98249229a0d3c163424985fe09220f9c0d1000d059e14482a505520a7c1568a0f150e2a1454880d7151a1ac428589bd0f66093440487bf1026217c1a182690e31005624a82db069a0d240a68011001e002400581790142027c0098015098a07cc0b389811336263c06d89a1030626443fd899d135a157c4da89a708ca180434d86190e8126b6007800b002200540bc80a1013e004c0a684c503e6059c4c784950306264416a81348ff70534008800f001605e4050809f0026005426281f302ce260416d8345092a033c0be889d136d15560be857b00ba052224ac00f001605e4050809f0026004400a814d098a07cc0b3899503160b6c1a2814d0022003c00581790142027c0098015098a07cc0b3898102fa26b44d087fb029215542b8857d134a26ac4df87b10d6604d4399876910e21f0441c853f09291fee0a6801102ce003c00581790142027c0098015098a07cc4cd80e705b6) (q (ReplayFast.packedGroup 6 0x2f12414c4b3099b1edc16d88d906fa1edc60185d30bba0ebc3db87b918321ef460982db17f613342058bfe8d0b1ef43dd8604899b186c1b68e1e85b70ebc3db87bd18261ee460c88d9099a1a145ff861b05b60dfc0058e1e85b71774266800f0bb20b6c1ed85eb18020dac3db87bd18261a145ff844d0f72306430d85650f76305c46c87ad06c20d7c8bb803b07f620a441587bf0f862144439868b066a089c3b689570d5e02fc5e28ac181a642fa16dcc0106d60ebc3db87bd18261ee460c868517fe186c675844d0aca133400787bb182e1eb41af835b069a0eec72c85ef163a071c0cf917700762b041fd8c0f10521efc3e5884310a2170c8bc8957044e0b6c05451798f6e17741b0835f017e020c03f9180a2ef1edc3428bff099a003c2ee836106be45da600c7b70d0a2ffc266800f0bba0d841af8c0122ef03048c989569803133400785d90bba0f548bb8ac18f6e1ef460987b918321a145ff861b099a003c1d785dd06c20d7c00080371e6602fc6c48ac112ae05340368db318020e3c08a5177899a003c2ec85dd07ba17ac3db87bd18261ee460c868517fe186c3dd8c1711b2001c8bc80d30d5e2f12342c4cd001e1ef43dd85dd0bb21a148bb83770c0e0f728bbc7b70f7a304c3dd8c170d0a2c742f78297075e1ee460c87ad0bba174c60186ad0a16158438e885f0f7e20dc24b836b08151a1634283af22ee39ac8ce83af0f761ee436a8247048237ea8cec3af0bba174c86351798f6e1eec60b87b9183223643d68c0f000e034c0688bc5149a0a4c8cd5177875e1edc3dd8c170f7230642ee85d30d5a431c6014685875e17742e98685081542a60698006981f1edc3dd8c1711b2144c4eb80cd000d302e3dc87b7183215a43de8c1308aa089c0bc87bb182e1eb41b0871d10c21f043e688450152170c0aa80691e662b02342c7b70f7230648d387bb182e1eb41b5837718061ab428585610d0a17ac38e885f0f7e20dc24b46858f721edc60c8377180615843dd8c170a161ab43de8c13099a003c30e8b55232e255c22a8179075e1eb41b0835f06b60d540e38183033e2f1436a82df1cbe19e473a820703ca364c8bb805d149a3ccc1348155158113361d787b70f76305c3de8c130f7230642ee85d90d0a17ac2f78b1d099a346c1ee861d0c362d545ff818306ee2f1436a86af1a4513363db87bd18261eec60b86850bde2c742f583af0f7230643d68c0f233a00a401389d712ae05dc289845522f22ffc2b2861b232600ec05687cb0f9a1f3c3e887bf0f821f0c3e288290fb2211c42c83fb023e170c343836b084230048548c0b0e02133473651938f6e1ef460987b91832186c1d7835f06aa353402181e516a945e63db87bd18261eec60b86850bde2c7401389570052275c8ce8c0f075e17742e9836106aa46a42088377235645e45aa803f232545e63db87bd18261eec60b85ef163a1ee48c59178a3571ee43db8c190f76305c60186ad075e1ef46098d4d1aaa187436a818316a946a63db87bd182611543dd8c170a2605dc01d8bf9815a27163e687c10fb204820adc0e70f721edc60c87ad0b960d841a6856905ca170c1a1815b02d62b02342c3af0f6e1ef460987b9183217742e986850c3a186c5aa8bff234e2fe44e284110076016c02e8957149a05e4113856905ca1ff43e587bf0fc205028d3c7b70f7a304c3dc8c190c3a2d543dd8c17052e0a4c58e81831789468e02a800697f31edc3dd8c1718061ee460c86ad0f7a304c342861d16aa2fe468b8d230daa46860c1860697f31edc3dd8c171806142c3dc8c190d5a1eb438e88650f861fcc43087c10f9a1ef460986850c362ffc30e8b55075e17742e98c0f0ffa10441e88e5f03561b540c18b1c8ffb00ec02d895702f21ff2342c3af0f6e1eec60b87bd18261ee460c87ad1a3639641e383d1181e1a1442987c110c246745fc8c030d5a142c38e4bf98f6e1eec60b83af1a36467472c83c707a21ef46098c0f0d0a214c3e087f117f2144c4eb802903562c728cec29705322c7401489d697f30ebc68d8e59078e0f443db87bd1826303c34288530f8221843ec8ceb0f76305c3dc8c190f5a1c7438d86af17f22f1408f91a08d0b0ebc3db87bd18261eb42ee85d30b961a2c342844d088e11543238bff1802255c20880af0881303e1128227163a009c4ab4bf981ce1b5c1d787b70bb2172c72c83c71c6613ec2678c0a938b0ebc3db87bd18261ee460c837717fe186c68d83d11cb11ff622a80ac875f2fe43fe86190f6e1eec60b87bd18261ee460c87ad0bb2174c2e5863f0c7a27141d785b10b721414285850f0a26302c6018bfb13ae0ddc25a86ab01ae036452686cf05ca1a743b684f710da048c3df919710a2255c40fc2270d150ebe4e287bd0f721ff431e8bf90c321edc3dd8c1718321eb42ec85d30b96467435586ad0d5e300c5e284b501b2036c1b5837713ae29345fd856905ca0ebc3df886d0ed6152c2a18c0e875f1edc3de8c1308a21eec60b829902ee1eb42ec85cb0fae207c42f811d075e1c6c07384cf0dae13dc605519d97f218643db87bb182e1ef460987b918321eb42ee836106be467452681750ad20b948cd876d06720a5c14c886d10ea2c744eb87bf0f8a21443f3868b0282114422a803b17f6255c01480c0a33b1ef43dc87fd0c7a18fc5fc86190f6e1eec60b8c130f5a) (ReplayFast.packedGroup 6 0x1ee42e5835f06aa09640c586d50d9e0e54253869d09ee030c00380dd00a20792600c259180146b61f88e26a35717bc59651a98f761ee406b80d50da932562ee85d907ba1ef43dd87b7140e282c64a89e2a34f007c68b519d8f721edc3dd8ce10f7a337c2ee85d907ba31dc2f6801d1a2d464e870861b19ba445636e8cc6a1c31eec3dc87b719c21b746664c998c3e2df2605c7bd0f6e302a64ac5ed075e387462bc39d1c5d18363de87bb0c1a1edc66e8a07168631c42f980211a2d303e70390e11bcd302e30d862116ed2ffe3dd87b901a2033c36a4ba18f7a1eec2ee85d907aa18125b4c4b306fd2cc613d870095db0f441bd4add8f7a1eec0dd86068fa71f1c3e94a6d8036345a4b3c14d1b0523be14c89c482b3056412c896682b3259c5ff82470f761edc64c87bd192a056459885ef13ae23bc3dc8c9b15ba1ab46418aed1cb21d5c3b18e6514da2e8456086150bd21a8c3538df91cc2303c7224ac186be0d34560821094db1eec3db8c990f7a32540ac8b310bde079c53686151cba07c40cd8dd694db079c3dd87b719321ef464a8159166217bc6748967044a0a5c5ff803b0f72326c3378e5d03ea036c8908a6c95db1eec3de81590c0d2b763dd87b719321ef464a81591815259e0c4815997fe00ec3db87bb19321ee464d87bd192a1eb40ac8c570a1e11442f6896716d2060c5ed86af15b9259e110861d05c6076434591150ff105665ff803b0f6e1ee464d87bd192a2bb4007802712ce05e41138455015a1f2c3df87f902b22f6c0c18b690c3a0b8c0ec41598f6e2bb401489eb004e259c3dd8c990f72326c357815895db2ffc3db87bb19321ee464d8aed0d5e1ab45ed8c830306036c609c5dd06c20d7c0338065006e02fa576cbff00761eec3db8c990f72326c2ee836106be2bb44b380bf006e304c53680650ad20b940c18bdb052645960ba916498272ffc4eb87b70f72326c3de8c9500ae304a576c9d70f6e1ee464d87bd192a2bb40c18b690c3a09647354aed8f7a1edc64a8455044e05e45ff803b0f7632643dc8c9b0f5a2f6c16f8293049a20243df87cb102602a41a180690f6e0d84799815315d905663dd87b71932144c14987b919360b7c3de8c9508aa089c0bc8bff00761eb42e58361069a093440487bf0f961f5c40980a9023a0d0c03480e702b205bc5764bff93ae0d7c1aa81e517fd4636289812097ff2ffc3db87bd192a275c3dc8c9b18272da430e91111cd52ffe3db87bb19321ef464a8c130bda315c2f78b31182e259c4eb87b919361abc3568bdb1906060c5b4882917fd305e2ee836106be009c0604c1393ae1eec3db8c990f72326c3de8c9518262f6c8c691930306305c5b48a6d0c3a39ac06d86ad1905464e4eb835f06aa07940c3518d8f6e304c12c8bda982f1edc6098bdb182e275c3dc8c9b0f7a32542ee836106be060c0e28b69018220a44b351818f7a1eec0d986069827305c4eb87bb0f6e32643dc8c9b0f7a0d6c1a682470d5e304c73586cf1bf61a743038e6d0366323e6478ddc98271edc3dc8c9b13ae1ef464a835f06aa304a647c27f185b098c0ad4c1786aa275c1af87b70f7a32543dc8c9b1cb2304e30e81e516d1303e12086dd08e1275e3dd87b719321ef464a87b906aa0d3432289d70c7a184c0c1860716620b242f7918d1859302e59885ef0c0e397a4ebc7b90f7a1edc3dd8c9919362f6c60086af0c7a184c4eb8e7e98031ef43dd87b90d9e178c31e4bff81b629b25fdc7e110de1f5a5aac1e30c892c763e18854949b013400349d78e5a1edc3dc8c9b0ba6172c1aa834d059a153c6168733191d255e1af8355000e060c017804d03c920a609d81d10c3a00fc0338d4c90471ef43dd8e5f0ffb071430644cd8f7a1eec3dc87b719c233745bd861b00b632621d7cd0f1a160e6c68b42db90ae208a0adc7b70f7a304c16d8bfb08a21eec60b85ed0f7230643fe8b550c3a1eb4110868b10aa1f0c423881710a61f043ec8829075e39ac3578bc51802275c14c8177099a143c06d811d02b629323fec7b70f7a304c3dd8c1705b62fec2f683af0f72306460586af178a1ff45ff861b1cb2183e3de87bb0306183a3fec7b70f76305c60089d7053205dc16d8bfb0a1e1ef46098451181e2c7402e805b149a255c11387fd0f9a1f3c3e087c30fb2205c423815b023d2c7660787b70f76305c3dc8c1918161abc5e28c0113ae0a643de8c1305b62fec2f6850f08a20ebc2ee85d308220dac0c183b5163a209c1129179835645de3e387f698171edc3dd8c171802275c14c88290f7a304c16d8bfb0bda143c22883af0f7230643d685dd0ba639ac38e861b10ca2ffc3e18823181e0ed4605836b0821303e3db8c0113ae0b6c5fd800f003a465c4ab4c01899a1edc3de8c130f76305c16d8bfb0bda143c3dc8c190f5a300406c8bc515bb0b7c149871d15ba217a600c4cd0f6e1eec60b87b918321abc60048298f7a1eec16d86051051302e01d87b70f7a304c3dd8c1705b62fec2f6850f08a21eb414c871d10c21f0460581770f9a293402b8957044e02b2605c03b0f6e1ef460987bb182e0b6c5fd85ed0a1e1ee460c87ad2336302c30d895700b62ffa414c6ab099a1edc3de8c130f76305c16d8bfb0bda143c1d787b9183217742e98e590c3a186c5aa8bff1052104401d805b00ba255c5268c0b05320a4c4eb8c0181b2)))) (q (q (ReplayFast.packedGroup 6 0x9265d085d90bba0f543ff86ab0f7a1edc3d6835f06b60d541a68c710a12071c12c918903162f4434f919705260b7c12682c912c620246118179044e1efc124881302b60d0c0cb8301172d14262ec85dd07aa2e845368e1d0016345a248c7bb0f721edc2ee85d90b9612348e084910a121ab48e483d50c1e1b543668ba123561a74350818309e629b47178e1d1a2e3984722839d098e31b2307c5d90bba0f546918e251c7a0e748e187bd0f72474c8bf863f0306183c5368e5ea2ff1edc1aa834d22fd472628486ad0922470424687bd0f721edc2ee85d906aa0d348e483d323a2397c7128e3d14da0e6c8e191d3030618fc8bfc613059245fc61151d386aa038c2aa818aa3a31eec3dc86d52356060c2ee85d3005e442c057840ca3971f140bb87dd024147263de87bb038a181a8d5c7bd0f761ee4366916b8bc618fa536c7bd0f6e29b42f6916a94db1ef43db91ab18e124162f78a6c8a131244284890493471fa442049058f6e1eec3de8cdd238217742e589a3238e24142238455195625f4057843aa38f1774665c5d308192fbe2e18b0f8fb2218c42249a38f6e1eec50587bd19ba17742ec836106be0f5463a8451120a03044be801d17420eba482c7bb0f6e24148e0803b1346014c00380cf17fe2fbc35991c893471edc3dd8a0b0a1a471c2b0848d0f5a174c2e58a8101be0b94062919504d2152c665858119ad14268e387bb0f6e241424891c10ac217742e9836113462a0417291cb0d662fbc06580070a122c3c2068b7b806e3cca284c5dd0ba61424007840d0f6e1eec3de8cdd00760154027814116f625f43f2822108aa02b48e7c7c30f9d14263db87bb0f7a33743d685dd0bb2174c2e583d518ea1424228840d007600dc134843b0b2232aa8e5c7bb0f6e470424889a315020b948e385610f5a17742e9876d10ea1f143f38141007610328e4ce3d0f761edc06280c3232a39446dd84c91995268e3dd87b7120a174c1b083550192268a8e3c7bb0f6e05d40bb8a81141646a406a8cef0d662fba248d1c1091a1eec3db85dd06c20d7c1b2840706fa471c248817702f2282c4be8025018112463db91c70f7612442808ccb0a1a282c1b2848d2382101c2e985cb06c20d540a48a812392152c2a7847f22a947268ca87bb0f6e17642e58cd7239213ec27a86a5091147263db87bb020204bc58747e990f61fa28cac5d90b96031406184f489231eec3db91c70f7a33748e0836b0ac21eb42ee85cb2392472c24891cf0b8512468e0836b238e472420385d306c20d542d681490ac21eec3db87ad0ba6172c8e88cd70a96153c235872d09221dac8ca8838a3a312343dd87b70f5a172c1b0834d02ce161c6658b0f02d6040406180dea39f111c22a8cab12fa10e421d8083239b184433751cb8ac21eec3db87ad0ba6172c42187bf106e21b4248876b08d61cb42a4853d19ad47263dd87b706aa0b941718a810aaa2dea8e3c48d23820dac1f485610f761ee43d686ad0a16125c41b88390f7e1f0442188710eda0cdc8dd87ad1c7a0f8c20a841b0b85470624691c1238b0d941bf51c39c7a1edc2ec85cb018a030c72884f51b76132463651c18ffe1ee43de864502b21eec3db85dd0b9645b421c91c50d5a1acc6558bef23864704708841d1c4547162ee85cb08721edc2ec8e3d1c4a39d41b6841d18ba441c1e951c38f7a1eec8d051c18f761edc2ee85d906d60db41e98c74a37f04845fd8140a37b0d840cf810d010a3cca3ffc7ff0f721eec8ddc2590da9326612d86e691ff0d84887810f010e3cca3ffc1590f7a1ee43db85d90b96123425387ff06ce179448089070c7a186c7198e47185a13cc73684c711fd1ffe3ff918897e30b0c12247ff96d22fc43ff86c3191f06c40c44c2d8f761edc34e86fb096e11c2600c7bb0f6e30b23ffcc01094e2da45f881590f7a1ee42e9836106aa461c0ad91890bc61a74361863d191e302c64c812301861ffc06e4c998bb2172c27b8c99181d46e63dd87b70df9461e3dd87b706b60d3413e827f0d3a30b627886fa98032da43dd87b90bba176461683d318021a748c34c0196d22fc456e84a702b217642e5835b069a13cc13f815b236a303c64c8c01191d46d6091919381860442616c4a716d22fc40ac87bb0f7217642e5835b069a300412c81890d9e07140d8869d04fe13cc6168c8f02b6326473091031c7d32663de87bb0f6e464a5b4c36516d12fc60ac8bf11742326462b8c010bb217741ea87bb0f72096436a86cf094e1a746164c57875e0eac62b4c2d8b96176427987b7185a31b468dce331c8e131c7364c9997e22e842ec85dd07aa05646858e111c3a0e946168c011c3d30b63de87b90f6e31dc30d8c7097e31eec3dc835b069a2fc460091b51a360964367869d1c4e460413f8c2d1b99302e3de87b90f6e302c64c8cde9a37346c8dbc3f102b146d60ac8ded07e237ea8d9c54108e946be70f8d1b8016346a647cdfb1cda0d6c1a68c8e97e305642ee85d907ba30045f891aea36309640c4516b8be62d0a5f8c35f069a0d541ad916923520d9c35587bb0f72174c2e5825903161b543678395094e1a7434f810302b6079401d854d17e215948d8861b1c8e39b4738854122d546c63de87bb0f6e337453f8bed051e0b948b24bf18f761ee43db8ce117e23364541828f05ba15748b251af8bba17641ee83670f76) (q (ReplayFast.packedGroup 6 0x1edc3de83611e662c2c1aa834d025a25f61638c488f8b0d7c1ad8355069a1f148b449638f721edc3de8cdf0f7625f466e47c580761ef43db890112c6001c1b087b90f6e1ef466f87bb19ba1eb42e985cb069a031406680cb019205ac65c8bed0daa29fc58585610d5a0b7c67785090fce04bc3e28cd310ea1534396876892c70d843dc87b70f7a337c3dd8cdd0b960d3401b816f1616258c53f897d81ae46a40298051197205643228b770d5a25be3108e6a92c705cc01d87b90f6e1ef466f87bb19ba1eb41aa856905ca14243f087bf1026258c5bb896f16860a5c10e834306120c0c0ad8b1f189125be3db87bb0f7a3374014802318e225e410f815c92c71ee43db87bd19be15a40b9803b0a121f843df87cb006e003c1af834d009a01544bc8159089e02b410c822317722d0c0d8820a82bb1ef43db87b919be15a422987ad0a1e05d442185c30b1a331c40987cb05ca17641ad80ad0152003c00e815d140e0d0c89a828f0206056a4aac7b90f6e1ef42ee85d30b960d848e3805500a600dc53f8f3308162c2c0978cd30a9e184c31f490585321c64090886711d7212c3ee481f84361a2a29ac3a304920e6c248d0ad1bad09266e981f11c75007e3de87bb0bba176400f83d50c0a09221d1ce2303e23732124c5d90bba007c1ea824909221ef43dd87b70ba60d841af83af11d631c463a8c63096a031429a8e5f0d5e2f4406c8c9507462cb44828963018242fc05f43a3803e0ebc2ec85dd07aa1edc3dd8c75049214d472f86af17a21ef43dc8183074618fa29ac5d3003e17643db85dd07aa0ebc3dd8c750f7a1ee453683a30c7a18fc23fc1e308190e8e3db84910bb2177400f83d518c61eec63a82490b96184421c8c5d07462f4435790b887471edc3de8c710f7217742e980db030629943228b5d02ea15a4172840d044200ec0ec91250a11007e3de87bb0f6e17742ec85cb06c20d7c1ad836508fe0f6c1bd837d080e1294060801f19ba31d44be881f168e071c1d185351a1e255468f861110a210ec33649558f761edc2ee85cb0c8e107421c8caa8a6b1eec3db85d30b960e94715854b0a7e335a1d1c35f0f761edc3de8cdd0bba17641ed8c7506c203044be822702f211443d685d30b9638bc68b8e450d160e8c00e885514161f0c06b8847150215a42a585c30a6a335a40fc5f1234d007e1b285dd0bb211fc1ed837d0b96007c21d84390c220d6c1af8851038e207a428c7bd0f6e081c337481f8f7a1edc33780890e2f42a40c4401f8f7a1edc00f85898c2219b200fc24908fe17742ec83db06ca0df41af836106f6101c06085890f7a1eec3dc87b706b6007c0e387150e2e31c44b18179044e207c3268b97032e107471e86af0e0e2f4471f818322d61bf240fc7b70f7a31c422387ad1cea38ec34386af0e22106c42a8bd10f86036c4238a650ad2170a38bc7bd0f6e17b44bc8717074a107468f47178f7a1edc71e8d0f0d5e00745f680d9140d1c56717841d1cb916263de87b718ba32a44b685ed1a2e397c00e86af13de03645ef401f8bba17641ed87b714da38bc68b8e5d083a317459b801f12d911fe3de87bb0c0a12443de87bb0f721edc2ee85d90ba6172c23f8cbb150e12940ac863d22da184c21c854919560f7c66b447f8bd612443de87b70f5a17742ec836106be0d6c23f858913ae101c54380c1197232cc4b7817908aa089c345885110a621543df87c10f8621b43ec8861102e1c5c5f0881f0e2a255414c828f13ee056c081913492ab1edc3d685d90b961c6c36b84fb01ce04744aa89f68e2b1edc3d685d906b6144c38a89f7226a255606a8101020629cc57c815b05ca0c241a1481f8f6e1eb438b8be112aa1db419982e50e3a29cc289881e92ab1edc3d685b10ad21c745398299103f03544fb47178d5e0a4c61185b10e3916262f5836504921ef43dd87b90bba174c2e5836106be0fa4322837f0c7a45b425286130872181c2a4914118ae1efc42885890182060c38b86af1c7a39d420e91068e2f1ef43db87ad12aa207c5f645898f721ef41f48b548a130b940a0447f892211fc2f5836b06ca1ef43dd87b90f6e1eb42ee85d90ba6172c1b0835f069a1c5c54384a502b2191431e916d0aca184c21c86070a92450462b87bf108621442c480c1009a00ec1fd882b000e1f0c06180d310e605ac6118beb156e05cc28445898a0a1ef43db87ad22fe16242e18179067e1a2c4bc517f994625b40bc850898af15943db87ad10da308c62b83df03062f7a8a0c7bd0f6e11342228ca898af1edc0c18bea8e2f12dc1b287bd0f6e1eb42ee85d30b960d841af8cb906fe101c060896f02f21154113868b10aa1f0c4238509196e152c307c0c5090d11fe2f587bd0f761ee43db87ad0bb2178c303863d0c7e2a1c8cb8cb912de1154113868b10a2214c3df87c110da218423f860f196511fe3db87ad0bb2172c23f84f30dae1bdc0c1815b17c20a3c357871688ff1edc3d6847f196e060c2ad8be118471abc8cf460f8f6e1eb4282818317c21abc149871c8a13156c8a0424989221ef43dd87b90f6e1eb42ee85d90ba6172c1b0835f0ffe09241b284b3080e0df465c8cbb0d9a03041ed869d0d3e1a844b785eb09e615240bc8455044e1a2c6598cb710aa156c3e18847228109263dd87b70bba17641ea8ba1075e092463a43af98ae0ebc70883a51c39) (ReplayFast.packedGroup 6 0x47207cc7b90f6e1ef466f87bb19ba00ec07c8a0702ee144c14c81d916f607643dc87b70f7a337c3dd8cdd02122fb43578901034e001c0618bff1b7507663dc87b70f7a337c3dd8cdd02122fb43578b2d161603e450382990a2600ec3d6835b069a039c074815b05021b5c38c885f0f7e1f840f681d914fd07b60bb85690a1107663db87bb0f7a337407c8a070532144c3d687b919be04245f686af01ce2cb458580e902b60d6c1a682810dae1c6442f87bf10da202416f890106aa092c0d3800701a232e42b087690e5a0b0c40741a78f721edc3de8cdf0f7633740848bed0d5e01440298b770c8a05643ff896e82bb04b462441098f7a1eec0ae86070f6e1ef40ae8b43165a2c2c07c8a070f76337408481d9030e085c64a410983da1ef43db815d0bba0b8c2ec821d07b6066c0ce87c316862cb458587bb19ba03e450382990a2605dc3dc8cdf0f5a0d6c1a686ab02120a0436b869d0df61c64366838f10c20ddc65487c102b21644222884514c904260f6818d0f6e1eec3de8cdd01f2281c14c851302ee2404073810912f2006c111811f034e1f6c361c8570fe504262ee836106be02fc5ef90bf0212443a10ec7c302ba03e4007802b043a02bc4aa815d0f6e1ef4480818700ae442c53f837f0d861edc3de8b2d161607b448085d30b960d7c1a6819b0bd2084430a8549025e334a3e1c15d05c61edc3de8b4303da17742ec83dd001e067410e86ab0f851f160bb91be8f871edc3dd87bd19ba03e4503851302ee1eb41ad834d03b2241436b8280843b1edc3de815d16862cb458581ed031a1eec66e80f9140e0a64289817703b2048464a87db042e1f0c5bb87f3043a069a171c0f90062183210bc1ed0f7a1edc0ce86d723022d0c5968b0b0f76337407c8a070a2605dc3dc8cdf12021eb42ee85d903c6085c0758cc70dee17a41718cb90d5a397c4828a6d001e006c1ee897900b60dfa171c1ed0f7a1edc0cd8b430f76337407c8a070532144c01d890101a62b040038669009a0154654897902b2111400d822313ad085e3dc87b70f7a337c6dd87c50ec236ca0ecc7b70f7a2cb458587bb19ba03e450382990a2605dc3dc8cdf12021eb41aa834d01ce030c08e80070fb21f04163881518920b641818343044608744bc804d16ed05763db87bd165a2c2c0f687bb19ba03e450382990a2605dc3dc8cdf0f5a060c5bb82e302ba039c061811d021a1f640cb87c1177220541868217068505763db87bd04b2060c5bb81ed036246045968b0b01f2281c3dc8cdf03b2057465c85610f8a1fe457c415d8f721edc3de8cdf16ee0b8c5968b0b01f2281c0bb803b12021eec66e80d301b6001c53f8c13009e15a40a0837712f21f84638821f10de057264ac35b069a0a040ad80e91b7636bc3838dbe83b31edc3de8b770f72337c48087bb19ba17742ec85d306b60d341ee81d918e21ab41d78cb9072a0e4c25a8c9509ca0a024c7c7bb0f6e263a65dc7b70f761ef466e85d90b9636fc27b911492ab1eec3dc84a30d421b323fcc7b70f7a07b41aa834d032e2ee40e4897c83b31ee43db87bd19be2ddc1718b2d161607b43dd8cdd01f2281c14c851302ee00ec48087ad0bba17641ad834d07ba31c41d78393072a32540cb8bb9061a085c1a18813102a1efc3e087f910c2076438c8c0b0dae056414089550212001a64ac7b90f6e1ef466f82e3165a2c2c0f687bb19ba03e450382990a2605dc3d6815b033e03a41848bdf12f2087c00e8c578686047c40a8bf990c61f625efc5dd06c20d7c04180be965b2d1c3db87bd12022cb40034b7b94fe15a42848bfb02392d7640a8342968f0d845bd4b2d8b960d841a6917a901f0b2c62441ed8f6e1ef40f68901101e43ba540c72d0a9a334a407c7bd0f721edc1b0835f069a00dc540820b1e662ee4585806b12f2013c02681590c8a302c4078ddc83db1edc3de80f9140e07b43de87b70b960d841ad834d02d609f45858af981d2056a540c7b90f6e1ef466f85d30b960d541a680371ace2e14166854f1b3631243998cd283db07b46cf87bd0f6e203c6b08a81177242c421a86729503367c4078d610f6e1ef4480835f06b60d341068435072619b43088a8107760ef46d781c71a06068c5a14a819b6617742e98da7081646da407c7bd0f6e0d7c1a68069101d07b66cf87bd0f6e0d7c1a681ed1ac2203e1058a8083db367c07c81ed03ce203c07c80af156e00aa407c1e71b3e1ef43dd880f0c0e2ade0d0819083db367c3db87bb0f7a337407c8a070532144c0bb87b919be1eb45dc8ab7101e17ac85881ed03d219bc30886151b66370c3ab875d0e3a44ac1a14ab780d21edc3dd87bd19ba03e450382990a2605dc01d800f015e047c4bc87d904321f043e680a6950307bc5dc4a738f7a1edc2ee90930ce529962b285c293af05dc5fc49638fb2218c3e6480f8bba17641af835b038e0f6c30647c78a86334a3e2c7b70f761ef466e80f9140e0a64289817700761ee466f8dbb023a1ab435787d719722fb43df80db0fc2142453f40f98f8a03e43de87b71202001c01b896313ae29fa07ec7b90f6e1ef466f87bb19ba1ab43578cb901b22fb207cc0e70f7a1edc3dc8cdf0f7633743d680f9019203f407d8b0b14fe331c0ad87010a0a1b7414783091c0e04b487b8c490e3245d4434826f0f8e203a505c1f71bc1203643d880c93af))) (q (ReplayFast.packedGroup 6 0x2efc339806f1b1d20e642587d0906f089c22a80a8902b13ec66648138f761edc37d480f8d3a1bea405c7b90f6e2d1c01b8967162120262a5853f19b11ffe14b8299169200a450647f99c8a36bc2648ccc8fe7048c50647e7a2221f9c07c47eb82961f04061810e8fcf1edc3dc87ff00ba2a0c02a87b90f6e241c00387b90f6e0d842e985cb069a0314061854b02d633640978b108f831ee43db87bb19c217642e5835b069a13dc1408ccd02b61b740778dbe8a1315a428487c10ed91f86273810e812f1ef43dc809702b11f1e01a87b90f6e187401f8a828f870d9c1de837a8f8321d43dfc84b0fcd1d1634e85e88c1b0ef401841d983b229f45308133145907660ec8ad5025e311224bc3770821124e16282bf1c1102863dc87b701410b8e3dc87b70ba6172c2a7854b0c261a9c3a5428f86ce17742e9836106be103c0ac80fd1816030403e8d4d07260fcc1de8e1e81fb1ef43dc81590c8a302c07e421da2361a2a10bc0350f761edc62685ef16490766098812d1609069e16281cc81fb1edc1af83551a9a079407e89270092252207ec041008628ea07cc7bb0f7217742e987ff081a12cc8dd40358f7a1edc2e9836106aa03e401a814914fd0286309874e812f19146058d4c806b1edc3de80a1197200d407380f90f7a1edc2ee85d30b960d841a6816b161604b40978c4919a6153c2a587470e8a025c50380fd21b212946aa8e25081a0fcc0ac40a1806a039c3dc87b70f7a337c17285690f7633743d685d30b960d841a686ad0a1605ac585812f19a6153c2a5872d08d61da443887c1014105760368d8882770d541a682c8803f186400f40a19072124a04bc7b70f7a0d342e5803501ce0d840b58b0b1202176407580e9198e056c23b809709ed026e17285690ed2466438c40978dee17a201ac7bd0f6e1ee466f82e501361efc43685690f5a00d430c876b0e5a0d541a682c9058a312201ac03501361efc41b87b90f6e1ef466f856901f21eec66e85dd0ba6025c208836b06ee32e43569138812f1edc3de87b919be026c3df81590fc215a40ba80f906be0d54284804903ca2dda01ac09b0f7e21b441b87b90f6e1ef466f82e50ad203e448087bb19ba1eb42ee85d318e2143c01a8cb90d5a1db430c837d082205641b68496806b028404d87bf10121f843dc87b70f7a337c172856902ea03e448087bb19ba17741b0835f06aa0d34284813b17da00d44bc80bd01a6001c03c82c702ba2c2a01ac7bd0f6e025c01f803516ed04ee3578293049900d60c180d90069028604d87bf0fc21ee43db87bd19be15a40ba80f90f7633742ee836106be03044bc813b1972069c3578bed0a1200fc5bb81830142036430640a181f21edc3de85dd06be0d8406089790f72337c2b4817501361efc3f085090082056409d8cb90bb202848ae41a78f7a1edc04d87bf027632e443687e10f72337c17285690f5a1da43b686190e5a1edc3de85dd06be0d8407c80c112f21ee466f856902ea174c2e585090082056420884b3094a1534728854119a504ee3db87bd0bba0d7c1b080f9018225e443688370fc21ee466f82e50ad205d43dd8cdd0f5a174c356850b0eda1864284849700820dac2088158821315a404e40a1a3021edc3de85dd06be0d8407c80c112f2174c2e580a106ee05640208d37170a356c2a787c681431edc3de85dd06be0d8407c80c112f2026c3df886d0fc21ee466f82e50ad21eec66e87ad0ba6181c04e803f00822ddc0ac818308222fb430c8c22813b05d40a0409b8f6e1ef40ba87bb19ba1f5c04d8a070a260a6408e409b8f6e1ef404d8bed10be1eec66e87b906b60d3404e80fd01b236ec65c850b01420a3c0ad82810d3a1b32050c35b01fa36ec1a687b70f761ef466e87ad0e321b5c140815b230a32ea04ec0f90f6e1ef42ee836106be02744bc8123018102763db87bb0f7a337409d8cc70a0a210c3f587b919be15a40ba80f90f5a0424195828f02b603fc0918b0b0b1a170c0af80a1013a33ea084c85f0f6e1ef404d8bed0f76337409d8cc70a0a042440987b919be0b940ba87ad06aa0d341a180fd0e321b740ad80ff16160c0c4be41098f7a1edc084413b8f6e1ef404d8bed10261ee466f82e502ea03e43dd8cdd0f5a17741b0835f0202040c585815b051e0c241a18123018225e4084c223043e2d0c0c18b768137204c3f587d70f721edc3de8cdf05ca05d407c87bb19ba1eb42ee836106be1abc1498109140e04ec2d585050a16143c6638cb918e2076408081031616056c184834302be01a405e89790136069a0ecc0f903b236ea04dc7bd0f6e17641ad832d0446026c5a1815f00522c2c0809134834f1edc3de87bb19ba04ec2878c710a0a331c2d587d70212281c14988130fd61ee466f82e502ea03e43d68d330202040c585815b06120d0c0af8223013e2d0c0148cfa82771edc3dd87bd19ba0a4c3dc8cdf0d5e1eb442f871d0fae04245038843034e1ee43db87bd19be1eec66e86af048e03e409d8dbb0daa07663ff84b3238d04ee2f587b70f761ef466e82930f72337c357824705ca15a40ba813b01f21eb42ee85d30b960d841af8123018603044bc804102b2076463884530b86038c12691c7101612943e088710ed214ec54041d98bba17641ee837701c5069e3db87bb0f7a337414987b919be1abc172856922c9042614981750a26) (q (ReplayFast.packedGroup 6 0x2c4403687dd9b26360c3838d968fb31ee43db89070f8e030c00381170bba0d7c1b085b9017e25fc0ae8a0d003a006c63b8b490fb21f741c7885f032e46f23eec0c311fd1f663db87b90bba0d7c1b085b9017e25fc0bc87c701ce1eec6708513053204743ee884b10b2045c00d8b49006a115411387ad0b960d6c1a681c70bd61a243238213087e217a3e3c1170f6e1ee42ee835f06c216e405f897f02f205741c085d90b960d6c1a6812b02de2834588801d003631dc5a484d5071e32b442f806d1ac203a456c8c1889ab1ee43db87bb19c2144c14c87e706b60d3466680eb0b1a36ec08e87d510f620ec26a86d70e0e43846d78c1923020a1208bc5b902ba1ee43db87bb19c20d842ec835b0f8e04ac50685130532045a3e3c7c723021f643efc3bb0d091f663e387d909ce1f643de87bb0c0e068468287df1a4e43840c947df8d4a204a3eccd0b0fce348c3dc87b70bb2174c68984b5091e32f23e3c7e71a461ee43db87bb19c200d41af835b1a2e17bc3838b491a4e071c2788b30822f00d43db87b90bba0d7c1b085b9017e25fc22a822702f21eec670834d022e04844eb87dd109621643ec85eb0bda17bc8ce8c7716921f1c323821119fe1edc3dc88228fb300d43db87b90bba0d7c1b085b9017e25fc22a822702ba1eb468b868b0d0a0eec3fe45b98f721edc3dd8ce1006a003c3ef87f30b72009c0128b49141a17bc40a45b98fbe05741de85b90fe6003c3f387b90f6e1eec67080350f5a0d7c1a6897f02f21fdc2f78b49005206c450687d91bca0a64289812113ae364c3ee87fd109621643ff86868fb31edc3dc87df0f76338401a87f70bde2d240148a0d036225fc0bc815d077a16e43f9800f0f5a0d7c1a687130e2204844eb87dd0fb2212c43188590f9a02ac3fe86870c8e084c411c1f7177d1ff601d87b90f6e17742e9861922fa1044541804119351fde3db87b912fe05e43ef85b90fe6003c3dd8ce1006a1eb43fe86470d12215442d8857103a1f6c3fb829710172d240148a0d0532463214bc29703551ff60ae87df078e0d7c1a687fd036208440cd47fd9cba360c3dc87b706be0d343fe8dd68fbf003c0ae83810fce1ee43db87bb19c200d43d6835f069a31dc22885ed0a1e0ecc4118825109621643428d830fbe25fc017822703621a246eb87ff8c8e1ff60fc88608fbf1a143dc87b718ee241c1b085dd06be02f43f587fd0fbd1fae0ae87b90f6e241c3f583948ffb0df41bd804f00b642a40c547df806a1ee43db87bb19c217b43f385d90ba6387425a87df19791fae0ae8685006a1ee43db87bb19c231dc2f68907018a139c003880b1b5d1f7e01a87b90f6e1eec67085ed120e0db42478c9b1c8a013c89641bb8d4a434a0aec7b70f7217741af8361037602fc4bf85d9069a05741ed918110da082c539415d82ba1edc3dc85dd06be0d840dd80bf12fe1eec670803518ee17b43428d831a2e02646a5415d8f721edc1b085cb069a25e43dc87b702ba2a0c2ee835f06c206ec05f897f0f7a174c2e5843b195a01b4097812d19b2313c2a78d75083a1d1c3368d8e82bb1ee43db890706c2172c1a6816d1622057400380c90fbe28320aec7b70f7217741af8361037602fc4bf80350f7a172c028805308762df43228c9b195a187c0ae47df8f6e1ee42ee835f06c206ec05f897f007600d411384550f763384289829913ae006c5a48117069a172c0b68b110186465406289010fd61c040cb843b10bd06ee3dc87b70f76338401a800f037617b42f78c7716921fcc0148027141a25fc14c851308aa275c3db87b9006a1eec67081bb0bda31dc2f78b49004e25fc01485dd0bb217ac1e987f3001e06c443686470f8f00ec01a84550f721edc3dd8ce1141a144c14c81770f5a04843ee884b10b21a1c8be8a830f8e01045be8c9b03060ddc8be80e483771ee43db87bb19c21f7c3ff87df0ffa1edc3dc886f12fe05e400781bb10961f743dd8ce112ce2d24014918d1419259e0d0918e83771edc3dc886f12fe1f7c3fe85b90fe6003c3dd8ce1006a1eb43fa88590d12191c436818d03762d2414b81a890df1f7c3f9800f0f721edc3dd8ce1004e00945a48a0d102b0a5c0bb851302421f7442587f5035516e600787b90f6e1eec670803506c217741af85b90b661154226897f193602f4013802500b6016401d8b49141a2df4541829705c21f123fec7df0fe600d43dc87b70f5a17742e58d831c5e259c3fe8689088e10ec65647fd801e1ee43db885510ae1ff4506812310dd1ff63ed886519d238bc3dc87b70f7633843d685d90b960a64289871b023e1b5c26780e710291fce01a87b90f6e08941138b49004e25fa3efc7b90f6e1ff43ef87f292cf1ee43db85dd0b96191c2138441195921b62ee85cb06be0d3443647df8d0a1ee43db87bb19c21eb414c8c770a1e003c3fe80e702ee047c01a84510fbe207442683610b960d344b385c312de25e60b68b1092df05546c14967806a1ee43db8c7708a2003c3dd8ce10a1e039c0bb8299023e1f7c40e8827076a045c48383610bba0d7c061802d000e02f402783ef19351ff63de87bb0ffa21ba482c06b04162efa480c7bb0f6e0d6c1a680c5232a09f438087c090df1ee43db85cb069a0d840b78b111b0605346d7486d8882084c42f486184262efa42fc7b90f6e32b401a8bbf0c9a1ee43db8cad0f7a) (ReplayFast.packedGroup 6 0x17b45944af984c2091257ac7810cad2bc63de87bb17522e9c2f68b9095b3327c3258c9c958317b459d4a839baa098c6fa4a81997e1cc46604a7f84c60652536ccdb168217cc6374a658f72056c5f9872f17ed298639a8733012d281e4bc8ca30e6232824e2d16f19a9268e734841d1c6525f689f863e92f31ee43db8c2f186a1cbc619496f8f720564615872f184925665a686491695251e5198041128d21b669b81d71bb90d861af8069069a08442e985cb06aa0b342a7886d06c22e1c61781f712010d862e985cb0a9e0d840348f33084a24045668071171121b62e985cb0a9e0d840348f3311fe07dc212886d02662e92414c1d7039903f62e9835506c2052407e85dd081e1ef43dc85cb069a0b342a7897d12f225bc4d1895914a2309c4148c2a9347150c4ae496f8f7a1ee44b7497992fa17742e9840f0f7207244d18b9f0e6225e24bec5d30b96153c3dc897d12ba150c4b3497d8ba6172c2a785dd081e25f44bc49a3858a25724bfcd5107ee39a24becb570e6a2d824bcc5d30b96153c2ee840f1ab639c485b81d716ae04cc54b496f987e2964621882912b5259e5ac873116e525766ad83f71ce12416327864d006924062a18e7a91ff0b1473d48ef9bc206c468f486f80da01bc554486d8f7a1edc57a8af10c962a9a430cc8d191218745b0485f82b21ef43dc8c790c922d7c30e8c7c90ab2d1c3de87b9174e2bc4653806b12d2013c0268c790c422daa41dc4070c79208e5c88c5d0c96316240ac9a912b9204e0ba82950241202e00e821f007e275a360c6c10bd1202611980bc8fff16643d543d98b3e13ca1ebc3d70bae0f623fec45f0ada1782344c7b50d111fe623380bc8fef086c34347f38d9615d43bc47eb8f720a9c36387268fcf08cc0f247d985ca1daa3e8c5c50b92103a3e7c5170b3a11642f047c78c2219d23e0c36d08960fea222c173088a01c42dcc5c31346057a1bfc63b06fd142e28380eb023905060bc80410ace050226ac17505c200fc0a043a38f621584359876c851f1a841b480c5094e1222095c2990a26170c587811c822f02d40de802e812f025c08b80370f721edc48383610ba6172c1aa834d000e030c06282c702d6313c58884930f821a8c2a5874c812f174c2ee812b081a1ee43db83610ba60d7c1aa8c9b051e07945be809700920524541428f806a1edc3dc8c9b089a0a3c3dd8ce106be0d3430c916d074625fc26a8027038a06c463b820d0bda12445df44d582561ee43db87bb19c200d43de8b490c0e17bc28543a3851e003c08b80690f721edc3dd8ce1006a1eb40bc822701561f443e7884b10ae21643ed91a50bda17bc4058c76851f04ac3dc87b70f76338401a83610bba17641af8355018225fc1478c9b09aa07941d183dd18ee17b4285ce1d07e6352a26ac7b70f72326c5be8043012d0e8e2f587b70f720a3c64d85dd06be0d84060897f02f204ac08b8069006a1eb41a68619234a45b442c9181109608343e88bbf106e0fcc1d1428f8bba332c095c7b70f72174c08b828f06aa0d8401b8149150617741af87bb0f7a04ac26a80c112fe00d40ba80690f5a17ac07e8619234a216442587d1106e00fc5be8041193600043ef85d90a16181c543818301c503f62ee85d306be0d540f2840f01f9142e342812a89ab0f44302428f8f721edc483800702561f7c3dc87b706c2172c1aa834d018603148ca816b16221f0440986a30596124c627412b822e01a43dc87b70f76338401a85dd0bb204ac26a8cbd0a160a3c2f685ef18ee2d241ed80270052003c3f9897f141a05e422a88ef01550a3e147812b0f721edc4838e2f0b72001a26ac12b09aa1f1c14787b90f6e241c00347c79c5e1ee43db85b9818603148ca87f889ab04ac08b80690f721edc3dd8ce1006a17742ec85ed0bde31dc5a483db06ee009c00787f30052326c4bf8a0d089a05760bc815c851f04ac08b80690f721edc3dd8ce1006a0d842ee85d90ba60d5401b8149150605d42dc85ed0bde31dc5a483db004e003c3f9802912fe283422a815d8532144c4e280aa825704ac01a87b90f6e1eec6708c770bda16e2095c1170f721edc3dd8ce1120e00d41b085d306be0d541a683bd0b7217bc5a4812b217e001c0a482c7189e124c05081e5051d028617180a0825700041ad87b90f6e0d842ec85cb06aa0d34061816b02562c44506817309aa05746d144d58f721edc588811707020d6c1a680e909aa30641c78495012916e66fc87b90f6e0d541a6815d858e0afc62741178f721edc3dd8ce1006a0d842ee85d30b960d7c2dc80bf12fe045c0ae8c770d0a17b46c180991a961fac4048e4482bb045c0ae87d907761f1c0058d6e8f8f1f640ae83bb0fce1ee43db89070f8e030c00381170bba0d7c1b085b9017e25fc1a680990fee2d1c4828b108fef002c69f47d98fce1f643dc87b7120e1f1c0618007022e17741af83610b7202fc4bf87bb19c200d42ec835b07ba071c5a48189030e17bc06c8d8306fe026402a8d4a8fcf17741b085b902ba17642e5834d23020f743fb838f02da46043ec87b90f6e241c3e380c3000e045c2ee835f06c216e405f897f0fce1eec67080351622045413d87dd013201ac5df8197169206240c385ef01b2352c02a837e8fef46040ae87d90f8e1edc3dc85dd06be0d842dc80bf12fe1f9c3dd8ce1120e32b41cb810109e2))))) (q (q (q (ReplayFast.packedGroup 6 0x4442890c4132237443c88ac4b7192944366568c94a203149c07050fb84a6062a39ec73d0bd1438e3cb866ca1c307fc86cc1ad0335101620291c4a1a7091c0c250c5895e471285cc399071542de2638c94a16b1b842fb877f0cee187c669866ca163067c0cd825b0dce1dfc33a866f204f116c81350ad88261b9c3bf8674a1571b9412d819d034217ec2fb83990c3e424e6698392a04f08e44ec4c998efe326221ec6e30bee1dfc21e500b84b6067a804c4c720853cce1f384b71a053c5629f8e5fa2020e4a728c2070335206e0e583e30c4e079c40d4e2b88260e4a6e3c1cb0c4e30d60f38c3499730d9454842259972371c1128c949bb70afc6d1452b8c2a0d9c5484225a04a18546ec8ddb096e131c25d84c320160d9c548910f072a409c20983990e0e17ec2fa83e707c61134112852b18d9371e6e38c949bcb123c2384dc7898e32b4677c53f19dd370e34081d30c4d32b625b8cac9b7f048c06f4dbb9092220a6d4c3990725368e12181cd1b3f091c69fc1d10315341637085f50efe19dc3364d038826443a67fc46d07c933ee0eb83f70c5133be1f2847307d20fc424691c51ff1337e38386b50c3617d266ed10f19a7104c1f14cb999723252665c387198f0f8c660c39919770fa41bd4cb9896e131c8048cada21e104c6194ca98d66090a651c77f0dc1328633a8c9f8a52440264ac53f08e931f620f838c98db1a1c635cb1d1089308e1b490c484d305d413449b5844226d2405c4531015026e3d8809a825705dc095450982ea14225f6c2dd22c92d0e3d8919a95670a7455949ad86d226b254ac1752241275654a89d490c705d48984857a1c62fb2409c50d10251fde3da87f6909b2d0c01a437f86ca0dfa285c1770a151f062af87c08fb31ec43ec484b8f66308a40fc7b5103d007e00f8096908f1eec8a44495853a125240ec7bb22c51c763d9871c8e371ecc38d478d8f5e1e323c7c7af0f1d1e263d787888f171ebc3c540a782f2029a38cc7b30e311d9e3d88766815b05e405640a982f202a2341c7b50d051a2e3da868a824305dc090411d82ee047208dc1770235047e0bb811e8ed31ec43b4476d8f621db23b2c7b10ec91dae3d8876a8d0f1ed43434807903a201a412c84b10491fb642587ec9067215c419482b90ae20aa401c857100520f6431883c9043218c41045c3909a170a422c8470b85210e42285c29083210c2e148199082170a1a1c8190685205e40b834298d30d9485f40ab82f202aa0afc17302bd1ffe3db87fe8fe71ee43f94c678f763c52404c18110111fe60c087f887470b7c1d1483782f220da632c7b52349183e1b4860e950f14745434c5d82fa454a62dc17b2299277e22f89de989f241488640c18302030205fc181017d0dee1b2837a817b060405e414982fa05220b7c17b02dd05ae0bd816a8d331ef434c46978f7a1a5a34ac7bd0d29121e1b48486890b0da4242448386d2120a624c7b521550de61b28378872b0d9c1ca439386ce0e4a244c3690911122e1b4848a8efb1ee43be472b8f761caa3d5c7b70f551ca63dd87288e4f1eec39347258f761c92391c7bb0e4530f606390b482db05ec0b647a98f6e1ea23d3c7b70f4d1e963db87a48ef71ee43bd47798f721de23bbc7b90eed1dd63dc877495db0d94576455585ea15521c8c3670ce20e4433b83990be91fc643187f0903719dc2098670898b0d0c2e184c5103530ee2fc8c358cee19c2619c53f07cd2046408834297430d0c40e881a888700dc0578062887b19dc337439786ce10d41cb42158886172421e420f841e0d2410a4add8ba617742058d891ade0fc442f487b95ba2e82400c87b100130c625b84749833031c1404c0f8f761edc01a8cab0bda3172605c7810e7525e64bc8a61140d301601a87bd0f723012503c7b90f6e281a602cc310e62329a5fbce3b1c7e38bc7208bb90f0200d25f6c7bb0f6e17642e5835b069a09f427a870097bf133c1c64aad955a01b44a84bbf829a01da5dcce3b0cf238ca5cfc7070dc92c2e3de8b0b173e17cc2f78c58973f1ef43dd8ca50be2316a58ac7bd0f762c545d485ef174d2cde01a8cab0bde2cda59ccb391ced2c4e3dd8b1296171ef43dd8b0a966739045cf8e8296572cac6f34b19966a374a58bc425083e38ea589cb1716662c642f68b12974b1ef43dc8ba70c3a2eaa505c1ef14152cae6e984c71ba92b063dd8ac116552e8e6e9826b1b512e7e2638e56967338ec2638e4e95831eec59c90fb15812cae59c8c690bde2caa5cacc410bde2c8259fc7bb0f6e00d466b85ef167d2e462e985cb0a9d29965328a610f72056c532873118192df61a6835b04fe0d5473d8de11cee380413182cb058629925bdc7bd0f7200d46688731187d2dde3ab873896bf1ef43db8822969b1ee43db8c6d18ca1cbc6354a818f721edc5408a61187a1cbc61d4b4b8a860f9a540c7b90f6e2a0461c4b178f7a1eec58b4b499bc238041308db6968f32ac5d4864b19492b663de87b715b22e8a5a1c7bd0f76330c36d8c0496731ef459c4b4188262cee0f38672964b2c946cf8c0f04ca371a536c7bd0f761ee45364b39967243ec6334b359b3e13246ea4b338bde17c45ca4b17976a2c5c2f98b92966324143de87b71862192c61a4b2d84b60912594c4b707192c96607826304d6368a588c7b90f6e2eb45d58b0f8e5e0f9a585cb33166a) (ReplayFast.packedGroup 6 0x41e27e3c1230059392e1fa83f107da382c70791c699ff0fc467f83749c9309ac1318fc69947131c1c542b183ce0ac4282910d1c92392c727901703de3e6c651874f23860eec2178433237939268ee861503ce429c72490f32065429e2828e491ff542861e39263022e1a5c726c45b072539261f891bf1036104c0e88671072618040c34df1a2820e42282c1b303350e466ed8fe68563079c88683910562405c0f78f9b0a0a328e83e91bf0826265e005800d1dde43347a24505a21a0e44158901703de428428283e507c6104c2c18e4d214239241c083930a5e0e641de8eef034617ec2fc870d088e471a282c3e919be471425990a6856344341c88e4d214239240f3819b034214141f882b120f914160f3819f04b6066c0d0872d07ca0f8c6e1858308260e4c8878399096e17ec64c86e70e1e075418784ad932e1e3a158ce4f1c9a392472583e907ea0fb466f8445238a0dec85381cd0a3a12b41cc83b7060217842fd85f90afe1c3c386821b098a0ac4829439183ce186436b86150a5613440c681ef0a0a49bc9058f991f3a46fc3838413072219d425b8ca28a0b186493483e906f649ac33884351f32337c7ce44d18a56185430c84d1246a0fc48df84130726443c3388675073212dc33b877f06ea1b8485886230d5a4062268c52b0c2a0e0430c86d724d20fa41fa83ed06f649ac338866f08261dfc3cc83e724e6066c0cf90b1035e096c2c082810dc6039c3d9850509a2444c40c8ddb1be149ce80c8cdf202548d67fd907b246a41fa938c2a3038d49be30a84350726443c33886750a2e1a6c232879707ba08e411d84f700560404049526d896e443a935c69b047208d40c352698c320f8c40d841303a20e4c338818704721a6a933d18d1ff149960e1825184a20622931c1c5078e1822930c399096e0e52596cb2d033d497e1f1861f0ca919461f883810cf247b42fb83990a1e0e4c0d284130f0a194292ec4130c9e443c92dc4b70dcd49663868da90be9495e1cc91eca4ab10741f38529240212dc8eb5253857e3ae2928c2bf2081331e20e8cc6a49b139c8b0839508b24932927c1e7039d49361ca920107864852923c4a10936491a925c6a70912121c26b9214a49310b48f05247a42a178426f9200a48b1a9c243848909ae14a41f283e707e2104c7108e2307260efc90a47ff8ea21d2c18f87fea4870bcc3be524185421c9a91fc42d077e0e4a91ec6a70c1d48ee887839508260e641f1861f0be948e620f8cc6a46f050c06e52358e0e10f60cd819f0342096c21e523384b61b8a143c3bd07290a0e14383470505331e6638388a34b1a9c9008489096e123437291a506e942b68568194a46318540eb83f7103542b60f390aca45f12dc1c5522d84ca433a915c4a3134d48a626f85e0a44f09ac912c1a30325041e083816aa44712349095221818a1284244521f893a1012682c7071a0948761cc9092a43712944d3521988ca14741e95217857e3fc290ac5450a8e1782909c0c5091148461de839308260f8c1f487c2a41b0ef41c984132419483e15f8feca41b0f8c1f484a506f1482e7fd81ef1f05482625191c4a40f0afc7f55205818a122a901c6a70bd14806353848aa3ff185454851fd848e09028fdc4b719b947e620e83e2a3ef116c34b50ab8e0e42aa8f7c1cb039a079c157819f04b61b9c3bf864f0c9647bc1f351f5891a11ca64cc3e503960734314852903ce0abc3aa819f19321d328f9c615197146ae8d5874ca3e3030c63451ef8a521d343aa8624a3db19e42fc41b783fe06dc0cd51eb8e4e181a8f4c53f08e5479e313862303aa1da28f2c6790ca60f940e786230efe14a415787550e99478e14c84c4a3c30edc1c9474f87760e4a3a6c74f0bc61d328e0c1f10396187c8e08654a3bf1b7c32951dd8776476e1c9841319760f8a8ecc1f7039514ce299842107cd069633c83b10f0e074c0ea83f503491e1e0fa87870ca50ec633c81cd03961894313830103d6159416c81a587da1314422870f05b617d42fb81a50761475e20e838ca3ab10741c351d387c6193431351d184d606528e4c7ed068542b6856838c84cf07bc0ca425d84ce097426251c7885620cc42251c387760e528a4d0b9229147061ef8474a37f0fc41f151bd934e0dec28a85730bc146ee3048605055646de28c8726a35714a423a51a9834606428d3c399091a269a8d2c5f3032545268a489a6a33f07bc0e5509fa13e367c847519d8dca1b843d7830b1b761e3a7ecc0af005d3b9e26384cb20f23f641f883e508da0dd41cc83ab1dce06c48cdc123006146661d2838aa31b14fc1f2847322ff0fa424691c4a2fb09646474e738e0e1c343878e73098945ee1f49149238911160e884451b8f06840c3425fa012097c64a4d9f87360e2a222c3e90c3e0dec1cc85f884bf131c25d84cb098632b48bd8d9f22720fd41f88e0f0a7e0f9c81882bf048a04e40e7825f0889367e263861522fa1c1c66f83e507c611b420986b91b3e371a66fc3e9238a0dec246839919bd45f66ed9048a2f7185465c916fa282376c818516d836206128b5c24722cb1c1c35c5163883e0f8a8aecc8f036209540cd819d22a70c6c1b1514da1720dea804d10d1bb6402464a5149891a11c28a1c29d050141d683a914187e244e629f83e4a2631a7c30a87530ea21e643b98362a25709448a1512583a2)) (q (ReplayFast.packedGroup 6 0x115c2078c69087d0e9e7d78c99237e0fc41f285830826370c0058d77016638e40e781cd03ce07541d38e35033606c476843a79a922cb41d380c721be3ee271cc3f107ca14a48df84131aee02cc35382bf24460dd41cc839b0726411a71ac0c5074f14a43538489091a0dd41cc839b074e0ea41c98e350a5e38e4806825d234932666bb8e731b4640e40598c9920330f9429480c50d4e445a804c26b032539ce6bb82bf20720abc7d78d770166186464c83e50a5239cc60c81d1031603148044c199832072a739c3e50a520abc6bb80b30c3239cc0e581d10316061c0d09009018e485c7e5826b031d402635384892402127425184b724861d343bf86e10e0e41a2739c3e307ca160c2948dc3055e35dc05981c90602446431486270eaa156c16c867f0e9a1dfc06286a70912480425184b71ce61b8264ccfaf1aee02cc1f48cdf238a128c8344c1987ca14a415786d703ce07240cd819f0c5232640d78755096e1d34900831f18313ebe6bb8faf039e079c82e90f3048a402c8104faf857e417276fc1d10316091c1f48621238a123435d47718d4e0da4251837d07720edc63392150d9a120c3b892289d7f0afc7f94e4987363a3a6e3c1d11b8d37ce0d8819a87430da47f38f0f1eba00dc0038245018e0e826bbcd470165352613282449a8f0da430a92028a57433486b80b18162071a21ec2631eea392479080c718d1097e0b58094844b0bbc1148362816702cc112843c836f06c40c34117832a098c81940b3a12a185411280b30c321b5c12f852b1a8e06dc0d99181022e14126a3cffb039607440c381c51877002c75e452b84be185411280b31a9206840e58ebf036214ac6bb8df3237e002c7728c3b083e081c6a34df39aee41cc61d9099083e081c7c1452b8a5635dc6f9907f00163bc275fc1d120263fec8df84131d7e401c1cd85fb0e0e444480c4ebf8c2a14ac8879019096e41f26a4c0b319dd350e20f91be89a31d4c3a5856f2485097e11280b304be47740e581cf03a249440c3818b1a8648e40d981c3037e3d841048d4884bf08940598ebf039e134492881d1030e062c15186191fa6185465c8edf21c2097a76fc1d1030e0684809901924e61c1c1f190b5070617ea268c1cf03a2061c0c582a30c323f4c29584d104563b7c12fc25f1a9137ce8558707096e48ea6a4c253057e37d46f983629a8b35246a283629dbf49cc7d74ebf8166072a12fc615040a453a112c0b304be37c4112918d19de06cc0e2900100163afa710c2ef1c424004282819d04523b7a773ce371c7640340d98505030e06240ce822905de3b7e14d9152844b1864112918d221a072c0e890a7201246348868ee7030e062c0d081b104b2427c8478edf0e0e0e942fd509f8736427c8aec7070bf5097e85b825ea2933ae40058fe6a24b1c1c35b50b1a24a072a856c263031d097e12f9095816637c283ec70721693f4e935823906f6118623089d89f5f072c1f181d10826062c1c982a31d830ef40e34df1956e33be89f818684bf185430c86d704be37c48c68cef036e06cc8c08117840a067408b918103662a440018189030e44ac1778a8d06c617542ef817d0302102c0304e1583ae072a677ccef0a560e448df8413221e0e4c25b83c7001637947604df18a0a46346f8481b87ee0fc478d42b187ee0fc478741178312061c14d82ef05020d8c061817f0baa05f42ed84b501bd02ce08b82b10166206c0f38505202e43cc8294ccb846a1a5a40dc1e71996350c0f78e1521e6206c0e290331c97002c765481b8c2a061c0e8881b07e240ca70ac6151a8648c472590ad04d6098c70a4e4b899e4a0a70acf731f8a47c478f44c38342130a6a1c50524ed332e0f3850524e926ce0e28188932f131c8a444c3a3fa062208bd0b7022d0e867f382651f5d045e15880b3231a045c619853f192a0f9425d84c31c95045e0f3850503de33ba059c2b103ce471c1d0899724621854665907d1a8607bc5c2811724fe104c30a86190166002c94390cd250102ce79790d7016602c44ec8670822f46fc1f18bdf21320e2470a8f2f1f063f4c1f480af073200dc046802f00c6045c0b081c11365350e83e8c3b212a350a61dc6192162066c0d081b1187642668df8edb074a0e2284ad07d00d2107c53991bf071238547fd9235074a4384895915d1db541f683d919d237e107c7cc4ccb83ce425479c9073237e104c665819b0ce206840d886771dca0eac2fc4997a13241f48df8413083e265c7cd519da0f63d046bb91bf2137104c8664c3b88260e0c61d4d77a0f6002c7754d479f06002c7514d439ff63c447b091bf0826002c9054ccba00e07bc7c890cd00163b921d0c2b1238e0e8421ecddb20a50e861b282b1238e079c3969231213648e421e92851996104c20d841524d20e2c1cc837b07d235dc93c83a507424a241f28d431a8e4672944d0cd250f43cc7654d7b829603da6bbc3e51f3235ec6bb83a1233b14bc8ce88490e0e17b443a91e6a4d349a41c55285a472133c93b9283a4fe4a0c8798fc4a50747c4940d0f31e3d49fe8798f72a4fb1d8c2ad84c4a4f707440e6443d8c2a2a4493c843d0e0e376c82a52799bb6413a93bcddb1fd5426e1b281e7212a426c93ad00721e64102937d0cd1dc9426e30a843d15221c1c84d5269a0263c447b083a52417433475e51c784be463485b90a7a282) (q (ReplayFast.packedGroup 6 0x1ee4309897c96a324143de87bb0f6e2ed43248bbc8a6b2d442ec85dd07a63afc2e5843916be0ebc3de87b918420fa432281d11e5e107429a8e1d07e62db48668ff9039514d62ec85dd07a63afc2e5843916a22d7c1d78b130a6a2bc2797c5d90bba0f4c75f85cb08722d445af83af1c5e38447978af107e610945b690cd1ae930862ec85dd07a63afc2e5843916a22d7c1d787bd0f72308478986131ed243344be8ff98bb217741e98ebf0b9610e45a88b5f0ba607dc79781a50736360a7b4c5dd0f7a1ee42e9840d0c793c4e7208e2907363992610c5d90bba0f4c75f85cb08722d445af83af0f7a174c6108f131e5e2c442128d75219a10340ac8b9d8c922e72797c5d90bba0f4c75f85cb08722d447178b1316be0ebc29ac1b10a693c4e2ec85dd07a63afc2e5843916a22d7c1d7841d07362c4424881b11e2530868fc8e1096a317642ee83d31d7e1ef43dd87b906aa0d347118e3b1cba0e6c5a88375001a35440f191110c7e39d43098e7b1c020b241608c210d5a307a5a8c7bd0f720fa41f9864503c635424accb6b12b22d425b6c35f06b60d541a68d4b1a820e6c5424b6b920a1ef43db8b6b0c962db2789c19b0a692c4e589890516152d7e3de87b716be24145c98649172d3b7e082816a9db7347c72e81a31bc13afe3de87b72399383e06480069c1719ac3d54de385421ca26b7c179108a210c8e78bf901560ce40904cdf82920bc40704cad8aee0bac0a44c998ad6153a535c2f503c914ae575812d14d510f6190816c882f0ee44d343a18cf2189a0d2cd6d1ade17820c7c18f022e02cc0d281cf1be2452a0d2c4bf03e206948e981d703920e820d2c3f722960e820c7c0b3082e07a420e818f1be21dc20c7c0b3022e191c30c8c990166105c0f48425022e072c0e881d7030e06840d2818f087a11148f241a5882e02cc0e78117034a47949074417882e02cc0f8852b083a1dc66ed8fe88a57045c1f183e921a9105e30c81170166191c64c81f703e2079c39686d7034a0f8c8e983e50826108420b864d0c9e24140e881d70a52188c0c3818b0ab606841518cad0ee2337c677852b1e2533be38385f699bf188c3d8902323ce378c8f685f710ea143c42447718ee209541a5817d02f6173416387ab03b132b636b8d651ec61dc42fb87071ed106961f49209034a073476f8445204506961f49209241e337c75f4117834a1c3408b4c3b87321822386c1b30a0a079c67743b1812a023c09ac22d0181045e0d280b30c8e12fc1d88117237e107409a853383e237c209ac6191ec2401c8508c3a822f0ec405981351ff607c408b43b1a28202cc09a83b10396497c20e85331be23fe2299c0b30762427c0e543b1816604d40f88c330826107488d8ff8834b02cc1d8870d034a0fc465691bf083a104c1f884bf03ce474c0eb800b0a663e449378f38834b1c340598135076241ec70b8e130cf2382c32a91e50826107421081a524b241ca705ce131c2e079c3289073083a37cc84c465183ce067c0cd825b0342497432883e28e1b02cc09a83b1097e1c341f891bf0826382c656d1e5039e0afc827470d897e41ec70b8e131ff63e0c33c81f10ca619548f281cb0f0a10741f483f7034a0744797870d006e32b2705c3f103ce07c48e98f6103ae002c9058f10995b018c2fb80af03463b6a299d25d0977079c80543b1826a12ec05983b1227230cc1f88533083a0f7c83a8e0b1c1e423a1d8c3b1016632b484fd12124bd32b60f3819f04b6497461943b1816614cc0e5911923a60fc46568c33083a0f7c83a8e0b076211d2656c0b3195a47ba596d095165a0afc0e75095857e07326e5c3dd0b9213da596c1e703922cb225dc0b3026a12ec0f881cb03a2061c0d0818f227207c40e5861f23be470225dcc33083a14cc29f8c9507ca12ec1f88dc91b9606947fe4a7f83e229fa847c4750976069283ec19d03120a6c6d6c31b05011e1e93d81868e2f168c21c41d59b5e36b41b14135816604d40ea81d1030e06840d9918d1bb638e47f5470f83e242b20eac1cd0396079c0f88505231a481a09ac0b31bb61c5c0e881d303aa061c0d0918d209e19e422285f723ca1e1c31183e307ca1ecc387870d0392156c2108417098a05cc0ba81349c7307c40c847179c7200046ed80b306ca072c8e983e9238a0dec1cc918d209e47b40d087169c73376c05984bf06ca001c71c81d720fa37f271cc365000e376c05981cb23a60fdc71c907d806e40668c68f1e9c7312fc6fed18d1ee5370e3b48d77a2e627321d8c4bb076112fe21283a783ee07a692f81ca816707a46ed83a71aee370c0e681d103ae061c0d081c5203239cc6bb80b31ef23c946348193018e09ac7e5425d836606720f4c2af1bb60e9c2f58d771c720ad46e18e73211e0f8c1f285290b0614bc80c81c5030e07440e591190c52189c0f487550cee111c344874d0c0e213c3bf8705105e1b8c370842b1bfa12fc12e5019a0723b9e0058ed09b8741f46ed8e39074e35dc0598ee71b8646fc20f800d1ef2031480c507d9bb638e41d38d77016641f4847c3f1207141f61f1841307260efc06292451bfe3804923501986d2001c01b8f249f5f07141e39263030e0e4c11a91f69ce707bc6f84e39816638d686a83e92031388630186d09b87388c80081b3030e38840c44c9986d21d3c8e183bb0b3a0df41bd847b093a) (ReplayFast.packedGroup 6 0xf4423a8ccf0b161154595912288470c3c36b87bd0f72303466886f708aa32fc3fb858b109e26bc89142878f761edc04b8cd70d5e090202dcebf003e02640dd8e4f0d4639ec29e85d30b9615243de87b90bc618fc31e87b70bba0a1c4b9805b02b50a1e00f87b90f7a178c31e863f01323afc0dd8e4f0d4639ec29e82871c021cc412242878ba606ec2e586a30a921ee42ee8971181a016e8cb805b0dee0a1c20644198f761ee43db8bb3175e2ec41e8c73121ed026675f8ced0f7a1ee42f1863f0c7a007c30c87bb0f5a17742e58e7708fe10fc6c7910b07a2067c0cd8393221e12dc47780e722c2040c0858e4f01321d7c4a6895312a2243c4a784190846144c48a86830e0e215c73a89df2315245642c88490ab611d23afc6191d7e1ee43de85e30c7a18fc2ee85cb08fe10fc6c7910b07a2007c0cf910f11de039c081810b013233b43dd87b70f5a245420c842300e2242c49d8941127a24fc18782990a261d7a48ac6191d7e1ee43de85e30c7a18fc2ee85cb08fe10fc6c7910b07a2007c0cf910f11de039c081810b0132458472784b70f761edc49a896b122a25b414c851312861f5408f800910ae35424a1c3110b2626bc8d9878e8ebf086c3fb884f10b2216c4d7875e81330fa44ea809900de0f8a04ccced0f7a1eec3dc87ad128610642118aad00da0a642898aab155e089c343885911d6212408f85690132284c02e8d5092871ef43dd87b90f6e1eb45d68ba717562ea422a82270d0e213c42c885b135e2a9c14c85130b260c443afcba110921d7c3c748ef86b60d3414043d188fe3afc6c787b90f7a178c31e863f221617742e5843f003e174c1af835b07260f4442b8d51081a0ef468f81c71db6282c04c894290af1ef43dc85e303c618fa23fc7b90f7a178c31e83e919a6007c3de87b90bc618fc31e8393221e11fc0cf819b0a6a009c8cb45358b960d34049810b02d511fe00f910f07261ee43de85e30c7a3afc2ee85cb06be0d346f083d108fe101c1de80c1012645d45c2816b05c639ec0858a6488ff17742ec85d307ba433420643d18f7a1ee42f1863f0c7a17742e987df08fd007e3dd87bd003e181442b88ef07a214d475f8d510012347a42bc5351d7e007c71d8b111b1e1eec3de86050bba172c21c90cd10ad2c4658b910692b30fa41f14535803e46044ac801f0f7a1eec302853511de0f44588910692b33afc00f87bd0f76181429a88ef07a22c442ee85cb087209245da89589623107468780091a81281e0fb81f11acd25661248b111c8123be3dd87bd0c0e18142ee85d910f707141ea45358f761ef400f8607034238e400f87bd0f76181429a88570bba3afc2e58439219a374c20e8d6703ee2c445da8de890af1ef43dc85dd0bb20f542038b548a6b1ef400f85dd1d7e172c21c87b910f6101c31e91c50c2614d442b8d751c8210940fb8b1090af17742e58439083a172c1aa834d19320b344bc883b86c2366a29ac5cb069a00dc634819f1dbe0252050c7bd0f6e256200fcebf003e14d42ee85cb0872215c0508d8f0f7a1ee41b080390c2620ea050c85700023afc00f8e5d1c7614d42ee85cb08721eec3dc87ad0ba60d540348c69029202840078b37172a009c01488ef170a45d473d890111fe153c5038a591882310c4ed895b083610542b485131add2e563de87bb0ba6172c0cd8de1170a45d448088ff0a9e2e5461f4c2187d2191259bcebf166e37cc6f04b378f7a1eec2e985cb170a45d448088ff0a9e30fc62085ed1839028675f801f0a6a17742ec8355069a0f6c1bd83e9058e028448083e496571fdc4f7cb1d1101215e75f801f0a6a215c6c785dd0b9610e44f7836090af3afc00f85350bba172c21c85d910ae43342038ad987b60dea42bc5dd1d7e172c21c809106ca001c70089ef1cf60b04700835f0bba030400782450f0e23bc0d890c90186215a4f7c3650f7a1ee43db86130c7e17a40e886a70d46393c59c8475039a207e29482af0e99007e00f89051d7e174c2e58355069a2ed48b8854f059a150c1628b88803f17742ec8ebf0b9610e400f8b5f07b614d41b2881f13de184c2f486a70d4613cc56c81f11be62caa4f7c81f03e2177475f85cb0872313c2ec801f16be0f6c3dd87b713de066c2488de9161e2cda4f7c1f703d6177475f85cb0872313c00780270052329458787bb0f6e00d4655896d13de11540ae4b158f9a2c4e5fc8120903f17742ec8ebf0b9610e400f8b5f07b6003c3de87bb0f721edc3d68bad174e2eac5d4881f162a19f40138029129a270c0bc82990a262ed409d8b8705b20c14578d1cb0685207e2ee8ebf0b9610e440f401f8bba3afc2e584390732308420e801f15e2207e5888bb51cc9007e610841d0a6a0dac2ee8ebf0b9610e46278b130922066c00f8035193a32e200fc6190f761edc228864b103e32ac42c850f104a0ed4007801e997339941aa834d1e5d2c4e2ee8ebf0b9610e46278c21083a0e6429a8b13074a303c3258c9d161e34ac652c1f1036237a264ec7bb0f7a32941b287b90bb2172c309863f197217a435386a3030613cc5ee8c9d0d5e1b6473e4c21873214d41b285dd1d7e172c21c87bd0f7638bc6108af1181e192c6528f690c2632e42f48e3d0d463fe63838e3e9ed30d541a68e411e5f0b246024c218f7a1ee44828b510bda00d45db8bb51c821cc40e74bb58f7a)))) (q (q (ReplayFast.packedGroup 6 0x3f62171c7b90f6e1d2c143c2af039d041e1cc87bb0f7229b42f885ed1689007e00f896d1b52041a00fc01f03ce0a1c1b08bb51c810a1e33e868512d60b8c0838399050e1c541c1841d07360e947118d1f06ca0dec3af8633036d1d7e00f868512d6041c1cc85d90b9617a40d8875f00622b0437b810309f51a162ee85cb087210ec30888508cfb007c1af834d12e20832171c10707321a12083c01f03ce1ef43dc897d06c219f408387df0c22184c8b88286820f0b8c4b88106842f104c4ac4107842e041c33e801f06be0d3410880370112352c1c983bd0012345a171c21710f5041e10b887b12da007c33e835f069a25ac887839304220ef433e83650bba172c1af834d000e0b8c20380c1020d19f600f85dd0bb20d7c1a6867d12a20a1c209896b072608441ee89d5006e25ca4eac01f03ce1ef43dc85dd0ba6103489f864492e70d9c003910f0b960d340578107820e023a4a8c2170cfa21ee143841312d61c5233ec7bd0f7617742ec86070c0a21ec8c0895085c71ef43dc82e30c89085e10b87bd0f7218fc171c1d11382007a10bc67d003e1eec3db835f06aa0d342f186110c261bf4106825b032e0b244b982e3042d25ce00f81e71c12072c12081d121a5254e6168e568cfb254c33e897192d625b62098287803e079c3de87b9050e0f8a33ec36112da39ec29f867c92db0d844a98e5712da461473f496d86c2254c741801f03ce1ef43dc8707039617ec2fa81d1034219141f483e3082625ac73d875f0c9248ca4b5c7bd0f6e16224a9c01f03ce2ed24a7c6110bd1085e4a7821692a3007c3de87b706be0d34106820b0c2210d43364217842e298459f494f8f7a1eec3dc894f14c21cbc6238c4b0bde2c8a4a7c7b916f624f42f78b3d0e622c8249ec7bb0f7233543988c408fef1eec3db8cd714c231323afc35f069a06741064361803e079c3de87b90396073c0e88a6106c11d664f786868e2739741cd8e3a8e1f0e6c1c444218336379a07cc1f9032102662128d8280b70d9c2f4401f81f2026402d801f06ce17a43098e290842066c0d88683801634aa210c01f01f210841b3805b0bd2184c04c86830f7a1ee42ee85d306be0d6c6f481f10396074432283e9081a061c73983e3038e426c6cd4683a31e46040d08e391bd119f63de87b907ce0f9448282868a6b073c48283e6884303e402d8ebf0f721edc73d86130e961d24157852924f61ef43dc8361a1a2191207ccebf01f20d84209872d0f721edc1aa834d11fe240416682e3188a2c3c62143619d7e1cb407c842106c2363a210c01f0842443c1c9819b033e0d6c1a68535182e00dc04a810b0e260a02210c0f91d7e1cb45c8871316f90a1e14381ca82b71ee45bd864b02b62e22143c1d1184107d68b9884082b7192c3af40f98e5a0d541a682c901f21c4c14340f980b6007c75f86d70f0207d40cf815b164a308c07c41f58e5a174c2e5835b069a0a0407c80c709ce153c24540f98e5a0d541a682c90f6e174c2e585490926150c622409986b60d343ac86d70d06026412d827f033610843c081f501f22fc470140f980b61ef43dd87b90d9e03e40c184070c8910861a6835b0eb21b5c04c82810d0619f400f836700b617a4309835505923afc3dd87b90f6e174c2e58e01058210846268c4b0e5e31042a49161082624f2210c2c10f6e174c2e587071cea25542a48e4f0a7a11d436c8c4481331a0c3ac867d003e0d9c02d85e90c260d541a682c91d7e1eec2e985cb033e108404c8e0114ca0b042a48bf512aa1c1c73a44218eb21a0c33e801f06ce016c2f4878108421fda341c7590dae19f400f836700b617a43098ebf0f7a1eec73d8e09129e067c3418de903e22e0c5c085ef0e1d253e00f836700b617a430989439c12096c4a0c493048907d63ac86d703e91d6600f836700b617a430987bb0f6e1d6474181bb0df6445472b4935a2f60f8a3acc01f06ce016c2f4861306aa0d341648ebf0e2639dc143ce0705821d6412d819f1bce07c4143893c8eb31c4c5f88e068e27016c00f91b90f6e1eec37d84b704b606ec8d98bf11be919f600f836700b617a43098355069a0b243ef87bb0f6e399433e8e6103761bec72284b7236519f600f87df1bf239941608ebf1cba1edc3c08b8f120a24f2210c613120a07c4210467ba4c217ea210c93d1bd10aee5a887bd0f761edc5a3419583e206520fac01f06ce016c2f486130fbe07d400f836700b617a430987bd0f720aec741870716a20f8c37183e90c8a07440e5864b0bea0e641bd42bb8f7a1ee449a8cf3127a24145a88421039e1c4c38882bb0cf61cc43248bb68cf71eb401a80970cfa19ec3ac875b098924f63de87b907c60f9c1f48a6124f6191249ac7070f021b8a0fac7ad19d239847328781006a025c3ac875b0dc61b9c3858709096e340c1f183e715ea113429b81f503d6131242bca610399016e3dc87bd0bc618f402d8857120a256248ad13501c1215e3dc87bd0bc625f23fbc7df0f761edc5de803506be0d6c2f785ed16363b045cb475f8e622ec2341cde91d06098c704447f858e1d32211c287170d106615f8e02850f1ef43db8b8f0c922e2a02dcebf003e016c12d819f0133378412d87bb0f6e43245a484f10e01016e00f8ebf0c321ef43dd85d30b96026436b81bb0d461a747278e7b0a92380473a853d0832016c143830f0846) (q (ReplayFast.packedGroup 6 0x185c71183f106e9185e3dd87b9230517de2f585dd0bb2072c0f3838507b62d7a1c2c01f06be0d540f38b6b03ca37cc8668a068443060c59341d38db20e12083c7bd0f6e08840e9818f020e17742e584390bee088415d81e7003e1ef43dd87b90c2e268c33c8cdb23ca18840e54617875a0aea2fbc5dd031e172c21c8221073217ac00f85d31c761c4c7348e23074a347c1bd83e9081e17dc0598e768bef1eec3db835f069a1a8c37e91631b1e4334057820d032e00ba110c18f04420e642fb87bd0f6e0f8c20991710ce6079c24981ce831f0e64110818f212617de00f8e7107d20dec228418f831e10863de87b703a7185433790e708260eb20c7c18f0842393c0e983990726104c1ca84b7237e24d4711442183a6063c0838399072a12dc33c8e2b137a17dc0f381a1033607c464a8dd4831f074c0838399084202cc33c8e2b137a17dc0f381a1033646fc0c744218d4e16d40dd81d3084219e473b45b586ce44a2210c1d306ce1a9c0dd8107073217dc2f481a10c2a39dc71589bd03ce07c421041d387320e4c20981d3075b079c1cfc7b90f6e073c40f83e6850f099437241d3803e074c1cc8395096e1ee43db819f04b637ec1438e47048a0abc8d5428786b60d340dd84e70501074e00f81a4820f088400f8287020e39c40d2cb851bb9041e14381a50bda00d40e9858504420e642f587ad06be0d6c2da8cf51bd20eb40e38d2b020e156c1cf43ad875a424a2dac5290a1f1ee43db90bd0e990eb61f487c308a10e7e28785f3075a21240c8819311060c3c4a94287873e06941cc83930826074c29482210b6a079c3dc87b70c2e0a1c3a646178732185a2dac1a507320e4c2ee85cb0ca216d421f4651834a0e7c1cc8393082608843de87b70cde185430bcd2b07560f8c65d8e288b6b06940cf83990726104c1ca8221086a185c32888ef037616d2328c4e70b69185e1b3801f0f5a39c467a86171cf617a40f486f70ca23a0a4abc6d70f19254e36d878c92a31a8c27b439f873206941b3839e927b174c1aa80370291240e2ee85cb0cd2022421f439f803e215c0d881870312032c4ab41a58f761edc0d2839f0d461bf43dc81d30a521d341aa8b1e90f707dc5d3447b98d2363a1cfc1a50bd608841cc801f0f761edc2ee85d31e2639041b289a7091a0dec1f4840f073e1a942f486fb08f6458c8608d9a873f390472b83e3070611c211fc95512a506962f6803504420e642f581a51e263a0c4d387070db2123473f895508e2395a0d2c1d30a5217b401a87bd0f721edc3a682af034a178c2f3869f047e21ec1cf9103042e19b243dc7070db60914701423f9ff238f20d2c7b903a614a43db874d055e17b401a87bb0e9218541cf87070db6069471e86cf048e08fc6f741a58c2a0e7c1d2839b0bda00d436c85dd0b9610e43dc81d30a521edc3a682af073217ac2ec85d310f6240c63e81cd039e0dec0eb81e7075e06948668b6c90f7007c2ee85d307d2103c63e83e3039e10740f38d8f219a347a1cfc5dd0b9610e42f6803503a6161428782210f7a1ee43d68cf31c7e39dc872839f194e156c32a8849061e220c3c64857836200c22dac7b90f6e174c2e583550a962c7c3a641d383a60e6472f801f1c66434448141d38bda00d428783990bd61ef43dc87ad0bba17642e985cb06be0d6c1aa834d10ae188c31283e908960dec2da81d303ae0fc41fa8a8507ce104c2c785c30fa60e4c1d78e11001e43b405681a5015e25da42bc39907ca0fa4310837b0fef0fc40e583e70cfa2414711445187e238a2110c451044200d4397872d0ba6172c1aa834d0a9e0b345bd45b587e2339a29bc72d0f7a1ee41aa834d17220b2c6688a61188d11463dc87bd04421cb41aa834d08a20b3462344518f721ef4110872d14c22e4466843d18e62007c3dd87b907a2090c73582470d3a1b3a1d4c72f0e62007c3de87b7161e104c29a81cf167639a2110c3990bda16d400f885719d611443d6887b07d215943fb8e690d0a08843438859120638cc1bd8e1f0752212429b8e5e92070e6400f839b12a11fde00f85dd0b96191c3fb89a308722c3c60747f78e5a0d541a68e2b161e0f9c29482c90fed21ee00f83e30f06104c1c989a290af17b433c861d0eae186c42b87310e5e1f043968355069a0b24396801f0f7617742e985cb185224f420589550a91215e396801f0bba174c2e58355069a056420587c112aa0b242a487f68f831a1473a45b58bda1cb41cc801f0f761ee42ee85d30b96215c2da86790c3e325c20589a70f82152466a853d0f06393a3e0c48d0bba174c00f87b90f76325c20589550d6a39d43c1c7bd0f6e0f8c1f2841314c2493c33945b58f761ee42f689030732007c3db887b12d616d473681bb0d4a38cc2f486fb0736387c4d3847b06f643041f491631b1116d61cc85ed12d600ec43d885704421eec3dc87b719c2114400f85dd0ba61e0c3c0868710b216d464b840b134e255424686b51cd516d62da801f19d61eb43e086b51cd6255470f83a907de21224b5c01f0f761ee42ee85d3081e353464b83f312a30dec70f48578f761ee448187b719c2007c42b887b12a239b43c086851cd12546396801f0d4a17a4342861690f71cb400f87bb0f72174c2e58e470a9214f466a48578cf218a41f483f106f61d7e711868590ae19f63de87b703962d041f343618342) (ReplayFast.packedGroup 6 0x1ef43dd86050bb2181c0e283d518d21edc0f386730186092243dd1811ba61ef43db81cb03ce19cc8fc8de0849324d4083887b0f7a1eec2ee85cb087221842489105049121863de87b910c22eaa49ac1070f7a1eec3db84130ce61c5430381a1126a09240e54935883a37845a4819290f7007c3de87b71cb238cc88384130ce6268a430c3e30c362e9a426c1071c5e360c20f85dd0bb20f6c2e5843b14e639745af895906f60eba40fc81f10c20e2c1ad834d103e0a14426801f0f7238cc5d1861d181121866f38b250325217e35185b4903f1eec3db835b069a09f4380480f8bba17640138c1718d20f523fbcc43025a29ea3e0c4e70915114600f84511ce11e0e3dc8159191a1cc44b747138a860f92388c7bd0f722182342c35f06b60d541a6868507ee2a141f88685803e387c1f98d4c8cfb19241f146518f761ee464b861d16c9185e1f983e28bef05ac047447b8512210a211c61b07c5106601a861b012d105600f87bb0f6e096c1329166875b172c1a6816a870f2b2c55c80ed13310e163978ad485932cc4211423f8c3e187461541eb803e1ef43dc85dd0b960d7c1a6843f0422362415d8679006a329c5d38b0f03d6281c4ac8c7907da0fd41fb862101420e1405f896901521f2c0cd917303062f7435782df0ed1088673b81bb1c9d07ce3b184c4820f041c2f587bd0f6e17742ec8221047e106416483ad0cda185420a83e906f607cc1ed83870836366a1c3c7bd0f6e19cc1af834d070e082a20dc41f07110e1e1c38684882b1edc3de866d0c2a19cc0f3841b22c610546cd441b8f6e1ef433686150ce6079c10384151be237a21d6c2c9020e104c1c441f3806e0d942ee85d9238a0dec1ed80af03e60182164c221083208fc16485eb0bba17642e5847b07d20dec1ed841b082610ec01b83ad015e390403181d10d09106e3de87b70cda185420d8e4088f708fc3de87b719a619b430a87831c810eb63de87b70759106611f82210592106420983e30f7a1edc1fb841b1ab60eb630a83ad0cdd106600f87bd0f6e19cc33681e70c2a10644ae841b888a1a1220cce151ab610561f28a61039d08fe11f82c9020e007c2ee85d30b9610e420c840f082a185c1fb8d40882b0d7c1aa801f03ca17ac3de85dd0bb2105420e885f07a219441ed441586be0d5400f81e50f761ee43d68d5112fe33b41f181d702b2105420d8b670bee2d9220cc5dd0b9610e411f82210592041c2f587bd0bb210641ed837b07d211ec1e88ddb1c0117de3ab87610e0e1c446dd878888f7007c3de87b9177238ec63785f718b1106600f87bd06be0d3420c83e908f62ee471d867d1aea0844212887a8cfb0d7c1a68037015e4334030820d036219f4634447b87d20d7c1a686510712107c6c78037015e4334030820d036211ec33ec0cf031119463de87b90ca1185e00f87bd0f722ee471d8c9318f217de3ab890523ca45c220cc35f069a106471d83e3084a35d4866820d070e17da20cc35f069a47e41f1841f1b1e43340f3820d03960e1e0e881b6847f08fc1c385eb0bba176420c83db047e38f411082c90f7a1ee42e583e907ee355430b84391cea194633c841d194e18841c289bc8c2f38f43dc87b70c8e48e46c98037015e018c0e887c1039a19f440f8e7e883308fc1108cbb070f0e1c71e43d18cf2107462c43878f7a1edc1f18413083a39d43c1866d0c2a39fa110c2c9047e041c2f5801f0f7a1eec2ee85d90ba6102c1e98387096e088471283f118a2056462986790db239d473e8cd3136d08862ee85d3003e102c2ec85eb07a6088420c87b90f6e1fdc29481cd055e29843a68450870f041c16485dd0ba6007c20585d90bd60f4c11f83d104420fc4708838708331ef43dc8650870f1fdc1ef838684431ef43dd87b918a2315462986170d5e17bc5ad822117910f462ec85dd0bd60f4c1aa834d1c4a0fc420c82c718350b2608387130bb217742f5880f07a6007c11f8e6b020e1eec3dc87b70b9612dc1e8836905921bec736870718ea31cc2f483a91ce217ec30a89a3034210e458542c9803e1eec1aa834d0d4a1a9c7368e71059237ec38382c1183d0f4625b801f1c3e39ac3dd87b90f6e17642e98e471a3612d424786fb0d4637ec62f8c6318c20f44738480f803e041c3dd87b71bf61c4c25b880f1a361bec35187011ce2096c5f8480f8ba6172c25280c513591c4e00f838b1c6508fe00f823f1c661c4c4aa893512a6007c3dd87b7096e203c68d4953803e255472387bb0f7245341bb84750d9a14f434f8e70926b08fc3898955134e123400f8e47185a346c2384713847e041c2f585dd0bb20f4c8c29189003e17642e985cb0d3a1a7c2798d1b1ce215245a646f787e2185a328c61f0c4231ba30bc7bd0f72314430e8c54847f041c11f91890f7a1ee43db85d90b960d541a685e30d3a1a7c35084f30592185c336866f0826079c1f183e7039e187c3108a611666331230bc5d30b9615242f5801f0bba10e45fb86170cf210748ea8c051665185e2e585d909e6185a11fc1070f7a1edc2ee85d90ba6172c1aa834d047e178c34e869f0d4213cc2a482c90396079c33784390bee185e59c8a811cf508fe8c287bb0f721b3424681070f7a1edc30b86850396073433e81e7055e14a4339874d082639041f1838708a208fc59946178f761ee4366848d020e17742e584390bee))) (q (ReplayFast.packedGroup 6 0x17742e9840f18d2102a0d2c0e70759026e3fd80d2806b039c2e5834d006a05ac04d40358bba174c00f815b02b2102c207803b006a025c30e80fd01a60d9c3db835f06b60d541a69169077a269c06680d701b206941728569013a1efc43a87690d5e468c5a941a5a34628ea04dc5dd0ba6007c0ad8159081e00ec01a80970c3a034c1b387b70f5a026c029855500b22a7c4dc8949000e05cc0a6814f0532089c41b80cf10722d4c16f8342813717742e9801f02b60564205803501fa034c04d8955034a0b8c38386791cfe39d435385b485c7069406985dd0ba6007c0ad815908161f7c01a80970c3a106407e8e65170a375c60c81cc834b034c0dd846b0bba174c00f815b02b2102c3ef803501fa3a0c73086a70cf216d4110409b812e03f42e985cb0a960b8c04d86ad034a17742e9801f02b6056420580d30f6e3c5429f8377196d0b8e0ad841901ce034c2ec85cb0dae13dc66e409b8ba6172c2a5809701fa1edc04d853f034b394c0d286a31cad026e53e8a030532144c04d41a581a617742e9801f02b6056420587df006a03f472b8e450b6a19e4727415b803e37ec06980fd1ce2056c72386a70b6a39a40d28529057e14d20d2c01f1bf603f4738815b1c8e1a9c06983670bd21ee43db874d187a0abc6d984150489056e64a801f01fa39c40d280fd003e39c406984b7221e104c3dc87b7073e0f9c0f38529033e1d3412d82af048a37ea07ec01f01a603f43ef83af0752191c2ee85d3003e034c07e87df08160d7c39685cb069a05643c0846f092246b40dd854905c614f4106813b02b5124623783a90bba174c00f80d301fa1f7c205872d0b96150c2a781590c8e1ef41af834d1912192c1068b9a88df460407e4159883205621f0c7bd0f720f845b08b730c362dc21f0c1d10f7a1ee4859871087530f8406980fd0fbe1ef43dd8605078e460423784910a6e0ea435887570016348a358c5dd0ba6007c06980fd0fbe102c1f881590dae1ef43dd860507320f1c3dc835b069a325c36d86d917fa321c142800b06ea139c691848f1a250ea63dd87bd01fa181c0d0860501a61f7c3dc87b71c4a37343ab80970322079c0c986730dbe1b6c1d4453788de03f41f085dd0ba6007c06987df08161ef43dd86070e5a1ee42ec85cb0a6e389c71281bb0eae152425a8e190a7a32346688cd5196a187c3588b7303062fa229bc3e108de0fc400585dd0ba6007c06980fd0fbe102c3de87bb0c0a0f1c39687b90b96349c69181bb0eae1524689853d19191246711800b1a3d11be1f0918501a603f48c09187131e17742e9801f0fbe102c39687b90b961524237853d05c6394c0ac8a830e5e2ff2237c0d301fa46048c3898f0bba174c00f87df081611bc3c18a6507e246b46e682631bd911be396813a87c303f406987df003e0ebe3de87bb0c0a0f1c8d743a9871e3322124c24907c103f62a180fc85c7007c72383f11c3103f639685d30b96153c07e83e48493104c618910e81fb03f4396824902762dec17183a90cf20fc430f875e85c71edc1628c4484930f941f490d501a6007c1f482e30832391c8e2848d04910b8e17183a9858a0ea439c42e3858a041a124cf3308dd041e0e686210e7103f60698b4b0826443c25b854301fa1c4c1f491c5091a12942378e4481fb150c00f8e590e5a17742e985cb06aa0d342058e1d07e20b342a782c51849034e3de82e303ce1edc069818d020e09242488673082603f45a58e6485c7041c12480fd05923992124c0d30f7a1eec30381a10492079c0c842c9858a073a124c0fd0b96034c8ba85dd0492191c21c8493059109262e980fd0b96153c06991750f7a007c3dc87b70492104c33989011cd239ec47f8b7b1886186c1f242498f7a1eec3028399003e0b8c12483891c650b8e07e87bd0f7618141cc83891c81092606991750f720f8c1f383e90832298439781cd047e14da07ecb8501a71ef43db85dd0b96034c21c843b01fa1854428866f03ce0b8c2f386f681fb0ebc3de87bb0492181430385dd0b96034c21d801f0bb20d7c1aa81c5101e0f541b28c69000e0794043808901f90ebe2ee85cb01a610e400283af0dee37a45c8813b232a030c0628b1915011bde00f8ddd0c8e18542f486a30166379a1d7d1810493034c0838dd7020e17742e584390876214430a8e65040e067c12d8bf11bf1034e08382491bae034c37b8715075e000440f90fd1cba21344e0801f0bba17641aa809101421f9c057919715b1213672e801f1cb20d7c1a68d83042207dc430481f820e39945c8813b12f11c5600f81071cb246fc70e46f7820e38bc3de87b70e2a107c33982071b050ebe0838e2f003e0d7c1aa834d075e06dc6f981e518d21bdc6c143af820e38bc00f85dd0bb2174c1ed837b07d2103c63491631b05034e00f81071cb238bc1af834d03a2075c6a581b7075e034c6348d83109a1bde20f82111696439c30a8e64875f17742ec83db003e041c72c85d3081638741d786f681a707440db85dd0bb20f6c0c580d3134d092600f87bd0f7617742ec86070c0a06841cc9181038a0f54124886d10f631a406289351ba617642e584f5166a207a49ac0c7231a375243dcdd3003e37741af834d0416359c539841f14162e92124d1811ba6007c6ee834d06be09241058d6714e6107c50588608493072c8c0801f1bba21ec1fb8d370bba) (q (ReplayFast.packedGroup 6 0x25ec6c7806b1775046615d809702b601dc1f883e9006a039c0698367003e1ef43dd835f06aa186c3108cc316ea07ac0f285b50bd204643e18e23031e0884860411981a6039c15d87bb006a025c3de807702b6186c661835f06aa007c3108b7503ca07ac2da83f10bb20d6c89a81bb0232342c68f818f044231a208cc17701ce1eec01a87bd00ee056c30d83f507da106407e87ad0232069458380e9075a304436b88ee875b164c1888ae2857701dc1f4803502b603f43dd87b90ba6172c22891c5094a153c72b853f138906ee3de87bb0f72281430d8a0882770c443c7409782b601dc20c80970dbe1b5c01a80e70f761ee41ad834d0276186c1408c148277056c03b8419012e1b7c36b803501ce1ef43dd835b069a0a046084097896e01dc1f4803501ce056c07e80d30f7a1eec2ec835b012e141c25e813b037646b474187df0f860aec73091350cf2281209dce57075a394a04bc0fd096e025c069910f02b601dc20c858b07ea0fdc1f680350f761ee43d685dd0b9621244228883239e1e243c68647065a0c44187843f00d202a409d861b1776020c4bd413b8f7a1eec583808112e9025e67a83ad19e501de03b80d3012e0aec8fd813a875b1eec3db87408577034c23586a70b6a124209dc09702763254727413b81ce01dc00f85dd0ba604ec20583ad006a034c3dd85d90b960d6c1a6885f09ee0a041ca8afd180e0ef4074913513f5025e09d82bb012e0f8a15dc5dd0ba6007c09d840b081e01dc0c78c6901ce0eb401a87bd0f762c1c110803501ce034c3de87bb0bb20d6c1ca8cc3077a03ac89a8a0484431ee43db85d30b960d541a6839f0902143a0f5c5d90b961a9c4a8418f8c8e00d42ee85cb06be0d3421f8211057502662128958812f039c2ee85d3003e102c069803508261f7c207815b0b960d3433c86490132025c01b861d099a17da09dc03502b61ef43dd81591922063c63d864900ee063c87e80d3221e1eec01a813b238a12940f590bb1915063e3dd803501ce17641ad80d302761f0c89a89e706f6172c1a6838f190a03ac0b58ae8827700d43de87bb1922056c03b8159027619f40ad80d31c4602cc42f8e268277056c01a87bd0f76324403b8159027619248df413b82b604ec20991be8277056c069910f21fa12dc0598c95044101de01a85dd0ba6007c03b840b031e056c3de87bb1922194407e8e290f72325c0ac80d319ea0d7c1aa81e5007604ec61482d9060a105473283c70d0510563dd85dd0ba6007c20587bd1922056c0ac80fd0f5a17642f586790d0219fc1ee800f082a220444291cf174202b44b28027004a2cbc14a89e6882b1e3c2c791be831f03f406987bd0f761814629818f1cc901de069909301a60ef409d80e70bb20d6c89a80e70b960d340b580fd006a1eec704849315a2091407489dc80bb17742e58c69084210fa01ac05d0136031401a8077082a03f472b910d01a5105607e80d303763a0c36d80fd082911fe5338ae5025a3092050c0c500ef0d542e987b90f6e172c1a6839e80bb01740d280770142108e1af8355003e07942ee85d3081e056c3dc87b70b9642f43a6854b047e1a1421191c4847f1ef43dc846f08fe08fc613447f8f7a1ee4295861d15ce04b4534446f96ae28d40968a968847129434240a181fa356c00f895d0ba6172c2a785dd081e056c1af8355069a079416683e103ae0ebc0998b5680ef000402e81a501ce03f406987bd0f761edc2ee85d90ba6172c1af834d006e0284210854f1b36053403b85e308460e4c887867303ce082c89f8187230206dc0cb8c1307ba1bf41bb848909ed108e07e842102b61ef43dc8413120611bc6f481ef155e108c555446f81fa250c0cf4415928238221d7ca11153204c454940778f7a1edc33790e703ce104c03b43a98d4e0e7a050c03702b6034c1d483af014211ba1d7c3a90b961ee43db85d306aa0d34235839e875317742e5843f01fa20ea050c0d30bba00dc2e5843f221e0d343dd87b90f6e0d545c280a10d3e1b3423f81eb8ba6172c23b854a814300dc1af834d042217742e5843f034a00d40ad80a100aa0ea40f588550c9621820f5c1eb1ace46046c143a98f7a241432484151556290c1ef812d0a6902861af834d042217742e5843f02b6034c00f85d301420ea429b8425081635f43ef81bb0fb90ea61af834d042217742e5843f02b62e94627862107c501760d2803502b6034c00f85dd0ba6172c1af8355069a01741d4893d0a1e317402980510a9611ac35385b5087e08448878477238a12440508537075e2b7229bc905169e1052248c15b01a611be0598220882b1ef44828b9c875f1ee40a688550c3a2bca1d4c05d01a60d9c3dc87b70ba6172c85e874d225a152a1cfc54b08fd017607e85d30b960d540a4854f073e014402e809b018a2ffc0688e571cfe471429f84511c52123c63f439f8ba60d540a480fd034a056c3dc839f07520ebc04d803700a6366c0a68a9d0c3e2baa1d7c0cf03150ea61cf85d30b96153c1aa814901fa06940ad861b0c3a0ea404d80c517fe034472b8e7f0a7e1ab45b743a9806e014c6cd814d152d0e7e2e985cb0a9e0d540a480fd034a056c3de87b9073e00dc0298d9b029a2c24573862115350e7e07e87bd0f720e7c668809b0a7e031472b439f81fa1ef404d80c5019e2ffc72b8e7f0a7e1abc5f342e3803e) (ReplayFast.packedGroup 6 0x17541a9872d0ef6310c2b482e502f62b342c9831102fe276c0c0895b0f5e05c42ef835d0a020d0c5d0888510d2448c36b89fb187e27642f581d3188217f460e84530a2213120e9c17d14b217541a9872d0ef6310c2b4817b159a164c0bf89db0302256c3d781710db2144c61c88490e3a114c2248757183a074c617838f1c6127ee0b88ba110b605fc4ed818112b6176c1ac8455126a13142f585130e523102280c17b159a164c188817f13b606044ad87af0bb60d640b88295051a0a641488b2117e631045e389ef187e11544fd872912fa1b5c3798c37224630e42808dba93f717ac3018689183a2164288884893df177c1ae85ff13b1279e2ea83530e5a1dec0bd817d03b227144dc8a5918860b945668593062206044ad87af0bbe0d743238697187e192c113845500ee05fc4ed818112b605ec566817106ba0d2c106821100d227545f981971642006c14a89dd8156473c40b49d581d20a348e4815e938b05ec0be87350e6202624dcc17b02fa1cbc04bc09715a526de4d3839923a91f764bc87dc934705d40bc8173122e009450d498f8b2a13d24bfc7a723fe1eaa4bec2a70d921caa4bcc39508b2443a4bbc6a30c261d4a4bac6130d3e1dbc3a849738ada103a2e5c1e31292101c32085cb0c8525c62d387a685d30c4c0c582e9031125be24c89a692db0eec304496b830205f4030466d8f2619b24b4c18102fe00b24b2c18102f6023a3f0c17b02fe031c3f049638eae18a2194c11d17f22d72171c32906560b8c04e495d85ca1da24aac3ab07363432041c45d0105254e151829b033925462f182ef05e6190a4a4c1e30315250e1e38392928300ac0188467101124f614d8188926b089c22a868889fb0a64289811f12c602aa27cc4fd0b8e13e2482c36906ce167421d85d709e5240e035830d02bd24061f583ef108523fe14c871891df169c0b7487b8a3a14541ca486d8aa2153c2cb84df221d21862e285d1087d217e0f081dd0141076e0ed81df0141215620c910e8fe70bcc3f943f5a21e19c4339861507e9214637b8e4d0d311a6e34d8e4d13b121361c9910f0a2e0f7241dc22f0a921bdc1c9437f86fe1b5240fc275033d20762648470901f06c42828189036e1ff60ce831b0536007a3f3c29f03391f7e01587f910ad1f761ee83948f731ee43e7c425083e411a3e1c3250b4e05b23dec56f0ef51eee8b6829b00691ee67bc841d1ee11ede0d982a10339020e116808301790df6291851f06f91eb63a687530d3e1df23c4c31f0f4d1e0e3368675045e27620acc59502b11d7e14f827c8e8f07d43b447418a7a11ca38ac18b0546061a388c24f0382062237bc4650d311b7e0d886848dbb081c0cf46b1a0860e7481a46af84a648da342c18705de0622341c457087d1a0637e87030a321caa33fc5a30f5119762d18e0a8ca314f41f341598a2e0562313c42507cd187e6f186ed0bd10ba614e82e882170c7408585a102dd17de2d285a70ce90ba611882e9014117862a1873a8bbb06cc0c345d9830205fc0d8802a871b13241c645d3830205fc01545cb85e618d43f991c48b6b18fc32082f30af21de22a4c45b0cc608bc34c45378b4205a229ac7930df514ae3378675204e066a287c38b0dba064a266d2410dda455225ec6f32481124e28c8728892316c42dd85bd0e620c146e14481818e13a4352848688a30aac40e44238ad245cc162876a88430a4c357871887eb167c1fa4419812610562d0810b063a05aa1fac31f0df21e9a1f6c2f70c761dea1f0c23b01810ea60d185fa873f145c292811086c718bc32e869686bf1a5c1adc77b0c2a0d56548877c869b13c488742e397f60472168c5270e550b3e203837a85771a34338423f8b9e0514250822581c6037c152913484431a3432041eb9f8a123c7e0401f803e08920ddc01f2499069600f9130831f007c8de415b803e492a0acc01f0ff9046600f87ce81fb007c56b40d3803e1782050c01f06c5026e167834505a102663fb8b02812f04bc52f4077971a2e3c3978b8880bb17e46e38626806b06c40ce401f803e03f46ed8e08803f0174050815b01a60d9c00f85d30b960d7c1ad8355069a001c03b803703ca00d41fb8685238a12942a58d450a7e0f8201ac0d306ce02840038077013217a41af8355003e00dc0f2893d02b6017401a809722c230f40438747047d025e01a80d301420d9c003807701323004210835f06aa007c01b81e502b601740ac87bd0ba6172c2a583e12176026c0eb8096813719f45b140998f721edc2e985cb06aa0d341d44077884201da04bc15b022e355a03bc0d3006a17742e5843f22c20d343dc87b70ba60d541cf405d806a028402e82e301a617740ad85cb087e01dc887916109e2045c6cb405d8bba174c00f840b081e017487e407781a617740ad85cb087e0264887916109e2045c73b4035814200d404d84211b6e025c03b82e30132358204bc035084236dc0ad80d306be0d341fb83f11a66369c01b87df00ba35841088daf084a19e442a4077806a028404d84211b6e17742e5835f069a01dc01b8d61087e084421281f7173101de2e5834d02d6174c1aa8149084500d63dd87b9006a025c15d8119199201dc110809a80ef00d408c87bb0f72069458680d301ce0aec04b8cc906be0d5400f815b00ee1ef466d861f16f207940f585b5069a00dc026818f0422)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x482159c17b0f6a1ecc57f89ef160102960be83530baa05fc0528a7b0efa0acc2c6c6c70d8a03922a0c01b04462bc2159c5d506a605f40528a7b0efa05ec512830312ce177c1ae8a790532144c2a089d914ee1ab42c682d505a60acc51b8a47030628c42f78df68b1b05f40c0892508aa089c28982990f661aac2e6817106962e84408834310d2216c3f4880110721c7447f85ed0bde1b5c53187ab0c8e1a1c3b0817d030224940bd8a250bb6177c2c8858d02aa29bc53a80ab071e003c1ed47618b9a0d2c36b87ab0c8e05f40c08925044e05ec51287611482072c32e81d714de01b441b4761920601ac80481fa8d5b05f40c0892506ba177c0528a7b12ce29e414c85130a82276453b82270f6605ec512830300ee05c40ec8593056a2e84442878f0c920f9a2a0c17d14f21ecc2ea83530ef61df4355817b144a0c0c0c08925116e05c42ef835d0bd647fc38e869710d229dc1138ba105aa0b4c51b91a1148d142e2e6834b0e7e1d144bf40a582f605f45128303030224944b385df0eaa0b640528a790532144c2a0874d0d5a17ac285821f0432089c51b8a4114ee1984665450b8eaa1d3428982990f6205f40c0892502f628942e6817106962e841a1886910b623ac38d86d70f56191c30a89fb223a1d4453b86a70cbe1984537809300da35e42858c948d5b1d5414c85130a821d343d8817d030224942e681710bbe0d741a589d914ee089c22a8ba1068621a447586ad0e36447436b86470f551ab643b817d06ba177c4ec8a7700ee05ec2ea85ed14c61d843b3876b0d5a159453890c708fd1d860be835d0bbe276453b85ed14c6060449284550a260a643d8817b144a05c430d847f0ec2170c41ec15102391d860be85df0baa15848638a708a831ec40be8181124a05ec51280770b9a05c42ef835d069639bc2a087a703b2164c3b085eb13b229dc113867909591d860bd817d144a164c3d88181124a05c441e8a77044e11545d084c510d21d8438e483d82f605f451285930f62060449281710bbe0d7434b86470f1e21fc441888505122e8438e82190ec229044248663089229ba2a0c7b102fa0604492807702f605c42ef86d70a8217ac38d885d10d226bc5d0821f0432089c51b8a4114ee332c33086470f1607622a0c6d700ee39bc3d8817d030224940b885df06ba27647318a77044e17bc30e8ba1146228dc43484210306291a052c2d90f621d540bd817d144a0c0c0c0892512ce01dc2ed835902e2177c1ae80a50e9a0764737854113b21ca43958e6314ee1b5c3558679044e1e2c43e888522e62e843b482910ac2291c3aec6c914e1150603b817d030224941368d29003a006c5318603146109b60c0817f12d2180c01541d38066006c69440a58eaa176c2e68359069602943d587a70e4e185434f8750814b0b643d8817b02fa28941818181124a259c03b81710bbe0d740bf86d70de21bbc525811301d20a346e087930d2e29dc11382bf1022203413640778b9a0d2c39680770f4e074c37886ef014a0b140bd817f022617541a9872d0ef606040b8817d0bbe0d74566895b188629644ed8c3917e61ec42b482e501de141c2c6828d061236c43ab8db90e3e276461f822708aa1312052c72d0b9a0d2c3d386d70f5217541a9877b02f605c40bf85310a8214ec15e8331012e1ec4052812f140e0e1c56585070eb7210c269c83d09a502963d8817b02fe044c0c0817102fa286448d8a4914ae03a414683090a0e134c6d8883f22261d748c888111032029408f42bd82f605f43ad41d380ee17541a9872d0ef605ec0be81d3057a1d6e09981310e6628aa15ec72d0b9a0d2c3d386d70f5206040be8a35057a1d6c503812f123611542248a5b0cbe294a3adc3310a260a642ea83530e5a1dec04b87b10a7614c40c0817102fa177c1ae8501109217ac43389d90e321d6c2628a09025e246c1138a5a941306040bd892f044e2b3a15ec5d506a61cb43bd8097066217341a587a90c8e1e9c36b8a09057928d60bd817d15a204bc52e409782f605f404b4a09830205f4503812f061a246c51e84550cc2296a503c18102f624bc22a8449159e197c563433182f605f40bf8987025e266215ec32d06560cc429d853102f605c40be85df06ba144c28088490bd6219c42c89d90e321d5c3438acf025e296a0e9c72d0b9a0d2c03b87a90c8e1e9c36b85d506a61dec0c0817b02e2177c1ae817f03a6276450582bd159a256c62189db188230fc3d882e50532144c1138455140e46445d0814f02390af60c0817b02e20adc15e8967025a2c04581893914122bfa505c18102e205f40bf8a5914f629e4492898d14ee0adc15e8a098f620a64289822708aa2e84503c86910b61c643ab868683a71cb42e6834b00ee1e9c36b87a90baa0d4c3bd85eb058a074a502ca79025a2c024fdc647030205f44928935089229dc32f8a6e93cf04b42b48b0292cf05ec0be817f134a04b44c645018f660a64289847b0e35074e323818102f605c40be817f159a256c6218a5913b631043d885690532144c38d886510ce2c7449a8c3f0cbe30bc2c88449109101de2ea83530e5a1dec0c0817b02fa177c1ae817f03b21ebc4e289b9159a256c6218a5913b6164c2b489e703a6087c11382230432259c61f8b2100ee332c4ec85ff0c02198c6208c1d185e144c00e845300da35ba0e9c17d14b2) (ReplayFast.packedGroup 6 0x7643d781530b0e0cc403b85db06b205c41a985d50c8e1e3c4408883163a1a242f582970ef6025c2ad88490a2628d40f9872a852f0d4c2ea86150f5907ce355887d22e6220c0b8817d0ab61da442482df0a1a29143648a5483a705ec0be81d503b21ebc0a98181014a04bc48d88b10b0e0cc403b85df06ba05fc34b89d90c8e17ac1ad878f012e1d3443f8883110a156c737828903e628d44f785fd03a628ba0f9c18102fa246c0b882990a261c74424876308922e8452982190cc628f20eac153030205f4052812f123622c42c380770bb60d640bd81710bbe0d740ea8a5b0d2e163c32f865906b628f452980930612025c10c806b0892361c6cc87b10f2647fc6ca87271b2228d4384870b03e507560a9817d014a04bc458833100ee176c2e6835902f60d2c0bf829703aa0eb451a89690dde292408980e91b821e4c1b143ad8c8e06040be812f123628f40358455044e1ed42c3833102e2144c1d688491032201442c87e903f61a2448185ef01d2064a1d6c17d06a617542ad8a5f0a021dea0eac0a5025e05f40a985cd0696075214bc153014a04bc2e6817d06960a5c0eac7ab0f521b5c0ea8a35075a156c52f85018e7e0c221d6c0a50662144c14c818102fa04bc48d8455044e1ed40a9858702e20d4c2ea8501098a21242f78867145e1c64355877d012e28e416f8355830629120eac5cd06961eac0c0817d025e246c22a82270f6a22c42c3833106b205ec0b883530baa0d740bf89690dde29240898a5701d20a346d885071b6a19e40ea871f0efa36e493e8096852f06040be812f123611543da88b10b0e0cc40b886470cce19ac529806d06120a5c51a89690dde292452b80e90a0e16e214bc513052d0c260be88b106a617542ad855714be2954180c6c10ef90a5e0c0817d1236115411387b50bb605c42ef88491032170c42c882f0fa61a2421580ab0bd617b41c0800f07b6293a0a9c18102fa0294097891b11620cc40bd832d0622054c0a7830d0612076451e8a490b1e25a452d8a3508aa004427e40a582f605f40528acd06aa30fc14b8311061a07642c78b88852f05f40528a5902f62b3446f85df06ba0d5461f869706b61fdc17285690c8e05fc4ed82971882144c14c83010302256c03b8171075a07642c9878f110622144248ba108920864617866317110eb62ef835d0d2e06044ad817b159a05c42c7865f171230bc10c85910892131209dc59302750d6e1a985d506b50d560bf80a513b60a5c620851305320c040be8a590302256c0bd8acd02e20d4c2ea822708aa0ca43fb877b0efa0d540ab82dd05c204f45e38b5913ae006c0c18b2086ab237c0bd8acd02fa0c4428581d882af055c22a8227098a0d0c09f883911d620dc0a6811c82af089c0ab4329844e144c14c82e506aa055e0ab815106510d56172856908aa089c2898299098a053c09542978602029446f817f13b605f452c818112b605ec56680770bb60d640b883530baa27ec14b8295051a0a445908bf3178e27bc4b48c3f03b211542c983550efa1c9c22887f70dae30742b4851107590d560bf89db02fa29640bd8acd02e21aac36486c7186e1fdc2b1850d0e8d0c0605288df02f62b3403b817d06a617543d787b119ee07643fb873f06a90a5e0528a3b13f60a5c0bf89db02fa29640c0895b02f62b3403b85db06b205c41a189cd16ba23ac8b987f1107a2c8400d8813186e0c0439585eb035520f60528a3b13f60a5c0c0895b00ee27bc41e8455187d28ee46f817b159a05f4188830903b225a45f949fb82fa029452c817b159a0d4c2ea82dd05ca2f1c4fd87f6907b05fc4ed817d14b206044ad817b159a176c0b88343139a23ac8b989dd183a11441808c370ac6143441e84c493bb23ac28886ac86031aac36287f70ad21da214bc18112b6088c1138b2113de30fa052c077030205ec0b8817d12ce029409682d7118a24e414b85ab0b7616c428685070a22144c57b8afb15be2c0418086ef03b223fc4bf8ba10446089c547876115fd25fe2ed817b052a0a445478ab50d92114247fc5db06b205ec44288770f1a1b5c39386ab0d8a23fa377c5db0b9a0d641a586ef06c725fc393430182f623140be82ff060a2afc159c96903b10a5e0bd80a5025a060449c88c505ae259c0b8817d05662a3c00d8223052a0d8c0ec830115fe1ed42a082ff157e25a458085ef052a088c00d81210fb61b0c14b4541852a1502180c18102f624e40b885df06ba1a5c32f858f15de024c554844910de0c0467289dc86c7259c14a818102f604b449c82d702e21ebc1828540856705ec052812d030224e4462896700ee05c40be83530baa0acc1b1832b051a0a641488abf16022ad44f78aff08aa25a40ec87850dae1bcc57d858b0f1a220c42489e713f71b1c3be478582f605f409688c512d207640c0893908aa0b5c2ed835902e21fac394924113ce2c0c3a685eb0d563a043b4887310ea2c744248785126925a62ed85cd06961bc44bf924086c70ae41b1485d8a161df22c7c5df06ba198434b4363814a04b4159818102f624e403b817102fa0d4c2ef85d506ba217410f8219044e0ebc5548aff06c61a5c3b086470cc6198456f8aef03b21eb4229858f0ef61e3c4f38dba91ff1da4581485d814a04b40bd8967030224e40b882b305ae2d745fc883f802204823b0c5df06ba18044ec46ad803a)) (q (ReplayFast.packedGroup 6 0x17540bf8077014a042409981311302245c0a98a270f6a089c22a81ed03a6191c0ea81d9052e0c143bd878f145621f444089af0ab60b648b98b1d10321da434485130d5617ac3958a2883ab074c32381ed02fa02940848133030205ec098891702a6289c22a87b5115a05c41a985d503e6075449a88591092156c2ab8a2b14421dec3be873f0d8107560528109026604c40f981d303da05f40c0817b122e054c51384550f6a01dc2ed835902e20d4c2ea85eb03aa1b5c3c9877b1cde28ac2ad82d90c3a210442183af22e60a243b486ab0e5628a42f78421141e060c50a41d58bd605f40bd88ad02fe26042ed85cd06b20d4c2ea834b0f4e1ca430a8a290532075417f855b0aae28ac1808a2085ff07cc0be818102f6245c22a87b502fe26040b882b59626210a0eac17d030205ec48b817f002226020e9c1ed02fa02940848133030205ec098891702a6289c22a82270f6a05fc4c0807706a6177c2ea81d30efa28ac2ad82d903aa07643a683051cde186c50e82b50a1a144451090c714350ad60bd817f02fa26042ed8171103213144d7828d05321e3450b8a290dae49020eac17d014a0424099817b0262075450a85d506a61df451582d90ab607b40c0891702a6289c22a82270f6a05fc4c0807702e2177c0f98841108a45cc8e7876b0c36187450e83af081e00ec0c180ad0036283a0eac10902f60294099813102fa17541a9877d14560b642ad81ed0302245c0a98a2708aa089c3da88ad02fe26042e6817106960a440ea87ab0dae07cc42184c505120bfc2108a1712d228a20f9c17d02f622b40bf89810a0e144c51186ef145107560528109026605ec0be81310baa0d4c3be8a2b02a6289c03b81d90e9a39bc73c861b0cf9074e0f6817d014a0424099818102f604c448b8153144e115411387b5115a05fc4c0807702e21aac0e98a2b0ab60b643b488751092143428385131442288c51486c90dde28540ec82910921074e0f6817d014a0424099818102f604c448b8153144e115411387b5115a05fc4c0817106a617543bd869f03a61b1c3658a29144217a414c85130aae1cfc42481d9060a0ad41a141d38baa0d4c0f6817d014a0424099818102f604c448b8153144e089c3da817f130201dc0b885df06ba0d2c50a82d30522074c0ec830506862e8441c88850f1e192c509821100d220dc01d840f03ca287402183ae83a705f40bd85d506a61dec456817f0e7e1b040724153814a0424098813302f605f42ef835d0d2e054c2c2858303b2197c50f4153814a0424099813103aa054c0bd817d115a177c1ae869706b628ac16c855b0f62060448b817f130201dc2ed835902e221242e1887523221da435581d3143600740f98a2913de1c9c0198d290f261d320f9c17b02fe05f44c082990241074e0ea817b02fa060448b817f1302074c3b08a29141e0a6400d812083ab05ec0bf817d130214442898a1b03a628a20a9c10902f60294099813102fa22b42ef835d0d2e0d6c51582d90f62191c0c0891702fe260403b81710b5a11242298a1f1436075433181d303b2284c514830504320a642564109814a01dc0c0817b02e205f41a985df0baa0d741988153117a286449781f3021228d414c83090b5a11542248acf158e1a5c0ea866306be191c0ec8aa3012e0c3c10c82e509590c260f980a50662042451a851302f605f40a98a190aba05c40f685c305320604497801104db464409041ed8a7202920eac5df06ba197c34b410983e605ec0a988bd014a05f40ea81ed021216042c28acb0dde07620f9c17b02a622f403b817d06a617543d787b119ee076442e8ad283db05ec0a9817d143222f405283310bb60d6428685070a222b245658ac30dde07640e98a0903da07cc394872b12fa1bcc3628ab11572025c16f829106162a520f9c1d3141205ec56781d5030224bc1ae834b0bd6180c544801b052a02b43e688390fe221640d48689031a191c325820d154507b60bd8181125e05f450c85df0baa00ec02084971589074e2ef835d03a507560bd8181125e177c1ae845508a62b3c56181d38bfa2762084c0a502f605f40a98a190aba0604497833102e2177c1ae88491082170c43a87f5223e46440848acf13b227bc2fe8a8915860a543564109814a05ec0be8153143215740c0892f066201dc2ed835906a6177c2ea8677044e074c355877d0e56025c2f587d90c36187456283af03aa2b240848ab1052207b4356803b092e2b0a084c17b02fa286417281f3007604220f9c5df0baa10440c183770c1107560bd8181125e1acc55881831512006c14a81aa83a705ec0c0892f02fa28641a985d512ba2b4c3be86c715620a4441f4153814a05f41a985d502fe054c3be81d30b1a28d20e9c5d506a6054c0ea877d0d5606040be80a5025e246c0e98a5b08aa05ec0ec87af0b0e0cc42ef82990a2609b42f68a4f03e605f4052812f03a6296c2c3817b03aa07643d7818112361154198851300ee05c442488830276192c0e7426d82e21c74297847a83e715642ab8a51218e29520a9c1f3030205f4052812f1236074c52d8455044e05ec0ea81d90f5e054c2c3833100ee05c404b874d0ab639bc73c86791cc609b451a82990a261314424876310ce1c72136c18102fa246c1368d29003a006c5278603145d07ce0c0817d014a04bc48d81d314b61154113817b03aa) (q (ReplayFast.packedGroup 6 0x2e8443b8817163a473c0c0817b025a24e403b86190b9a05f41a5813f015216a401f8041075e11fc31d8639013214043b583010e5a029432387a8827b06040bd809d025a24e416b80770c3205f4227845508fe140431a84230131027603b8359030205ec0b8817d0bbe0d741a5817f11be2b344ed895b027a027413482e308421ecc28981f512ea125c0ec83110b26055c61f833d0bd61a643238611065230bc2a48b890e8a0864035881713aa200c20881fb031a09fa194c17102f62b340c0895b02fe276c17184210f66144c134813d02fa01dc0fa88df12ea125c0ec831102ae30fc2c9809d0c321124036813f043e2d6431b80990ad2212443a876c827f205c26291cf027e02a20fac17f13b60b8c21085130f6609a409e818112b605ec56688df00ee05c40be83530baa07d461f832902ae310c1888779099b0d8c0ec41f582f62b3446f80770b9a05f41a581f506220c340ec8b890cc20b763d483ad0f5507d60bf89db05c6108428987b304d2027409e818112b601dc30c817102fa177c1ae833d0bd61a640fa8ba10d9621dc5ac803f1aa6019c31a80990ad21db20fac17f13b60b8c21085130f66027409e818112b605ec56680770c3205c40be821f04322d645c482dd0c72198404c8c2503b215a43b6844f0b2607d219ec7b30c322d0c38e8c4310d218dc5d0821f16b10b8e134809d027a06044ad817f13b601dc30c85db06b205c451d82e319e21cac2f5821d187e211c2fe8b210066006c69042e3947609a404e813d0302256c0bf89db02f62b3446f80770c3205c40be8975092e07643d782e3187e089c0ab8ba10b62143443b8c370eda1b1462142e382f605f403b88df12ea125c29781d884d3027409e818112b605fc4ed817b159a237c03b861902e205f419e828d05320a442088421178e25a40ec859304d21b1c3648099186e15a4286876d0a1221d401f804110922d6423f84550c7230fa134c17f13b60a64210828d08220a54590833911be01dc2ed835906a6175442384cd187e1de42c78098813b05fc4ed88df00ee176c1a985d50d5609a46218779013a0a3414c8411099a108204ec18112b602745ac821f027a05fc4ed817105c616ec2d8851309aa10843df8a3b06850b8e03b83530baa1aac1348c430ef2184c0c0895b013a2d640bf89db11be176c0bd817d1016307417185670ac611fc61b8377240612d2171c18112b605fc4ed809d16b2202c60e803f043e1aac09e817b159a176c0b884d50f8a1f8c3df801b17f22c8408e8451029e10843d9834284d306044ad809d16b200fc10f817f13b605ec566856904d21084289829910c6053c17142698d5606044ad809d16b2087c2c78c3f0f6204f40bf89db0bb60d640b8872b1476211c2fe8b21183a0a544ee8342813b1aac09e818112b605fc4ed817b159a01dc2ed835905ba02643d885690d960ce41118227164230fc423863908423094289844f0082027413487e302a22fe408e46cb85ba02640c0895b02f62b3403b85cd0bbe163c61f8639184a113c02086cb239e02a4034806b00da2e246178663087d1b2e0c0895b00ee0b7404c858f187e18e4612813d0fca05022c7c5690f6204f40c0895b02fe276c0bd8acd11be01dc30c85db06b205c40be832908aa10843958a3b0bd6319442c885b163a20e45d0858f051a2c84208845112d230740ec85110b26211216ec13d0302256c03b86370c7630fc61280410ace0b743f2809c85bb06044ad8455044e01dc30c85cd0bbe473c58e88370d0e01a42128647087e30ba09ec07706660cd4170813d05ba0b945ac8bc7188618dc61f86cb0302256c22a817f13b601dc30c85db015a275c41c850d0a26216461b84210d1617ac4be46cb8302256c0bf801113b51b063b6844f03e908761138455043919f60be8181124a296403b821f044e28dc31b85008ccf18d44dc458d88aa31ac632450b8cb201dc4ba86ab0c3205ec0be817f1162125c0ec858d02f605f450c83110b0e060448d83310bb60d640bf80971372156c3b2886b10e626bc58e878d0f1e1b5c32387290bd6319452d85ff0bfa142c517465980ee25d435586190bb60d640c0817b02fa05fc0988133122e22b44c0849703b21cd42c283050c3a28ac16c876710d621cc4d78b1d0f1a1e3c36b86470e5217ac6328a270bfe17f42858a0e8c3b05fc0be858c8c3705ec0be807712ea22dc24b81d9144a0c0c4b386ab02e20adc4e282c30d8e291c14889cd138e092a280c17b02fa29dc0968afe804305ec0be85cd06961e9c0ec85db06b21ca44b38077030205fc34685ff0bfa00cc2dc8501003600844b045b982f605f4518812d151d14be256852e8b1f006c14a80ad027a2e82297c5db06b21ca40c0895b02fe276c03b868d0bfe17f4590850b8066006c280cd291a4a1e0468e44ad8bbe0d7434e871f129e1a6224bc5cd06961ea43d384918c221d12210c421188102660bd817d013111ee182878c884305ec0be8a04882305ec0be8bf3157204bc52443ad8d4645521c2c0770c261d443a983638c261cf21afc6110d1a19ba1adc94f04190c2616081ce852f06040bd82968603089c34342ff8c5617a214bc003011d07b6113845518d9075628991e283a71e043734153838a061a084c42507c5029605287330e622c12052c385159901de2ed8359030205ec0b8817d06a6) (ReplayFast.packedGroup 6 0x22dc52c89250152088c1138a310a02026421088470bfe12b4394409980ee0084054817d14b2060449282270a02027c1118a310432290419c817b144a05fc4c6834b0a26026408f80e701d212545254099804202a433e809902fa0604492821f146e01dc52c82270a0218e45338565089e0cd41a0817b144a18640b887d717f245cc421876b0b2204b453740eb829a0554051cbef023d027e0be8181124a088c51882191482087c51b817f131a0d642ef835d001e0074051809f14c618040e3869903c6081c69740a982f605f40108a2502fe26340c0892514b202a40758069029a01ac0368a4114de075409d833305a6291c09f84210a26047403b817d004202a4075806902f628940c0892500d629040368a6f03aa296409d82d3148e04fc21082d5146e18dc28081d902a2055409e83030c321f543ed89af163a055c34585ef0b7104ee0bd817d004202a40758069144a0604492806b148201b453781d503b21ebc0a88155029a2964181817f131a176c1ac817102be07d4210813b10222d744d78bf90f1a047c36b850d0e4e1b1453841f58a260a6462b41d586ba0d2c335821082bf05f40108181124a05fc008898c82af05f41ae834b0f1a1e3c36d86471496065c109415182fa0604010892502f62894075814d01522964181817f131a22dc03b817106a6175439682b70ef2125c0ec87af0c361084289829916ba2fe4008811e81d702a409e817d004229640bd8a25060605fc4c68181124a22dc03b817106a61754075872d056e1de424b81d90f5e186c2108299102e473c00880aa81d705fc0be8021131a06044928011015204f40be802114b205ec51283030302249403b85db06b205c4055883901d60544210872702761fac4ba8a4719ee0b4c1a1415182fa06040108925027a05ec512817f131a0d641a584fd01ce03a41408a4a81d705f40c08021124a04f405587c9135e20e452c817b144a0c0c0bf898d0dae055c21084fd01d203ac0a88a4b14ea1e3437c81d882af02a40be802114b205ec5128303116e01dc0b8813b02ae0d0c16a82d3146e291c31881f5027d055e0be8021116e01dc0bd87af099a33da09dc17f02fa00844c688b7051a0a445258a4712d204fa054c13d02fa008452c817b144a0c0c0c0892502ae16a40ea80a903b204ec13480ab0f92057c4d7895684d305fc0be898d03020044492415f83aa05f40108a5901320b643d8817b144a0c0c0bf898d00ee18642ed835902e21f2c41c917306861d9c14c86ab0e4e108209dc17b02fa00845128181124a0d741a5806900d62904108802102fa05ec5128181124a01b4537806b148202a40ec81d5027a296403b86190c8e198c09d87590a0102a60be817b004228940c08925116e17341a580a914de057c0358a410cd619743d486a30709057e010817d015229bc04c81570ac229c40bd856508fe16a452c82d90f6204f4512830302fe26340c08925116e05c44ea8a4b12d2108414c88170686473c3f680ab02be003c00e80eb14c629d41c78a86815305f4010809902ae1584538817b0aca11fc2d48a5905b21ec409e8a25060605fc4c68181124a22dc0b8806d13aa292c4b484210532205c8e780ab0152007401d89df14c507560be8021058a29620abc17d0042296404c82d90f6204f40bd8a25060605fc4c68181124a22dc0b881570e6207640968a6f00da16444ea81d5149625a4210412d8e5a17341a5817b02fa02640108a590e6207643d386d70f52191c45b812d0cca282c0fac6e90bd1055e0be802114b20b643d8813d02f62894181817f131a22dc03b86190bb60d640b8876b10d621d443b89af17420a3414c829114961084523896903b2164c3c688490dae14343ae8726827b05f40108a5902f62894181817f131a060449288b700ee18642ed81710b7e16cc2278455089211fc2808a6f0c7218b431a8099147204b43b5887717420a5414682991462292c21085ff0c3d04b62e6817b02fa0d2c3968731013b076432f87a88043027409e812d05720082096c18102f60274096893900ee05f43da87b10a022c0c31a863715ca019c0208ce2827b06040bd809d025a24e403b85cd02fa0d2c10f8219044e0ebc55485010c5e18dc09e86610f521eac0a0c6a30ea104f60c0817b013a04b449c82270a0201dc0be821f075e18e4572863713ce026416b8619014a1f6443a87bf028100860bd809d025a231416b896702e205f41a985d5004216ac2d885070a1a144c2888afb15ee108456f86ef12fe07645d088ff0e5a27143628778804305ec04e812d118a259c03b861902fa04f4146829905222afc2108ab512d2076409f809913ce1d344e287d910ea21ac4d781570b162bec37980210f0a14020abc18102f60274096893902e2212422a878d0a021b5c010413f80ee176c1a985d50fd61b1c4bb8778827b06040bd809d025a24e416b896700ee18642ed817102fa177c40b8ba1139a0d0c58e8877223e23ac4ee8adf027a150409f8157098a279c2b3856308fe048457b8635001e0ddc28083dd0bd608720abc09d025a05ec5478adf030224e416b80770c32177c1ae85a902ae1a1c28086010d3207d404c876b014a197c330886f15dd07d60c0817b013a04b449c807702fa18dc26a83ae82af01a40bd809d025a17342ef8647085210fc577413f82e2027416b89cd027a)))) (q (q (ReplayFast.packedGroup 6 0xcc414c8513003a053408f87db239e00f4056404382fa0604008891a803b06040be891b08aa089c0ae401b830205f4010806f025e246c2c3803306620a6428987b300ee18642e6817b02e20d2c055801b145e02742e1884510921f4c4158875008628cc10f801d14a218d404f809714721cb439784c503b20c343d486611479010e055817d0c3218dc04b884b06a900760c0817d1236176c2ef821f008602b41fd800f003a0dac527860107b9027e055861902fa18e431a8a390ed6025a04ec02100de04bc0be801b145e060448d803306620a643d9807702f6113c224845314a2294c52786390c0228cc04f821f03b20c4408d8098803701dc010812f015606040be891b0b0e00cc19882990a261ecc2e6817b02e20d2c054844f089229445298635012e006c396872f0139006e097817d0302246c0b883310b0e02ac054844f14a218d404b86391472006c111861901321dac0a7887117f2047a055c17d0ab6156404b863514a102a600d8223014b03ac2e187d3015502660c0817d123618640b885b3089e294431c86351472025c5d088770ed501be019802106620a642898077030205ec0be892f143215740378a890036026408e844f08aa2b14567803f8c720ebc170803f0f8902660bd806f151206044978033004201dc2e6834b0132113c22a8a07158a2b3c3d587a90c5a18d40a04099866205ec0c0892f003605f450c855d117a0a6428987b30c3205c41a985d504da21dc2e1853b013101be0bd88bd030224bc03b817d0bbe0d740378a09043e08641d78aa30c722b14227811d0152198434c406f804205ec0be8a190aba0604497803306620a6428987b300ee18640b8806f03b216140528ac30226046c08e844f08aa11245628acf158e18e431a8549075e025c55182e10ed60c3c6bb411d804205ec0be81d90236161450c855d00660cc428987b300ee18642ed85cd06b205c41a985d5069605fc42488750fb2025c3bc861312ee1d4c353812b01ce0a0427b838682370d4c2ea872d0ef226e2089c17b030224bc0b885eb0c02044a052c01d08a60ad2037c02102f605f450c855d117a0604497803306620a6428987b300ee18640b880a500de17ac05481138b1a2b3a054c5cd06961a3416e406f82f622f40c0892f0bb605c42ef835d01522b3c34c809f0c8e281c3308ac71032170c551882f232209b4037842b0d5a003c1c083db158502a630c85cd02e20d2c0f6864705b9029629c8020813f177c1ae865f0d3102663ec809706c61de2019c02100ee18642ed8359030205ec0b8817d02fe00cc097855d026224bc4cc88bd15a2027c05284510e56211c56185eb01322b3c28887b518ca21644ee8849051a16141598410814b027c0108033025e05ec0988ad1117a157403b861902fa177c1ae86ab12ea125c30e81d9012e16144dc82e50eda21ac4d780a5065a28243c785ff0c8e1a62052c6ab00660084098812f02f62b4430e809705ca157403b86190eda21cc58e886b135e05f44ba88bd092e07644dc8585013e060449785db06b20294195878d0dae1ca42f585ff01321a2c56740a58d5600cc0108131025e05ec568861d012e0b942ae80770c321db443b887502fa25d445e849703b21ebc04f8171174202941858410814b1ebc0bd88bd02fe26640c0892f0bb60d640b8835d069627745d08ac3061e180c5518729032e1a741ad409f804200cc097817b02622b4445e817f13320604497807702fa2a2400d809f12ea125c30e81d91372174c694409f804200cc098817f02f604bc4cc8181125e006c1118ad1117a01dc30c85db06b205f4393872b0132027c056803f00820ebc562863b0c6617a404b86e90dda1bac35180a5070e044c6e0409f82f6060449783590bb61cac04c85eb02fe266400d8223052a1f3441c8bf910b21a2c56785fd025a2b0a04cc45508a62b3c2fe8ac28067008403b86190bb60d640c0817d0152142c04f872b01320474198891b0066046c22a845314b617f4527411b830205f448d8a2f0036088c09d80aa806706040be891b145e006c14a817b14320d642ed872b0bd61864034814d00da294c0198a5b18ca2164475811a806717340c085df02fe17f43468033088234042788394827706040be891b145e006c111829506b2176c39585eb0f9a20e45fc88590d16296c2fe8a4f025b1444090411d86b2176c010850b0e5617ac04f86d700ee06040bd817d02fe04cc48b88ad1302047450782950446006c0968a270bfa1a340198a1b1a3a1444229813b0fea06a409e8b15015504f60c6817b02fa0d741a5806903f2084c509413b82fa06040bd891708a605fc4c085110b9a177c41c882501560ecc0348381084e110450f412d82f605fc0be8021026626040c08917003601dc30c8c65109e21644d7812d03e6076439a847a825b23ac14a81208133008405483590bb6142c39585eb00ee186404c8451027606040be83311236296c0968a4e82770d642ed80210a161cac2f580770c3206040bd817d02fe04cc48b8981144e286c096c22708aa3194288801d10b220e441280ad001a0ed208ec02102f605f42c2858103b21bbc51140a982f605f451a81331451027e01085db06b2142c39340998042176c1ac817d013229742858846813300842ed835902f605f40998a290cb2211a010c0770bb60d640c0817d0042) (q (ReplayFast.packedGroup 6 0x17690e805c89ab062426a819c8a6b09945f84531818a3aca0fcc42503f114be2a18acc8a5b10cc21780d28a2713ac219910e8a230dcc1f2450f89d610c4887450b85ee1d2a0fcc1f9137914262358116866b0e5c21a84eb0669141e057806088330e5c21a82070dba394420c80270725092629f82488a030afc85743c5878a0e5227ec31b0415136638384cb050d135612d91fc899b0afc57c44c5863e19fa0e9c26503a512f626d8394895b152c3a9449785421caa24ac31702d51146062845088ff132464a4453818a114a23dc80103f5115624791e888a7030c7ed445181863f12226c5a502d511262098b288853031482744238f261d4a210c0c31f811046103852a881300ac3fc803087f7464443b43ed818a40ca1f0c4cf1b3d0f0e0fb81ce875f1c142fd438f857e40fa1c3c1e723a10e1621381f713790df63d3852a86c702bc015435b815e017a1aac1b11ca10d0e16081cc868309ec37f433d8b8a174421c4339845a028219ac001015e43340478331864205aa196c4c907150cae2e285cf09e90ca62cb8c9886230f1c018430f854e1caa177c17d0302017a137c39b04dd0b8e17882ef05c60d4417882ef017e017a0a2c409028a0192186c277060b08140cf43038bae13ea180c3230df90b8e032846300bd0b8618980a085bb067c8a1819a85af1744430884c85ab099412042d387e247e2168c3f10e250af63c987488577166c0b442b99f2e1c1c7c942b7885a1a3c1fa42b582fe05f406e42b389ae0f0c1ca429983ce066214ac56f0ee909be1ce8ea484db0afc121426983e24742113c2c5215d088e26b8394843f131c238419584c2065210ec3c309ba0e5210dc0c70427136424d848683eb0e6c65141f38a9a006a0f6c1b10fbd076622689b4834b006c0d241d585ca1422019c21b0065057e14e893c82bb18548a840778d8e01da021c2ab0085055e25989a682ab18543364151879a25ba0a7c0c70f81050630882ba827f1a8c897413d8d4614d209dc2ab108d04c61928970825f0c94477412d8bb2203a095c52308a1047615682d082370d941be41138a3212f2075c46907c102b62bc83ec8157143c2fd40a98a5212dc24540a588ba02f204fc68d0c0d02762a985c50aa10266267838a812f09ec0cf407785e60a9c3bc85cf0e5501be114820a8087147c423403f83c6061a01ec21b0d1100ce326868880433e4c20e8fa2803b047c137880d0fa9006e2e6817b02fa0d2c03b86190042006c0988133007a076401f801d0b5216b42c18a1f006628ac16c876b10e62c7402187a90f56184c0a0404382fa06040bd89170c8e197c1808a26806705ec0be803d03b2008400d8133026201dc456836306a61754019403f82f605f40988133115a0d4c2ea872d057a00ce24b8778803b006c15c817b02fa00f40ec80330042006c098817f026626042898181122e22b43d980770c3217341a5803f10b6010c1d782d5043e00742d9855b0ab228ac50e8635144e1a1c32383630f51007643b861902f605c40be85c30ed60074515404382fa06040bd891702e2010c2e1844f08aa287431c8a26808705ec0be806e807f00cc010801b026205ec0bf817d0266260414c8181122e1ecc03b817100860ebc01f806f8ab61564515863b143900fe0be817b0042006c099817100661ecc0988181122e05fc4c0829900860ebc01e81d90a2622b403b86190b9a0d2c01f8a2b0c6218dc51381ed0c8e1cf43d4404385aa087c5d0403f8066008400d813102f605fc0be813313020a642898181122e1ecc03b861902e20b643b58ba110ea089c10f8849144e0ebc2278639143900f60198021003604c40bd817f02fa04cc4c082990a26060448b87b300ee18640b887350b0a0c1401e8a2b0ab60b643b5887510ee21245d0844f08aa087c50e8a270c720eba01ec01b060a00842c28735006604c40bd817f02fa04cc4c082990302245c3d980770c32176c0b885df007a15642ab8a1d144218d431d8a27075e089c16a821d174217ac2f6888514361e3c3c683770c921b641e98a1f071e288a01ec0770042006c0988133003a0c142c28735006605ec0bf817d13020a642898181122e1ecc1ac8171069620642e189af23221e3436b86db142e004408f80e7050100760be818102f6245c2278455143a18d4513401b804205ec0be8077003625d400e812f117a125c0ec8585030224bc2ae86ab00660cc428987b30c3205c401e83e9089e010442485430a7e21d46ac8e550eca019c3509133012d00f6010801d025e05ec0be8077003625d445e849703b216140c0892f0aba00cc19882990a261ecc562803d007e05ec0c0892f02e22b3c22a82b4807b05ec0c08011125d0076010817d0302246c198801102f605f403b801b12ea22c424b81d9004228642c3818112361aac01983310532144c3d9861902e2007401e8a5b00860cd410f8a330c7218dc52886c1012d010e0be81710662060448d817b1432161c01e8a5b0622029422780990cce294201ec22708aa029200ec077003625d401085310a5a0a3c72a401b8066008419882990a261ecc03b818102e205f40378587025e246c00d8a5b044e115400e8a33007a02942ad8559012e18ec528403d82fa0084037812f0302246c0088330803b0084037812f0662010c010806f025e05f40c0891b0036296c22a82270066) (ReplayFast.packedGroup 6 0x17140a440d581aa0324178817702f21b7c18e81710536028420486d90ba10936126916d01aa012c36285b7053a093406a80c9063a05dc0bc82eb04fa0ce444385d1010a43ba19cc24d01aa0ce406445b7849a035402580c9063a05dc0bc85b706a20bac27e85d10cff02f42e4816c8b6f035402586c4881308ac015429d849a035402580c906ae0a74204871d00560ce603f807902ee0ce42db80068ba3243c48681c91225093606a80c9063a05c40af86d881ab0324025831d053e03fc0b585c50292035417a8620845309f40d8866c80b301fc336404b8192012c07f831d02d6032402580ff053e0c740b885a501aa050c8ad80a1219a08a40c5404b81920c740bb8179009602bc01b88870056001c082816b0b4a2acc866404b81920c74126804b00b205b42cd85a50e1605dc45288ab07be229a2dbc89f0392228219cc8a3000d0936064831d02ee05c40bc87190056243456d890f03921b7c48941d986360ce207ec36d1c25032612680fd0192035439f8023031103f62e8824d03b205dc0bc8173113a242c4c88057016a0bd462e8149134a15dc2be815f000e26844d580fd019e26642db89948ba309340bb81730ba2035444e90dc8ba309340ec817702f205cc2e880af0e9a242a2e8c24d0ba2032433f873f82f205cc44580068cff074401181848ba309340bc817302ee242c36f89990392264c18d80830ba20d3c44e81d121de18868b6827c8ba305cc0bb899f02f2242c33f8c5d0eb909360ec817702e205e40b98001006e1744126890b016a01ec4c981c913320bac170871c849b1744126802303a21d62126c5d103a2076401b817902e6093417582f1125e0724495812315660612126c33b066e05e40b9814901aa035c2bd857d125a24dc499893f0c421acc1d1887122b209322e8c1d9006e05dc0bc81730ba2242c49482f50e8917460ec803702ee05cc03e85d105ea155462e873f133e1d764ce83df13491cfe01180d5031117460ec80b7006e05dc0b98991004a17442bd840d01ae269a2e8c17302ee26440ec803704b62a5c07881231a620fcc1bd8da483b31cfc2e881d900461d6606a818483b307640bc81730ba224a439f829f01aa035c0c28adb1256072449782eb01fa05243ac857b126507660bc817311161cfc0ec893300a6383a0ecc17302f2076436f892e8eb305e40b9893707d200a40da893106f20db46b581ef1b9107662e8803b02f205cc494873f053e05c40e4892b01ae050c49b866712760dcc0ec45d18e7e0bd42e8874500a21d360bc81731116383a3a3cdd903de36123a2c17902e631740a480d501ae24e42be892d126e24fc2db8b1f125d16de35985b706760cdc399876910e2456415f824a8e7f05dc0bc817312161cfc2e8c2f500ae1cf42e881488e7f05e40b98177121605c44c886df133207244c9831b045a082c3dd80a105e245b239ec05710111c7665680e08cff016433f470b815e1c2a38cc02b053a1b62385c31d22b61c2608280068ddf118c02c857b081d19b60cd827c88d311a433641bd837a061a36cc2f5014208c436c46eb846229aa36fc2eb163d1b66119802a893f127c33542e185360b82348c6110d2216d2366c1fd21b11b2e102881e8d93048c4a046c581ba03842bb81488d83150c7d046ad8a7e150c80e469789f213dc28b8392889b023422680908d0f15f40a4467f8af6052233ec123021d19b611d80bc8cd71a842444667863608bc05046658a461c8a320c43121c518f634682f78c8218f417b85750ef1198635084a3090d0af630a82bc82b305644d3465fa2021b4232ec3f307c905668e281590911111e0f781f7202d08fe062823e83ab1ec40ea4033888e00ca32cc367217d18ee0578037072e10d404790cd0b420cc215bc3f51ca20adc31ac2390d3518c634f861300b518be3b787488c5b1194665461d84b6433a30dd1350b9e0522304c24701c5164e20e83888b2316442c945fb836200fa2f7c4c71bc9164e1c48593032117b612c86d28b1b1a7c2c645d38582368a2e1c189031606bc0ed45bf84ee080c0cf40f182e605dc07845bb8c1608e434b45b9840e05022d9c1c5007d16c630886428a2314fc28884728833107461943dd83c6444205fc237017d0ade21a83970dba081c20c83930a2e0adc1ee45ab88ce0f722d4c68d0c11164e0d08c3a8b2319dc32a458f899646ca2c6c76f0da5161e13182668b07152c00d4569834200fa2aec2c104850b2e29e90f883e70d2c2ea8353059607ca298c5b50315114e16291088853464444243358bb215a2188c69d0e3e1b42124c71f0df5017602e83f10491017618880c500ba0cd400580cb0ab90cd600585828623031402e84530622376c2284311866a002c2c380cb838a06240658310866b039c214800d00163d0477582bf21be442485183351f31114e062805d0c3216342298faf0016030c298458d8c3216347d7800b0b0d163626684288b0f1334765455d9a22157475e45839c86404c77585698dbe37cc0d881b7033a0624114831b12a602822b1c4351285157628281b303121ff40c3455388be213200fc953003d154618f827c898b1bfc37d84c5221d0176062800500ba376c82983f107ca150c82c815d0166415a02ec67907e2017209cc14d0271150618c87aa87eb10d410383f50db914ee12a818a8a731b4c36682a70925))) (q (ReplayFast.packedGroup 6 0x434087827b09e5042e35182bc80e306040bd8070820b060c15a40f580360d4c1a582cc81e3176c0be85d502fe0ad406f82590969035607880fb06ba177c4ec836b0bb60f5406a80f5104636042138e2c81f7255468a839d1c5903d62ef836b0bb60f544aa867910462e4c3278c7081e3177c2e6844106d6176c1ea818102f638dc68e8d8d073a01c64d480f1129601c449840f1830205ec40a40d58bbe1734220836b0bb60f546c38d191c62399c1ce8427104503362e6818102f6177c046808f040e10e2064c353069602ea05ec0bd1c6e04246b940bda2c647e46c640bb858e006a05cc0b7080a105c06940b7895212bc06940b58556029611881c6810f046c09583bb061e0622042c59d09ed020e041819f06420282041c19d0456067a03fc6130ffd01ee28d8521090d01d611b80c080e71a6424889d880b3184c30a91f6809b0c74088816880970bcc3bc403d851608f412540338b161cc43c688790ed10096026829f004a0c7407f827d009a009407f831d007a0a7c019802300b100ce026802501fe05e40ba804b063a00f40198073000e033412d8921018a10540b589230b36249423680f11b5501ce0c6804d004a03fc18e803d00d20a7c02585c1067e0cbc2d7817502f202140438079123219b448f841502d6248c01485a7123a249c1c1864f085607ec403883480672224011807f0335009601e804d053e012c0ba817902e6003c48b88ad1346008c01280af016a02dc019831b010601ec50f800701f601cc0c68e51050205d40b98a0f0b8216f419f833b00ea289c34c85eb0c1606a437987f5144620941c183b280eb1b5c0ba81730b7a0cfc19d85f1017206a442986c318922194324871b145a1bc4514407381f60c6c3af403382ea012c0b9804d02f2245c0118a0f007a02dc05a89a3115a01a42e085bd067e0cec2d7800f0066289c05d883100e6029436b80bd033601d450f807d000e03ec14140bd876645e44134073853e17ac08580730d32288c50f8647070610aa052c0bb10fe05cc0ba804b001e013401e89a302f2245c0118a0f142622b42e085bd067e0cec19785af014a287c03e8007019a288405e8371076902f607d829f104e45dc0d4818d03e2448c2a88a2c814b02ec418887f009605d40b98a13009a05e448b8023141e00f44d180690b8216f419f833b065e16bc007819b017a219438d8a29014a209c8bb81a903e2448c2158a2d0de201d2052c3b3014a0e0c3798a22817b1b0c16d81a9076602940f883832246288c37c8a2c817705cc0ba804b001e013401e89a302f2245c05b8023141e00cc51380b50b8216f419d8289104202f450f819b0176029451686d70de228a42f9871a817b05d40b980b900e722b42f585f300e502e63f880b881772084144804b02ea05cc509804d02f2245c0118a0f007a268c034829f0b8216f419d832f0b5e003c0cd864f014a1b5c8918881106610ac1c18a2302161bcc38d8a28814b01d41d985eb0be628a42938de280eb0e0c5118103050500ce0ba8173142617042de833f067617c40d585f10fea1fc44128853076600cc6248381143e191c3258717145900f6026804b0b820cfc0ba817902e6003c01e80bd122e268c0118469141e289c2f88075143e029404182331426284405c87f110a6312434581f703ae34b205cc33f067606aa03ac5f102f205cc0ba89170b8216f419f833b00ea28b418f80b9006631245098647045a084205cc31f053e216442d882522ee0ecc0d48383031a288c08186f9050901d62f8817302ea17042de833f067605dc12d86490d12216442d882522ee0ecc0d483831446040c07a82671ab9013e1168672807b0134027803d063a03fc2d2816e807b013c026804b02ea05e40b98917115a268c01180bb0172283c01e85eb0be217cc513807394521a64293865b0c3d00f60ba804b02e601340bc89170046283c05c89a3009e104c0078073031a13f450981ef03e235fc01e8d6b12b22bb201ec33f067600f43f881aa807b362c6bf817502e6104c2e08853007a289c34691bf0e8d01ce0ba8173141e17042de833f067606a43f787f50fe22004412885307660e0410a817502e6283c209833f065e05e43238c49144e198c509807503f5013e026804b02ea05e40b980c901aa00941c980c900e605d40b9804b009a013c50f8a2302060412085c5eb0be628a43798492820b05cc0bb825b083e03d46ae4073809a013c03940d5922e042c49140c9896e443c026804b02ea05cc05e89a3143e0e0c039cd71009a05e4025817302ea245c011807303ce07bc0cd8dce817b0134027c31d01fe456a026c04b02ee05d40b98981063a03248ad804b019205d40bb817313020c740bc890911360414003804f130608cc026867e809f05dc0ba804b019205e448480d508ce013c05e8351045a26140e48b1f130d013e0ba817702f2012c484889b02e6260408280c9000e0c74027816d1312166c2d2898d07be262a06ac17702ea012c44d817313020414064800702f22424018823715b626140e4898718b617242cd85a5017a26344c5804f07be2622064c17502ee012c0bc890902e6260444d80790e12057c0ba8177009605cc4c0831d02f2242403f82288097012c06480d5063a04140b585c502920bc417a834f0c410356064831d0096093417881710536028406a80b502da) (q (ReplayFast.packedGroup 6 0xf6a1bac5550af60d94003818b00a60bc40a4437184f6025c21e81148057048c018802b08ce0f4a1aec4dd07890d66160810686a7337c06f434b8a36037a19fd10f12f202f219dc3f712c50ce633a910f0efe496a0b5c32502d50cbe11c813b0bfe01ca194c7930c2a19ba177c3230f4d0bae87a896d055646dc8e142e9855601c2170c6a1094e183a16dc2390c021bda166c5fd18cd013e11d804e858f0f344d3416d8b3605b215ec46d0b021d6a0b5c5a702d50ad62b9845f01410a8e29382ad0e4d0a7e301812b0e521a74369429d8d4a13842454297888e3d82148c24308e61acc39c4285833606740c48187003f0c6c00f426d8d1a1622126c1d719f6092e39981cc847b1cec0e7877f03ce1f1a11bc7530d5908ce13282611d8508b6763839b1d9108ae1148ec71d920e6c76642298d6207ee1d283ab206107ce2d084f283b73ec47de84c71f65076628e8486839310b405041bb880e47120b3c46d1c2e059a0dcc45700c50136026816c82430a4409041b5857e0b1483341ab8a3e03920d4c0c5094a00420c7c0010246037402882f50d890606061867c82ff06d40dc807082fb1a8c30a842282f70f241bd40d38b3a0dec22b80d282f3121c194848a82a70d9c0a981c501962934017c3c7005d05d61a782a30d8905ce1cd837482e3107c32840118022121a0aac45908ca05520acc8e10bd100460088158803f004400f416f8022076205bc011016d056e00886668173004405c413980220b82041c011010504de00885c28233004429641058022076a07dc01110bd03c600882e881ab00440dd40d38022063a066c01102b503260088118817b00448ab40a18022034a038c0110141015629e83e4808b077411c818680370c6c0494011802201140b840118bbe175400d840d0816004406481788037004403880551a7a37ac0c0817b02fa0d4c1a5801b058e0afc4a3846e803701c400d404986d208a200dcdeb06a60d2c16382bf003614a41f28049026d01c6006800b00aa33e469c801100e2176469a8261222247f405e4055830205f402a40c980060bba038c071002203248888db8819301c4064824704da3682022c0c50089032606486ab017903260bf817d01ca12940b840bd8bb605f42ea817f01ca12d406282b480e303240b880c702f605f40bf817480ab0044033404582fa05fc25280de802f12dc85c40138776269a008c011002605cc0ae8365000a0da4078401186ba0d2c2e685df019a10e407d8211002217642828017008a05ca00bc5df06ba1a642ed83db06ca005c47188c711ce01c43268d8c808b00442ec8013019a17342ef843901f60d741a582110a0a02f402a835322aa001c0f281ab07d203540848e371a3a011472d40d58bbe0d7434c85db07b6173421c8cfd1b0236346c38d73074a0f4202ac5db0bbe0f6c1ae834b0422000c2f4915500aa0dec06480170e8601c406a8d6c81f7004c0c0817b06a60d740478297006e05cc1d681e4819b0d4c1a582c70036004c0b884e5193e443a05ec6a50d4607ca009c17302e21a9c1b4801306a60d7405e803703f502f60b886a70022004c06680c506a60d741b390bf03f502ee0fb8af4802f02f407d8e0c80270044009801702de43fc0b8401782e600441ac835d06960a040cf82110c2a06a40b840138002004405d835d06960844000801106b205ec0bf80170502043c001800102fa05fc06f817108f2004a05dc105033501162ed85cd0bbe0e041d2843b07b601c200bc1050339004602280111b3a371400b8d65019214a415f8138808b0114000835902f60d2c0bf810d021e09fc2748170802307440088017233e357a008c0450002004415a4017808a000c1a9835d006e05cc0b8822903c900461ac834b04fa011400181d1002e00441358e05017605740b940bba1e237fa008c01702fe06040c1802b0022341a00bc1d12129004e05d85e8802306040bf8013128a00444d84013830205fc00b8013122103d638383a8817b03ec70d83a51a1101561a9835d00aa18cc0f240bb8b9a175430a80f4808b011405e818102f60d4c1a5808d011e19a405d85cd0baa05cc2a581a986d2480a022c1c9069601bc2e685df087601140e881cd057e35a2022c1d1008a107c8cf8dd0808b01141f181a903a20fa44b58041233e34d20d4c17b02fa28fc0358a1e808b06040be894d123e07bc1f183e912d6011469a40bd8456078c2e685df039210e44b2835d069608340e8818102fa02f40d48e371bbe36346a7841f03de08b20d4c0bd06ba0d2c106818102fa06a48ec8d651a5e07c4116ca3f00822532115c35306ba07940c0817d00c20fa42e685df039210e44b280bc839305cc1b381710d4e44a40e481d1212a37fa114c6a722a907ce2e681f2839307241ae834b0c8e08341b385cd030205ec1a985d5058e006c2a7854b0d4e45540f28229006e0232114cd650a0235a20e4c5cd0bbe191c034843f0392443c272817083f745540f241c983921f840b8c5cd06a617541a5817083930d2c2e6864703ee177c034843f06ba08341ac817b02fe0a1421289c3154e2dfc0748dbd1b3a098c6d041ab830205f4000806082f305cc30981790bd106a620e84251ae505e60b985cd0baa1a9c2a580c882eb043c23b80de82e717342ea80f58a9e03d20b8c2c70b0505be2ed85cd02f605fc1b3800506d2) (ReplayFast.packedGroup 6 0x10602089cf13a2272423680fd026501060bb80410b5a112c8918bcb17822f3443f846d01da134a020c7af00823c642c28be28067047c891887f17f200cc0bb812105fe112c5e7403393fa00cc50089e108da03f4020411f8b0a162c65f40a3814633645068c77199a05dc0b340a38f62028c4e98beb17ca2f445e28177089603b415e40a387461acc4388bf9024227fc50189e308da0db483f405780ae2f6c4f580a31935015e02b8bd9190e27a45fe830b0241015e02b8bd713ca028e09083fb0745015e2c2872f224621f443f917317f21dac1d1833317aa272c5e180ed023d00f617a807105fa191c30c803d18fe320c6408bd30ab61614397912305be21e43b5403d85ea01c417e800f0c8e18640ac80a3007a015c0a440a3814632c46578cb313e21ec42c281771e31028e0ad8cb7197a27dc6018be10b021ec40bb828b01da028a0adc58b0082448c0bb833710fa27cc4fa91730e5e1daa0acc5590aca32d2099c9cb139210a44e94081838e0c1407d40418b160bfa01ec44b089e257a019c9e908962782011c0730bce008c369811d054d008e02184b1004500961b380810875008e15582390d32062c4ec851f06ce0d9490c872906a2010c355800500e6028406e80250046252403a40258c72184430c82ab02b207843ce857f0dae179c3238619047201c417e802502b60c8418a87030b2a04cc01988d7112e233c45c828b0082159c5f640338aca00cc44688b100820752019c2d90eda21ac43889af22b2448c468803d11b1009617e879d0afe1b5c2f386110c8e18642fb87c70b3a165c381831304ee071c0128033026722fc476813311b500ce15688af116e22e445a88bb11620b7c2ac8032855b112c2b382ad0082075447e89070a060bfa156c897111a224c44c82e5006505662f3815911660ab4020888e86a30bd42bb80710142035c197873d005a0c340e3432f800610dc0b2820901290ab645981d511d10a9e00280e080e701dc039818a80ef08d431b89d880e701cc17982a700ee1b1c156872b0b9e14649218637030e171c2e783690bce179411c869900e21e4c09f831309590bfe3d78f188243143409042ad854e1b1c39241ab8a4e0ab439440738a5a01cc35181ab06a20d5c197872b0b9e0bfc3be432f80e614b43b7815d0d2906ae039852d02ba1a62039c52d00ee01cc34e811d065e0d3c17c81ab0e5510a63d7858b08963c62197c11d00ee1de42ba857d01c90c2e214830b0f2101ce03982ff13b20d443bb407380ee14b43908073065e08d40c2452d8aa21ca439285cf0d7a17a431589d90d2a0d4430a852c8aa30d5c15382ab13b218dc0c2416788960db40b3452d8ef21dec35e894e8a4317242eb84f489fb10bc1db912689c319944b7872289bb1a7c309862e8953128c33540b584b244448d880b50da112761ab91b7237608e4305448989be10f624e80a088631a840d4442b8d4217b21d7c45908ce023a143c7550c2a1a8c3c9810b0e9614a41578ca908e502161ca8085072507a6091810c83b30ebc37f41c988620722077c00b001a13f400580ef03d22cb40ec8ec883d31444215803701de1c340058eeb087a3a8a0ecd10d1d9503be386800b01de2cb476640ef8856000414381a101de11ac0f4870d00160dac59684a9087a3b240ec8ed522ba0e641b7909286831e7c13b8680850f03bc01f834109120a1c2154489885603bc235870d0002002c1b58ed503b212a47678d431d910d06077803f085611ac000800b03360a1c0f384a91d9e12fc05982c91dad0a1e000819d0336096c18d8241048e06140289147020903be0f4870d0016003474880ef0d4a3a54745828705ab06841424287a2ba3924383915d07320e5425b84e7050e3a1a109c1d1138103be005800d06823a2c123842b0e1a00041b582131d0e03bc0ec82d51d2903be005800d04263a1c21583411d16094c12391450e1a3a44000836b07ae3a3c1cd8d9f048212dc12d80ed01de121c04180d91335084e215800b001a0d047458253048e45143868e9100020dac10984e11d1e367c12084b704b6020c08a4341a28a10ac386800b001a3a440f486ab00020dac0c581890342122424d84a10e56137489e84e11d1e0e6c6cf915d096e0d0474a44e189ce1f7226ec2f5029112260008489088f038c17a8c5c83d310ac00081e9088e0964253828f0d42138436980e305f23172223c1e908561c34000800b001a0dac7498ef3006e3aa421e8ee903b23bd426e84e71da648b475a41e983d2002c22341e983d2002c00684fd965a3a2a0f4c42b000244ac12c9111001600dc09b81e300a244f4365881f165a3b440f38e9d1d9e10940f444e18002444412c84a700a2038a26ec001096b1f742e785c7093626b20ecc6a509ca0e540ec87dc8883451422044a99d3a3b2c1b490be88f348bc242446f8b2a153a232c2050a560c7c0cf443d883e1c3a215c42b0879111e2888ef0888304dc21fc25300e110f60058511085b376c765442b86d244b21d3c41f074d108e2eb882c882f166c21e441589ca103624582e7890e443c4bc85970ad621ec050413985ce04e2205c59708ae0282204c7a50b32167c24243e38a461c9a105c34506a2082a1e8c17d0d590f3643d89a68793109430b43c584e609dc08243b584c648921d9c393221e0ee427680a087530aa40e3438388be))))) (q (q (q (ReplayFast.packedGroup 6 0x142e30a86a30f26142c2b743ef84d6099a144c3ef051104ee309869f0ede04ea2ecc4b701ed0ca68869032859b18543c982cd065110567e884151fad13ae25284ea809b1a9c0a784e7024617642a3804c8bb3139c0c045d58b3a119a09fc279027d15be3c986a30c2a05f43a5856f0ef916de2db813c8ba30afc88444d39efa14047d4449d8a52053a12fc25f062d016624e805885cf1a9c17343f586620fd42698e5081130d9c13d8088898b076c26244ad818a12b22dec4e90b7912ee18484bb17e1173601b912c877f02841df851c88931e4c30a81930322096c0f3813f089219d20ecc25b03b1172e2cc84968b270e942c9437380aa0dcc3a045b78e0a1ad22c8c41d0e1d14e60f8841d0b2112a602a917f0e81047e08f90d489470d944a7446f89461984254853908dd13ae27580cc862f16dc18b424b849618a22d3c41d03e2073c1f387350cad14c60f381a106be027c3bf87050dc514762d3839489e311a409542e789ce053c06382e686e312cc095434d81f614c205fc0bf0c22172a044c19f01860d34278851d000e02242d2837080fb01f40c545c384b244440ab913700f90dfe12c911109660dfa2e0c0fd00e20c040cf4469891a087a1fdc2592222055c014807c82a7131c8cc407d89660fec8e2402f838a250c0a99263005e01f423445bd8d4a0da4063848104f6024438185e90b321d0c64c459b8b3606022ddc5710a9d120e246916a862f120c9048223062e443a2dbc4e509be135c251853909d602822d3c5a7072512b6352841487bf139c19a91b503020c74388827e82e7123c239817307be1c3a1e7c41309590f2e1e783ca8b5f0fa48fc45ad8af6014c0a4448589ce031c24240218042109420f909c85cb165417245a789ae04622d1c45b0cdd167e20f85768b1b013408745038b46140a0b6c31d02d9162e288805d0b13376c8284585874233048f645838782028224bc6fb092e1c0a2c0c9ed02cd14762788114817b116405e437b86f6471419a870d0a3a0f6a11dc095012600dc11d80c112861a6a131c26317e115fe2f186708adb15ac25280c50ada165c552411f89ce443c06384e7072a0ddc08f84848afb15b42b9848485e702b4179877a8aef0afc162904c8ad712942b3448389461a842414567818a121221ec515087915962f181a88ac304648f080a08a731a8429c85792411157e1ff837a8ab7492405044eb876e269a0edc4eb03b515661dd83b087970f2c050425f877648aa09ac03d018204d41a4825e8aaf40fc3c090388aa31a9c2a2922081d7030403a80eb06ae47aa179c2f303151536350894e8a83109c1c4452d8d4a06a2293c3fb0315147e006800b1d0d14361c781cc8a071bd43c444db801a002c74244d38c0218d211ac1870d0a08d2256d1a9186a12b2264c1d7212911862308782871f0b141c7446185de1e9c338834908c112b60d185f889233a740f78eb8846b2a340f282350ce10b8e000807105c604da245c1ad035e01c2236c1ad035e048409b43eb87760cc2150c11305420f8c1ca43878d3e1dcc36742e984620ba219cc32d234e2072199c38706710b7e2e7835285270be4343421b85824422015c21b00550a2623683eb12022104144917305be1c6c19982930ed61aea16fc6b90d6a0b7c3b5446d8f621ecc35a446786ce2b8210bc141042e0886308822082ff05fc0cd44638e0e1b8a227c41d17bd088e1dc8222889b068c71c444b877212f20b4c53702d21694887442985521f9a076c1d701d9102e1e2819c85ff098417f43fb8aaa03921e6c0d9049e44dc4d343b18b761812153c3b1054e3d721d8c1ef03ee40021d1c7070cf62e7a055c3a5034602aa15ac56d0fa2153a08fc597056a047c2b689ac851b09ec08a401d851a00721a8c4ab0cbd08b61dc83cc83f707ec116434b8c2218f20b3c16703150ab62e482ac804b169401240238bfe008a124c69d049103c612c80f0866f185432040d5818e0352198c43507250c5e2b6840a856b147415a40bf859e101c0f1803f12920b6c4f68166804f119c01380be861720ec0cd4167830e47141bd87f30c8a190c30882da81e7000404a808f01e6059c09a42ff84ca400a17ac7030dfa0cac29085a105cb146405040f380020ebc1d84019803203ca16cc59d0b3e19d2166c45b0ce90af63c98680855b175c290827909e50a9e0f88f888517098c1328fb884af14541a541db89b602820eac3170ea505de0eb90f082cf118c1bd415b83b6056c80784c92035056e26584cf200d05660f781f7204104ee19183150e9504ce2cf8540825709642c6412184ae01c208fc56d0b2e152a05dc427017504762ca84fb0b9e153a07ec27704e601c2076c3f70741028e33c862281231a942454081a38a0dec22c80b680e7376c7d6405784b2038a021c037015e1132020c46706f500f60478331012100ce1b486a5129d008e0c5802304721a644ec82ab007a00cc27f813b09221ca201ec2ab059a12440954033847227640118699055601cc019803d0d7e253a01ec6d30d3a06ac39485cf01ca0bd44a48148806708e44ec863900461a643238619055601cc08e87250e56010c36b85cf0b8e14641bc894f0d461a9437486ed0a9a020400780e505ea01c417e803d0066155c2b0855f191900ce02b80a3006601041d1886b10e226bc5fc878b22460484397858b13f1) (ReplayFast.packedGroup 6 0x3d400a428b844e41c207ac2690026031432c80f4802b086c0ca8fe70016005475c42338aea3fda00ac013018a196400a4195843606541198fb921e63f82119c195043608cc2808fbc8467086c53f8072832b086c0ca8233099a40aa119c28b219d065610d839f032a48b43539003057e09140058233018a1544173439fa45a065481782c30612150c2d583e6856f3b0c0059002821f004c0628659021d086e2978013056e086c21a85b907e90dbe0628658856f004c15b821b84362cb481c821b0026002c76881b11be606740af820305010bae20182ea85cf0b9c20642ff8342495a173c4df09ae004c2c1851c8577075c4e08df284c715441ab421b8436098c5968fcd0aea3f3a10dc4990435098e2978263165a0cd42704263843648b41318267866a03ba131c575207d09861f9871284371a9c00980c50aa21964206851d09ae137c05083c1165a01320fcc4a1090907be0f78af5210a26f484541efa10e26f4846416d8f86456c18e8702829f10a489a412588262bd208fc039000d03e61db855e81ab09ac5cf404d829e17b2009c4ad0026126402680131a8e0f7c19a80d501f211bc07a801504d614d408f800d21d23c9208fd0e9207103e606a804d07be0cd401780131a8e1a9c07c8f4b1efa3de41348f5a81f303e4039849d1f9610941e491bf1f9103e608f81ef23a2417c83581f901f215a4832411f9fe210940fb8bbe821f111c88840d5809a0f7c19a82830026351c06a810f1eae43cc039410f857e35242698f6a81ab031406a8d470d4e043c08f85d100e5047e6a382bf023e0f0c884902a823f05342a880c504ca047c900923d0a8e126c05083c1224e2aec22b836f1579047e13285d8821f083c153810f018a0e0420a858700e5043e17f814d1541035629b82bb24010136009804d0bfa0354596821a81ab0b9c06a90f31f1903560058eab245a3a62026c01305ce1a9c1b3804d01aa455481b84bf09d5035602680c500261a9c1b380d5021e1c34206915509ae047c28f8fd5097e02ca08fd22d2116135425f81af212244d430a84650d5e122a087c10f0be201ca087c2ff04ce48b480140d5818a004c35380d50ab209940a685d908190136009800b01de01340878eaf2292138400580ef09224742087c11f0be203bc005810e823f03bc0058ec300e6494c6a4410f8466099a009c4ad00260f7c009811f021e376c2fe410f8026047c1ef8013018e139c092870d072a1f7443d8525073e12140b6810e824b004c13082630ba2049481f426384c2002c2e88ed709220b22130c0132292121c092cb4b08264582009c013024a3d2c7ac8f5704c20cd41318f4884c3004c0928e9900163d3429791dd076a3d22092c2612422098400983ef23ba13347be81251d390fbe130852f00260fba130c01304c20cd41f785f7099a3df47b78f7f04d6150c86581930ad23dda2fbc4cd0a6b3be40068f6e87df3db47b585351eb5098600983ef043617f413085f717e23e3a2fecf6f00163a722fbc26100162fc475644db89b63bec0048e9e87df03bc7c78f8d0a6a3dba10dce9b00163d72009c01304360fbc19a8e731f5911be783800d241a3f021f7cfcf1d5e002c2378fc08437004c1f7833500e6161c10d8fe487df39cc1f745f18b0e147e7eb800b1d6d0fbe00983ef0a5e3efc237c57921a90fbe24384bb00e5035628f8f0900123ac2009cddb00260cd406a845307de41c206ac0d51fed03d681e800d1e510056786800d241a3f9a009cddb002a41c476b800b207e0314252852f0026269c2378ff720c20e6407a906e802b39cc00a44e1a07a002c76a41699daa0024794414f8016003474540159bb6053c0b480bf243e477412f877509c217c42fb852f1d723fbc7f980150eae1c1c4bd86b7018a129486a86ef0c1117de2978ff48be314bc7f64169a29203bc0b4414f829e17b429785f08be73b340048f208be33ae40048f0c8bdb3b1c0048f1a888f0314253828f04b2111a2f4c5e91dc6003474b45e98012002c79b458d8d42129c05a45598ab23b840068e948ab300240058f348a5f03142ac4487890e2cb48024487801603bc762414f8016053a0b4c23f02d221b404d838f029a14ba0a7c00d01de3a2206ac14d058a26ea026c4e7018e1a9c0a785470b1a121c06a804c876b3d2c7ab8f53076a3a62092d2271ee90136026812501b2029224ecfc1093a40e21e4c3c901f215a4783449d893a189a052c189014a062a2efc1890dd6062a0c2c5b50309173612781888a6309ac8e88531201116ae327873a82ff01c40ff817e8af30fa43894559a422088c2ac456d887e062a2acd145094a435489a837501bd15360cf819b04b606841d144eb816640f21a8c6a104b2499425383511229032e2098b4a805f032c1b3802f000d0aa61b4856c82eb0aa40ba4499818a13aa244c49909110bce2bc82f287f70fec8d843bf86d215320f4c0c303d1009622e8024853f0aac14f4341868e0d021abc4d7077d0bae175855923ee0d5c39345758a860b1460545458c2a0e5c33a82d90f261a5a197c32f0a9510be21791e089cb0da42e6403d8b5600f224fd0bf1e410efe26f83be80b3158c4a183c700b104ce82086591e3d033601b90ee80b310bc353851d09ca03342a2849f0aea04cc02c91ba82671d2409987508bb73aac0ae8ea68adf18543c98ca102f9)) (q (ReplayFast.packedGroup 6 0x48bc2be4015802a09a2014c71102ea435429684a5134e117c06282a502920dd406f8029030e03ec0c6829f0506026c14583cb02ca06a431c82f30812084c19342df87ca14a423c42a987b60c5c16f42a5865205d20a4c4a500260d440a4416399a6024a0a4d21b21aa117c1994015894a03141a98149226e058c2718115055200520a4c34f06a6052415280e286a31f4420785cf0af60a7c27d4333a1aa25cc2b54329807200ba18bc0130476486a185c44b0a1e156a0bad18d1bb605d405f90591e3e0c262a183e5008e069a159c513089615820bac17505650c166ed9040851b39cc7b8418f8316030c1b290ef031e02920bdc3fd02f502b6259911102ae46c45b4825906fe02b414642f38bc608243d1866e85df39cc7b942eb9e0200247524239a49208b411c42b79d5a002478242b3856612a42c442b3a31a42920bac18d0c3239cc0ba82b68463079c104820100e22adc34240a5814a06220bac3fb056608c2052c17501490b0e6ed9058856f0adc8c682eb20b213347ee42b786ca463415b80cd05860bae6ed82e7a0aa0b14163c54316ed0b0e82c84c91e8d0ade7b98fa11f3a0b043608b76846344448d8807d04620ea2159c4b302ae46c45b482590c060bcc36a42a985524352042c013010907c600981f0855700dc283405d8026017203ec25900f90a7e0618dbe8387070c2e6428d8a460a7a06ac4cf01a905b629b816c8517100c86242878a5211ca135c471050e12dc2db4269816e0b1c0504263899e4662065c2c50195097e2c98f988347031c0d140a9818a107c63e80a907cd08f68eb80a9218508ee29283da847307241d942338c22128c33785030ce1032e2a180ca844742041d1907a80ff01fc0cc421d8a7e47d4095421b8aae40f2065c0cb047907e6818800b1d9107c62e485d709ee13f20a5c0c70295074e185823910a106ae13d81aa839f133c0e941ab851a04442148082834713a404b814b082e0a320cac3d5076105de1ce8540829713a40484141894a16bc8e24135898e11a44db41338eae1892092c3a5079e0e22087c367075903de1fb8054816703f4182405f87f20e8202ec4350a890166908910d1bb6004c02e80590166162c02f80cf801a3c7a02fc001015e078c4a480cf00bd02ce0098ddb00ba01641c0800d026501766ed8013065101668868ddb00263dcc00983351ce63faa00dc1b109a9005600d827e8027017400a821d002a4584209801300b2046202ec05d0166004c00a80c709ce443c11181190afa4352059c015018e139c25a405d802a139c887801306ba0464209805987ce14a40fc404f87ee0f9200ac4ad002900f633b86528063075c4b1402f818a44ea00ac04f006200548ee802f09c100c60278015002600c401e83eb0ac602cc7e0403d809e00c400a821b1f5a3f2c0f880591f9e00f47e0805d0167002c757405d824a250a02cc01306ce01248ee8fc91f82017485f81771e0d00c600a804f043600c402c801301660e5c21a84df01ee004c1cb84b7247e10d413581930dca068438291d10c0e079c6bd823a816700540278059007a02cc135810f00263b9c4a183c70826185c0c983611e49043e1348058816709a481c4059802a4774027821b002a00bc8a4403180b2351c02491dd016600bc35380130062002c76740b3802611ac81c903703e2072c0eb8f1b07da196202cd1dd00921a9c0098fef1fce017420680592291013e009801501660fac2b1839706ae013c11f8558809f43cc00980b3002a158c1f5821b009e0ada07bc14105de09b2059c0150166043c07b8fe103e204d41848fe4826b004c1b3804923ba3f7c7eb805d217e05dc785410fa1e602ca07bc4cd016503d606283508167005410d804f016640bc2a1803d2006197478b836f002500f612f803c8167004c353804923ba40a40189002809f086c9168072807b004c159842f0776470c3a7848906f20bac28e403180ba098c2064015802a00c401e8d471f9e004c21a80f51f820b142a181cf21961cec0f381351f9100f60188015002610d46a380f5007a40f483882c50a86432c11e9064807b086c00a8013086a00c46a380f5016609ac1cb84b7086a00f430880f70dce47440a5877f03ce024c339804f0d3502ce7f38ff7058a150c865823d1fdd00f613583328063005401880b3007a043c009843521e63f947f182c30a860c245bb873b03ce3f7c09ac77f0f8d043e266803c81eb004c1cb84df09ae0cc421a9249077a1224050921f026a000400891c50bc6100c230403d806202cc0098015072e12dc1988399086a086c15f803d1f763efc2a18b7701ea18447db403d80260e5c26f84d7245a40bc2a1803d249212242bc91c4807b0cc421a90030cba3c5c01b863b007902ce10d801500620d9c350894f0166097c26690f31fae3f941688fde8167097c0098073245a400c81785430cba002c05940f59f7a3ed46828fba81673c5c31d8ec28063351c00ac21b1bb60054141803101360c5c05980f51f964174835906d20d209ac38382c503262fd40d081a30356183476840f5851609a41138fce81673fc41198ff4806338d400ac21b032a00547d685331f9500560ca80152072086c7f8906b04d6417414192251da2043c83487070166026c83682c517ea06ac3328725055600c2059c26b0166064c831800d034200fc7924015832a) (q (ReplayFast.packedGroup 6 0x652023c0151bb6005c78d805d061240fa00bcddb0046005c0628369217e004c1468ddb00ba008c03b8017016203141b490bf008e03cc01f81a1038a39cc03c8f7500660e6c09240f39bb601740118017018a0da485f8e731efe0b447bb40798a663de200bcddb0046004c00b800d1e39005e01180f300ba376c0628369002e14cc07a8079001a3c1c7928f2907c214c424f40f580ba376c011853300f200cc83682611e4901e60068f2b05a23c8a00bc05d00ee008c0628369000e1c4407a818d00f2096c13f819302c206840c08017233501e68da81e9096e01e41c583991f8d03ce6ed80f2824b45747be40b1819e096414780b112921ef207ac14b090213a42cd8c988163129c2154077802a376c011812500ee017481f8fc11d8e02c400990310b4e40e4019903d013214c411440b1802a376c0c68023024a03d403b903b00ba40fc81b838f058d01de0c68023024a03d46ed805d00ee04a401f894903c6093c0d0818d0322079c71c800b1da2085c05841299bb601740058ed705a23b3a027c24d009d04960118369024a033403bcddb00ed03d607a858c824b376c00a8e730bf9015e14782e100ae16542dd40f7883e109483c40f182521b12031c5c70b2a172a023d06f08a63dea011c06300ba011c888802303c6074400a8ddb2066416482883f10496432a031c05d008e444401181e303a200540e6838f228206d2011c047222207440d3805d00460054841800d1e8d008e2888063008e46c40d0911103a2049412c801506863c6c07b903703c201dc38880fb1c7242c481c81e7004640f42c7842101e23f0203bc0150099008e308869d0f3e1f1c337845b00ee008c3674125808e09644d9911103a2005403183430099018e02e80151bb63cac006903e808f05540318125008e033c02e8e731ee600dc173905103c605143bc8713044e0fa42d8905282ab174c092406380c60dcc092c12500ba0b0a092c06300ba11546ed906e819f094c0ef818a80c700540238155024a033c0f18949007e091c031818e81631a440e340638e2a06342ae8e7300aa3dbc1f48037088602c403140cf802a033c0c74125824a00540c7cddb206504960aa8015008e063c0f1805507d20884092418f82aa033e29e801500ba0154067903b06b24222067c0cf206e0e3c5bb4155802a01746ed903e819f0b0414840479bb6011c067800d1e4d033e02e80cf0596003479540479bb6017400a903f2066015400a8f1b008e1432094c61b2279015e06284a700ad01760948d4700b904a600a812500ba031473983690a66376c7bc90bf001a3c92092c53300cb376c81c405d80ca376c00a903300ba410402c8e4a80bb00540328ddb206614cc829805d209e1c3c73984131ee6003478f8e4b0e2208c4866405d80ca376c00a90330a66414c0e182ef00ba414400591bf246208c47658413219a3c7a032c51100c903ce739800d1df102962d483e3013d01968868ddb002a40c40c78065014a106481c80f3216e40f2079cddb002a40d43098129089204940d08ec70312061c38881dd046203cc09c856e82531e4c0ae86a3222246c412c876f025613740f086cf09620cbc17440a5802a017420c903880cb376c00a903700ca14cc81c92311e36029430a8015206a40c4224812503423b1c1b18fd9025205541e940659bb6005481b8065014b142481e40659bb6005481880a50a72019481c418f802a376c0c74195802a063e7398f6e82eb04140c34149873633fc6cf413d81f606f4038411795b603ce35182bc81e3048c36240eb8f261a8c1668675084610ec2ce849681ab1e5434040b58412058404640a5a36206fc0e282590d3e070c188871f014a12ac09e83870f2601c437e827901e2263c0d240a58d3e0c4438f84ab070e01c43ca82490dfa0ab40ca406580ca112415781a10f0d01760e1805d0f3203ec0c3818b037e10fa02ec05d06bd01963c986a30c2a1344285818a80bb070c104820101f615b2022c6070c5a182a00ac0151c6a052406a8ddb031a0054032811701d602d41168397086a49240ba828b008a08e4050805d066e1684104822f01e602920bad249086a0cc41cb822d06ca057430a926b066e19c405c84f7040208d4938818e822f016405a40eb81aa376c8c69053209e113476540d59bb601948ee80b5a31a4102052c0a5049e10fa055c0091e05011620381e3007e1c544f68045038d01966ed8149002a0d94055803700ca46348288cc720a6057408b905681570524134828b02ea063400a80b51bb6463482a9057198e414c075904f01563b2c13680d51f8909b6061818f0246120c1a94269802a376c8c68f1f20a2075c878923120a505ee19c89971f9905d68c680151bb60d940ae853320a501960dd840703c6252406d806481d70a2c0bd82690f2e10dc13640b58d3e03ac05a41638d92061a05ac4b307f602d20a8c0db004e019a0a4cddb1ce637f2075c4b302ae46c412c8e20802b05d40628365002a42fc0ba801301d6376c14640eb82ea435425289a707320fa406282de805343540c5855521b500560ba84a5134e435422f80c5002600a4154814902ea031486a818d094a269c296845f054a00a40a8843101d600542be80130b8a13ec2bd80df02020fa40b18577249d05260ba81510a5a00a425289a721aa117c21880eb054a0e64062818d002a) (ReplayFast.packedGroup 6 0x136a058c0ab00561aac38680211d4a3ab402d8ea700960e040d180c71d561e0438384630dc2096c25b8115022203ac09882a307ae3a7c1378c74804302ac1b480b1018e00840a8811e81d705441b480c7023d0086025870d045e02ac01583890162068c1c0805b00421ee426d803f034204e2058c04b0e1a02ac02d80eb045e0e241c584b7024a02ac015870d009602641c0805b00421ee405886a509b6252401f82470342076412040eb8056054407581250252098c29680b0824b3d4c2c98f5481d7002477c40ab80960e0402d8023066a02ac386815101d63e6c12f8ea281d712a415b40ab866a012c02d84db03c617740778f891d3e164c7c2404b8d56049402d807f026a074c055833501d60b5c142804b1292136a09ac1b30269012e02581830c8904d609a819c81d703ac341859d0b8e1f72092c12500fd04e68ae80b081f70a140d681af23b60b6c04383b7069a03ec2f185810422100c26282dc824b02ac00981251efe12a47b9412582a20cd425d82b68163174c7d540ab80b61aac309836722a204940e9833501de04e40f3913f0d5618fc0c58755048e02c435b815105d61c1c0554139866a016c355861306ce4544092819f04b604e40a8894923fa17f209cc2eb0a9a02ae0558eaa826b066c18d821103ba061a092c1b304ba1414150831b044101fe19a8ea101de00247c081511df901e60048efe80b7043c102819b00b601fc19a81e309b5016e0d981a100fe45140e1805b00f20cd4308818b222216d41138677026a00cc0928340826b04d467785f91f2e09bc7c641359f263e147a98fa504de0262092c079222208143548277033d01fe02d807900fd043e8a280fb038101fe19a80ad09464514142870d032608140cf823304ee0c7c34786a90f8e129421183db134d016e308805b23b60a1492483b9035e0a2c0c981c90142081416c910e80b71c34308805b21c2004c03c810f00fe067c08b86a904ee110208bc3dd021f0cd426d40eb8aa60e4a03fc03f03c62524308805b066a0814245846d12a216d42008549109901e60158079165a3dca03cc079040201e43188227021e1c3419a85fd04ce3e347c284d9038e3d3203cc0eb005601fc03c870d066a04940778f8c81d71844386830d21c202944a980fb00e2061c12a811701d504960928e9f03ea3a92092c22f194501fe03c83350e1a0d941d6807f1efa3dd40a98e9c80ff008c03c8335228a47cc1138365075a054438686470e5a01fc055812480ff054403f82ea82530024780407f898e466426c81c31d3101e601183350e1a191c7c88f711f2601e41b291f30252089c26c81c71e9d008e3098135004645441b2833500f1008e19a81351f22008c7c081511dfa0024750402386d6051403c812d191e01fc1238023044d04d60a4813502c604e407781b1007e00347814139828a087a03fc69f0ede04f40d88c8f069204ec09c807e828b1234247814482c73e7c0b18f99073602647a88173036203ba0b9c18703a2065414c81ca82c704b4077413582e604d47c18f9f0e1a05447cc8593089e3a8c0b18f50826b04d47c6815106723d5c10b8eab02c706c40b1421782a202aa09ac70d098e04d47c284f1044e46645cf8e9f04b600d209ac13502e73e6c7d48173132e3e220b9c1f50e1a3e8a0a4c61322a20d943868335029203bc7c4414986ca0f5c10a81731d3e08bc0a4417386ca0f5c10a826f0293107447141458256089a090c2171ec2358c11a8f5d047218647ad823d1eda04841138173091e3d7c10f8f6b1bca09ac26084b91ece47e42c88288824308f47b682390256123410b8f6102420a1c0a24121829208e411a813d0242136a0a4c2491ebe08d40a48f5c849308f47b68631047108f610b8f61046a0dcc7ae4239846a3d747b2821722823d8211ac217231a3d820b9c05900163a6a0a4cf63042e3d840a48173044d052610b8f61029200347b283dd1ded08c60158ddb00ee3dfa117c39d074a3e120ddc02b00ad05464a4803f059e101c0f181510375089e6ed8f7a844308443498606842f3d6c01585d31ed9083622e8fc680f33a840058f808057004c015820d165a3dc2015c079041a00ac6a383350a5a3e240058ea6805700ac71a8d471f1201e606292548057083438686a7041a351c71a802b02ba3e8a015c0130bd61c3c6cf841d01de01e40d8802a841b031400b80131ebe1a9c6a3823d1ecd08068ed83b9076e0a140d7828b032602843cd820503921f1a0e1c6cb038606fa0e3c6cb037e0d3c0e1c1930d0906fe87086cb00e209c40df41c18326061a0dfc6cb091606720dec41b1edd06d60d68186834b08142828464822f06bc08b409f8366027a0cac15f04ea03ea0c9c48b01f643ea09cc139006902968a280fb0315027e04f87b7014906468768627201906362f3834706360c841918155011e1a0438187210ba90576062823c809f3c6c81b804f207d051626e831912e904f60a2813c82ab0c6c1804121a4ca04140ba818b037e04820a5c105037a083209ec0fb0a7604f20a2c1c104a104a67cb815d1f2904962ed8eac823700dc1ad410782360c3a031c063053903d63ab86ba81e70c5402340b19f0a3e2c8928f8c80f33d542678fa880ef0b142a181070e25017610484370f4619ca023c071020a06f2011c2b90d71005e00b8023018a0da46ed8047217e)))) (q (q (ReplayFast.packedGroup 6 0x122a056c4af04a6029a03cc5c50046476c1db807d017212bc03c91c500120fa40848f4480fb0a140d68335005e039c03f830b095e029c12980b30915012e01780e700f9008e0118ddb20ad008e19a870d005e02b42168023009640cc83f82650986088a025c70d1bb60a14827905503420eac8ae4023866a02b401780e70e1a012c2e7887b2256008c05782592222039436886d505f20a4c34f81e30ef502be89b851b072902b601780e700fa0a140d091db07321c346ed904f20ae457482a408b9dca3bac777808b1dd9007e0c1819d003e066a017c0c3005d02ae7a080091dd500be6ed802f1f821444228407d866a01f40ab8525029d00ae118802a814f149c8e240a188961c340e991db000a0eb404380ab08060acc05080a70f4203ea055d1db010e00141d691c502ce0bdc0f085e30b81029e15981db01f6023e13b8700805f0004017808e813b16fc010408fa31a376c7e2408d802e3eb2045d1db05fe0a12041cfc500263f0a03bc3391d5d01ce7f585111fcd01be351827701a901b6824904b22ba410a035c345063a020a030d06300ee41b2023c04721aa0fa43898ff6808f011c6a38ff0808f004c6638fe88087005c7f4404187fe0104030403b8b9e15cc112402d9a7644d2012c0cd024100766ed8ff2800742fc388801706d20cd41b385e5003a04a401284f902b6000c090802d025e0c8401d82150b4a011a01dc3670bca23c433a8110805b005c1b48335000604841b3801d004a056c27c8073029a230a001c367003a0da419a8017004a056c27c81290bce17940168323062a023c00185970235000e1b3801d06d20cd400b802502b613e403980af025202b446a802d0642230c07488a90412023c19e83150646000c21c83af08ae0aac06b854b014d00b60578129015a01a41b3801d06d20cd400b802502b613e4001803b001e433404688cb02ca01bc323811f0bae10e2012c01d004a010c01280af025202b400e85e706ce000c1048323031a023c38181c5067a03247ec402582520da419a8017003a17942f3836702420094079832302aa0c6c38185210656146417284670ea608dc2ce88df0b3e23ca012c01706d20cd4090812906ce00943cf8795042a044404e86ad11e5009619a801702520094090801d00e60d9c016811101560e3408b402d802e0cd4090801d00e617942f383670cea19bc22d843b05b21c0c0a6808a804b0da42f385e5004a1e7c33a802d0b3a165c38188cd062608da012c12106ce0854012402d82420d9c2f2802d042a011e2d1843a805b0d9c2f28675004b0444464401d8252009400b8335001e0bf4023802d06420c7419291b50242039c1b483670bca241408081f30cea13fc28c811111ea23dc46988a70db60072016c02506d200141b3812500d600b400b8335004a011c03681e8814f0da41b285e70bca1d4c11b88df11f223b4472836d071d01b6090834506ce17940b783130cea044409c82bf11b901ae0128047120a0602016c01706d20cd40128047024200142f383670bca00b408a831b063e0c4c03682150cde116c21d8597046e2334462806b112901b61b385e50cea029a016c02500da049c28b802c80db241400b8369066a04842f383670bca0f64279859500da08dc07982d9014f0444464889100d62302036c8f3118a01b444a4047800a02bc0b080ad022a03ac28d810c804b000c05380af004a02d408280470162062a012c0a7015e000c012808d02c204a2012c0a7011e02bc19a802501ee02b40f440f7866a052a047c0af0006433404783210251029e00b833506ce048407b80a7042a083c08880ab1192045c0b881f72059029e08580a70253041487d8046814f179c2f282790f3e1c0c053867482170cd41058047064204a207bc5e70bca03dc3c9810b01e604c43a9410b81ee1e4c1b385e5026a0b3433a817d021610ec17682d9027e011a07bc017066a04842f285e706ce085410780f7022204ec4648529022e1c3c0ac81c502ea09e43ca81d503d103ce19a820b01e504c62948335026204ec09a820b0642011a09dc01702420d9c0c841318a520cd400b812106ce04c409a819082730d9c7f4841f1fe207dc464413586ce17943c982cd0cea165c21d4131866a082c023812984f207a2092c31f024a045409383d8824b0c9418f810c814f0d9c2778a8b041a10ea045c5e702da0da41b385e504fa0c7c189866f08b610ec2cb83d1118901be1b4836709f2056c44988d50432029c183847b0f9100961b380030642009404585a500de06e421d411f815e0da419a85e706ce000c2f290cd011a0cf42d284f5008605ac24a854b02b6046e3a986ad11f5045e0fb900c8223107c212900c81ef083c1b3821502420d9415380f7119103ae1b4800506ce000c04781150b3a13ca04ec3690139010e1b485e706ce000c0578043011a02b40b582f4818f0fc480a40b185e2046a056c00306360c7404640ab86d20d9c10a8297119102167fd90070736404a015c02b1f4d01fe214814f226e12f202dc1b1081645b2025c7dd1b960212011c49318ce0e52010c04b0042008c03f4021804206ec113404b8042089c08b86310159008e010822707ba016c010822700960e0401180ad09b5012e010917d044d008619a80ab0056012c02d80211d4e3ab474e82c101623a640e78eab04861a9412389490352) (q (ReplayFast.packedGroup 6 0x11c00d90e1009201141aa812303d901160248047008a017c00d819f033606fc1298369000e005401c85df00fe01f407f847d1932029c2e4803680bf006c023836900be001a024c049008e0da4003801b05ba017e10380388093011c00d801508ca1b2c2b28ddb01d60132023c01b21c2005401282950136011c19a823f0a9e17242cb859913b203c43394047803606fc0ef825302860bea022c015004a0a5400d80130b2a01142a7809b023a15c40df81df04a60bea022c013023a0da400384770b2a006c2a780390ae21b7408180868087006c00a81a506f900f600d819f002a178c2bf85030a5500ae00d80151fa610f4339845901a5009602b801b807a005c012801b1bb6005412e8fef1fe2011c1698fe6804b00940218ddb002e0114786800d0055011600d81c5002e376c1b4809d0242011c00b803d1bb63ae402481771fcd00ae0238fe6804b062412c8043030e07440c4829b0d0a376c00b801500920da4015827f05060d248ec802503c900ae00d80430312376c00b80151fde012400e818703a2091c1b486a503523f9c0068f0d008a044c307848d01ea476404e802a80871c3400d403d80361c3402140378126025401b80748037005400d8013007a376c822403d8026006c01e8ddb208d010e6ed8042807b004c00d803d00be376c821405f9bb619e42188013209238d4826875702661114051403d8036004c6ed803d2086004c8238015208a19e41b4809d01aa07dc3dc8654807b376c00d8015002641148188f1d208e017c821403b801a3cea00dc0150076018400d80650d421a94353803d0282018203cc01524720312032c01b00c200ec0d48078807b01947b782271f0e3e3c01e8f8c80f3376c00a8f6f206e0e1481a406583ee109c0f7401b80f2019400d8041002a004c057833521aa00a42528253056a16b44d3856701620e0a03cce350037018401d801506d2027400d9037206a3c6c0eb881b0741006e01d806500c20afc1b4809d002a01e4414800900363b7203ccf31048a164c12d80351d190196030803b002a005c03280791ffa3ffc8fc859301ba0ac203ccddb002e011a032c017007601840908427002a0e241cc83a724363ffa030c0651bb6005471a806080cb00ec032403d8eae0b0403c403b807a00ec0068ddb05a63c92024c0171fe100f601d84e51a8608c201dc017002a00ec82d8b2d203d00ee1338017002a1644812403380f644d200ac049002600cc00a8043002e174c8084015802600ec0198049209a00540d381d1036e07e201dc0490066004c2bb8da28067376c0248017007a01cc0198ff5002a3f9c1b4803b0242027c75c839d001a026478680cd011900ee01d86a10092005c01e807300663fd400a8fe70176107c8768c7d22c63fc43878529096e0fa47f6834b0acd027e00182611e1900ee00b803d002a3f9c06f800d007500ce00b803d006603847f8403d866a03bc00a809f2072012405f825d04b600f4070c6a502b900f60d99039207a086c37187050336181c0f3803c817f005481a8015013e40e419a85931d8d027e00a8049002618441df8033066a40ec81e8ec7013e40d411482630e0e45747e085f5034206fc33b81e1030900ee054803b1e19005605f8335002902fe02480bf0e1a005205fc0bf0026129486a828b134e0ff411d80ac802b0054070804681ef172418140e180920382079c0cf228a122c0ba40f1840a110200cc019013103ae0d8907d1be503a625d85e881cb174c79f40e383fa080c038405f83ae017a070c5d300e5037e0058eb881bb000c75d40d7802e3f9a02bcd4700ad010e009804281ab004c7b840d184e209d403840c98b922762062c2311eed030e05486a721da150c039403b80060482000c001007502f600080f080c7000403140b580020892059c001035502c60008256815f000489d409180020242056c00106a502ae0008374814f00040bc401180020042052c0010d5d01ee000807a8143000489e409d800242fa001c0010005023e00080e0810f000406f407f8002037203ec00101c5001e000800680f31e0439b406f868e01ba035c34700d501ce6ed8ff680830004634402f80021fea011c2130315001604e80a48003376c00b800500823fb401180732086476c000802f01ce0a140d7807f010e0cd41dc81ad192a47a425b84cb0be61234887905f0882101405e808e80e700bc00083390045010601780010e1a008c8ee83390085008e00280010a2211ac81a80170e1a01ca002c00500021444011910d2061008e017800107020014235801700e60cb419a81fa800b4634000c0c51bb6000400b8fea80031c3493c8023060a0b546ed802f01ce01e48a2807f000201f4002905522ba415c02089a72152062c0e889c1066a3b2c0cf83c50115010603c8335005e039c8a2807f00461c3489b8041238a029c22f801f04a6041c1ed8187036a03f42458517033e0c8c380404180f20cd4765800100460ddc068837b0082022e0048f1e80ff0fec2e1407d80f20e641d289a7085a323c06c885680f30cd4077804b965a40ca011cddb066a008c07790328047008c2258285035e1c34025872b035a06848ed83b7066a0e0401780e700fa028404580790566076c19f870104ee03f417182530156062c00481d11e8616147a24079850a0cd401780e7004601fc03c80ad0b7e) (ReplayFast.packedGroup 5 0xae00883730e5a005c3568713058a178416481a716960fa406387390c9e07443aa85b1202d0076095801c80530044014802d1e7200ac79e853f231a43e4796402b805200b478e80e5002200a4016802b043a3ce2016c031001a00b400b92668063004400b9007005b0cd400480111dca00348c68ed8805700440159097005a463483b402d805600a401d402b9bb600a478e81d70056069c826402b802e3fa4015870d208500ae0148f1d01da48c4823402980220c14014800f0056376c822802d03f100a60158ddb005241142fd8ec8805b01040a8402ba31a45ba014c0170ee1009e0148027002e00ac0168ff5231a07d406b402d802e3fa4015c02b066a3b22015c027066a42dc76a4029804e00a40158355025a417420c90428057009c8c680170052009c7f48ff51fce3fb42f781c523620072014c0171d721c3476640278022005c765801100063fac82b90411e3e06c41aa812d20a6413c20e8b4b20b200348198189048e009c1f483f7238a4144246837122ca4152013c01106aa47e48294025807202ba011c2530035007e8ed83b7045a0a142df85130566022424580b7028e02d200dc5df01410056067828501f2122c05c806b002a13b413a90ea802b010414291db004e08b40179145066a004c00f8015016a457c033401581b6014c8e24013831601440504011802e376c00880150242004c0618fe8802b005c6ed801b1c6a004400d8431003a139400a8073004647141f48f0d00623fba011c4a50037004400a8fef0022006c02b801d09ca008c78781d7067648c403940238022003478640118046009413982770022006c014805b04a605fa014c0230022006c2de86a5004a09cc13b8033014a438403840258046006c2de801100ae1a9401a8025036606bc0d6834100e200cc0524025803600440cc820503fe1102008c01b004a081c6f98ddb009a009400d8e51036600a401180570d4a018c10386dd0022326404886f9005500a6011801b002a18543c98410804b006c6a38ddb002a00a402780251bb6003477c80230d4a02a2014c52d0045009600a8ddb0026411478e82bb00263c740048ec880471c3400d8d47066a006c01681bf004a008c1298028804b006c06781be8047009400d802d037e1a140d08023096e004c074822b071601b2011c045240a159c0168285007a065c8c980d9004500f62f1801b21c2005401e80c9008500b6022801b002a004c01682070d9a0b7423285e3240a484c07b851513b2017427d402d804a00546ed80450026011c826904b2092411482187070eae1adc35a8247091a159c047851b0059011e6ed801300f208ac07781bc808b))) (q (ReplayFast.packedGroup 4 0x61b2800b013a057c0738281063a0d241a28dad04b603ac0f2818b030e091c1e6800f005207c400680370866046404080ab0001003e07382410031002e005870d002a002c01c802e80170cd40058029001e09ec13a80f30026265c0b4400f801600a4007827701e60066009807700120ce478340138022022c765400f8022002c014825b02f63b2c82b8fc5099e0062005d145137e091c64780af004a04dc13a80128007000c133800a801b173c43d80ac8017000c006870d0022006c6ed801d206a40ec007800b192a47a401084b703d6033c059400fa06e003c78d805501da40fc9189038804330cc23f8c95082649b4014401ba22207446ed9037003a07340e581e70036025c81e8509071d006e8d881b1225609648888ddb003a3f0400d80a100a200bc23f8028803b0044025400f903640da006c00d0022063a006c0030e1a000c6ed8335001a0f74026400d801614fc08783e708ea01bc2df8413096e40fc01080cb221e1f3a005d03d0a7e0f9c23a8413096e131c8878028800f003c02c81b1000e009c01f80388007000c00b83908007005c01580730016000c29f847321f2123400e400b8006005c8a08ddb1fdd000e0058011002e3af402c8011002e002c75e8003001a3c42001c0110052005c00181210836350c04285b32029) (q (ReplayFast.packedGroup 3 0x4514000819f03ce0014071400780222cb40038029247237f2003c70d002a0092002c1cb04a634fa000c365001602740af800104f61b3407e83350046001c005800100d2096c8fe8004800f0d94005809d000209ec19a8019003e00a2000c001000e00a40048ddb005244340414009a3b6002c19a8285032e1b341b2809d085e030442a83b9023210cc0688253028e02dc03e400780160d9404e83810c3a009c0048011203100061b2825b0002003464791fd000d00360068365001602740af80e705020d1412d80bd048e0904014833900250036000800b02be039c140831d1b5a0cd48ed828503e20ee401b828b0231) (ReplayFast.packedGroup 0 0x1918d0022005c0019277000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40290 : (runProg 6 (evenMask 217) (s40290,get4 s40290 0) p40290).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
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
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [63] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  intro h3 h9 h13 h21 h37 h50 h51 h53 h57 h66 h67 h74 h77 h82 h85 h89 h101 h114 h115
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u21 (R u13 (R u1 Z211 1) 13) 21)
  have u10 := (R u74 Z459 74)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u202 := (R u177 Z3773 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u201 := (R u202 Z3326 202)
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have u129 := (R Z3325 u201 201)
  have u2 := (R (R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33) u129 129)
  have good : Claims4 f s40290 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z3536,Z7593,(R u65 Z28 65)⟩,⟨Z1184,Z5049,Z1184,Z1184⟩,⟨Z1966,Z5686,Z1966,Z1966⟩,⟨Z2673,(R Z6520 u89 89),Z2673,Z2673⟩⟩,⟨⟨Z335,Z3884,Z7752,Z335⟩,⟨(R Z1409 u89 89),Z5191,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2122,Z5800,Z2122,Z2122⟩,⟨Z2853,Z6710,Z2853,Z2853⟩⟩,⟨⟨Z545,Z4720,Z545,Z545⟩,⟨(R u32 Z1574 32),Z5304,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2243 48),Z5966,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3050 u115 115),Z6895,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4904,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1765,Z5528,Z1765,Z1765⟩,⟨(R u48 Z2402 48),Z6146,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3222,Z7128,Z3222,Z3222⟩⟩⟩,⟨⟨⟨Z161,Z3654,Z7619,Z161⟩,⟨(R u32 Z1216 32),Z5066,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u37 Z1991 37),Z5715,(R u37 Z1991 37),(R u37 Z1991 37)⟩,⟨Z2754,Z6554,Z2754,Z2754⟩⟩,⟨⟨Z360,Z4068,Z7819,Z360⟩,⟨(R u96 Z1446 96),Z5223,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u74 Z2169 74),Z5830,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R u113 Z2927 113),Z6739,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z591 u10 10),Z4761,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1606 96),Z5368,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2281 112),Z6018,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3081,(R Z6986 u89 89),Z3081,Z3081⟩⟩,⟨⟨Z989,Z4930,Z989,Z989⟩,⟨Z1826,Z5558,Z1826,Z1826⟩,⟨(R u112 Z2434 112),(R Z6250 u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3256,Z7157,Z3256,Z3256⟩⟩⟩,⟨⟨⟨Z262,Z3758,(R Z7698 u89 89),Z262⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5110,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2028,Z5744,Z2028,Z2028⟩,⟨(R Z2783 u114 114),Z6600,(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z405,Z4224,Z405,Z405⟩,⟨(R u21 Z1484 21),Z5257,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2200,Z5856,Z2200,Z2200⟩,⟨Z2978,Z6815,Z2978,Z2978⟩⟩,⟨⟨(R Z697 u10 10),Z4783,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1640 32),Z5413,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u13 Z2314 13),Z6068,(R u13 Z2314 13),(R u13 Z2314 13)⟩,⟨Z3138,Z7016,Z3138,Z3138⟩⟩,⟨⟨(R u82 Z1029 82),Z4969,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1851,Z5588,Z1851,Z1851⟩,⟨(R u48 Z2469 48),Z6290,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3333,(R Z7343 u89 89),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3860,(R Z7722 u89 89),(R Z295 u66 66)⟩,⟨Z1374,Z5147,Z1374,Z1374⟩,⟨(R u112 Z2070 112),Z5772,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2822,Z6668,Z2822,Z2822⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z4556,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u32 Z1533 32),Z5274,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2227,Z5872,Z2227,Z2227⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),Z6846,(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z767,Z4863,Z767,Z767⟩,⟨(R u96 Z1657 96),Z5476,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2360 48),Z6108,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3175,Z7100,Z3175,Z3175⟩⟩,⟨⟨(R u82 Z1139 82),Z5019,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R (R (R u37 (R Z1892 u33 33) 37) u53 53) u165 165),Z5637,(R (R (R u37 (R Z1892 u33 33) 37) u53 53) u165 165),(R (R (R u37 (R Z1892 u33 33) 37) u53 53) u165 165)⟩,⟨(R u112 Z2487 112),Z6436,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3452,Z7393,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z3564,Z7599,(R u2 (R u1 Z36 1) 2)⟩,⟨Z1194,Z5054,Z1194,Z1194⟩,⟨Z1970,Z5696,Z1970,Z1970⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z6532 u89 89),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩⟩,⟨⟨Z342,Z3980,Z7760,Z342⟩,⟨Z1413,Z5197,Z1413,Z1413⟩,⟨Z2134,Z5807,Z2134,Z2134⟩,⟨Z2865,Z6718,Z2865,Z2865⟩⟩,⟨⟨Z554,Z4733,Z554,Z554⟩,⟨(R u32 Z1578 32),Z5308,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2253 48),Z5990,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3055,Z6922,Z3055,Z3055⟩⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z4912,(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z5537,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2406 48),Z6152,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3232,Z7133,Z3232,Z3232⟩⟩⟩,⟨⟨⟨Z187,Z3672,Z7625,Z187⟩,⟨(R u96 Z1229 96),Z5070,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1997,Z5722,Z1997,Z1997⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),Z6568,(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z377,Z4100,Z377,Z377⟩,⟨(R u96 Z1456 96),Z5230,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u74 Z2177 74),Z5834,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R Z2942 u89 89),Z6745,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨(R u74 Z606 74),Z4769,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1627 32),Z5374,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2295,Z6026,Z2295,Z2295⟩,⟨Z3103,(R Z6990 u89 89),Z3103,Z3103⟩⟩,⟨⟨Z1014,Z4934,Z1014,Z1014⟩,⟨Z1832,Z5563,Z1832,Z1832⟩,⟨(R u48 Z2456 48),Z6260,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3261,Z7168,Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z267,Z3762,(R Z7702 u89 89),Z267⟩,⟨(R (R Z1328 u10 10) u18 18),Z5127,(R (R Z1328 u10 10) u18 18),(R (R Z1328 u10 10) u18 18)⟩,⟨(R u48 Z2039 48),Z5749,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2795,Z6637,Z2795,Z2795⟩⟩,⟨⟨(R u74 Z486 74),Z4392,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5261,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2204,Z5860,Z2204,Z2204⟩,⟨Z2988,(R Z6830 u89 89),Z2988,Z2988⟩⟩,⟨⟨(R Z721 u77 77),Z4812,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1645 96),Z5417,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R Z2342 u101 101),Z6076,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3152,Z7055,Z3152,Z3152⟩⟩,⟨⟨(R u21 Z1044 21),Z4981,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1856,Z5608,Z1856,Z1856⟩,⟨(R u112 Z2474 112),Z6409,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3392,(R Z7348 u89 89),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z300,Z3864,(R Z7727 u89 89),Z300⟩,⟨Z1379,Z5161,Z1379,Z1379⟩,⟨(R u112 Z2076 112),Z5776,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2829,Z6676,Z2829,Z2829⟩⟩,⟨⟨Z518,Z4584,Z518,Z518⟩,⟨(R u96 Z1547 96),Z5282,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2231,Z5930,Z2231,Z2231⟩,⟨Z3026,Z6853,Z3026,Z3026⟩⟩,⟨⟨(R Z772 u77 77),Z4879,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5480,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2364 48),(R Z6126 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3181,Z7104,Z3181,Z3181⟩⟩,⟨⟨(R u21 Z1149 21),Z5027,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1924,Z5645,Z1924,Z1924⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),Z6448,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115)⟩,⟨Z3460,(R Z7579 u89 89),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 Z152 2),Z3614,Z7604,(R u2 Z152 2)⟩,⟨(R Z1198 u85 85),Z5058,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z1976,Z5702,Z1976,Z1976⟩,⟨(R u113 Z2708 113),Z6536,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z349 u67 67),Z4020,Z7764,(R Z349 u67 67)⟩,⟨(R u32 Z1425 32),Z5205,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2158 u10 10),Z5811,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z2870,Z6725,Z2870,Z2870⟩⟩,⟨⟨(R Z562 u67 67),Z4739,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1582 32),Z5312,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2260 48),Z6002,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3066,Z6964,Z3066,Z3066⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z4922,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R Z1812 u115 115),Z5543,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2410 48),Z6158,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3236,Z7138,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3683,(R Z7688 u89 89),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1238 96),Z5083,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2020,Z5728,Z2020,Z2020⟩,⟨Z2769,Z6582,Z2769,Z2769⟩⟩,⟨⟨Z382,Z4148,Z382,Z382⟩,⟨(R u21 Z1471 21),Z5236,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u74 Z2181 74),Z5841,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z2962,Z6769,Z2962,Z2962⟩⟩,⟨⟨(R u13 Z628 13),Z4774,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨(R u32 Z1631 32),Z5389,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u13 Z2305 13),Z6037,(R u13 Z2305 13),(R u13 Z2305 13)⟩,⟨Z3109,Z6995,Z3109,Z3109⟩⟩,⟨⟨(R u82 Z1018 82),Z4940,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1840,Z5579,Z1840,Z1840⟩,⟨(R u48 Z2461 48),Z6274,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7323,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z281,Z3827,(R Z7713 u89 89),Z281⟩,⟨(R u82 Z1348 82),Z5139,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u48 Z2047 48),Z5757,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),Z6644,(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R u74 Z492 74),Z4468,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5265,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨Z2211,Z5864,Z2211,Z2211⟩,⟨(R Z2996 u114 114),(R Z6835 u89 89),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R u13 Z737 13),Z4823,(R u13 Z737 13),(R u13 Z737 13)⟩,⟨(R u96 Z1649 96),Z5430,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2346 u77 77) u101 101),Z6088,(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨Z3156,Z7061,Z3156,Z3156⟩⟩,⟨⟨Z1095,Z4986,Z1095,Z1095⟩,⟨Z1860,Z5616,Z1860,Z1860⟩,⟨(R u112 Z2478 112),Z6414,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3397,Z7353,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z320,Z3876,(R Z7732 u89 89),Z320⟩,⟨Z1394,Z5173,Z1394,Z1394⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z5785,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R Z2836 u115 115),Z6688,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z4628,(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1557 96),Z5288,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2235,Z5943,Z2235,Z2235⟩,⟨Z3032,Z6866,Z3032,Z3032⟩⟩,⟨⟨Z777,Z4896,Z777,Z777⟩,⟨(R u2 Z1727 2),Z5499,(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨(R u112 Z2378 112),Z6133,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3190,(R Z7119 u89 89),Z3190,Z3190⟩⟩,⟨⟨(R u21 Z1161 21),Z5036,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u37 Z1930 37),Z5652,(R u37 Z1930 37),(R u37 Z1930 37)⟩,⟨Z2647,(R Z6505 u89 89),Z2647,Z2647⟩,⟨Z3510,(R Z7584 u89 89),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 Z156 2),Z3618,Z7615,(R u2 Z156 2)⟩,⟨(R u32 Z1209 32),Z5062,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u37 Z1981 37),Z5707,(R u37 Z1981 37),(R u37 Z1981 37)⟩,⟨Z2734,Z6544,Z2734,Z2734⟩⟩,⟨⟨Z354,Z4048,Z7778,Z354⟩,⟨(R u32 Z1432 32),Z5217,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2164,Z5815,Z2164,Z2164⟩,⟨Z2891,Z6732,Z2891,Z2891⟩⟩,⟨⟨Z574,Z4754,Z574,Z574⟩,⟨(R u96 Z1602 96),Z5337,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2274 112),Z6010,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3075,Z6970,Z3075,Z3075⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4926,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1818,Z5551,Z1818,Z1818⟩,⟨(R u112 Z2430 112),Z6166,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3252,Z7152,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R (R (R Z244 u77 77) u85 85) u101 101),Z3710,(R Z7693 u89 89),(R (R (R Z244 u77 77) u85 85) u101 101)⟩,⟨(R u96 Z1245 96),Z5100,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2024 u101 101),Z5738,(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨Z2776,Z6587,Z2776,Z2776⟩⟩,⟨⟨Z391,Z4184,Z391,Z391⟩,⟨(R u21 (R u13 Z1480 13) 21),Z5247,(R u21 (R u13 Z1480 13) 21),(R u21 (R u13 Z1480 13) 21)⟩,⟨Z2191,Z5849,Z2191,Z2191⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R Z6807 u89 89),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R (R u13 (R (R Z644 u5 5) u9 9) 13) u141 141),Z4779,(R (R u13 (R (R Z644 u5 5) u9 9) 13) u141 141),(R (R u13 (R (R Z644 u5 5) u9 9) 13) u141 141)⟩,⟨(R u32 Z1636 32),Z5404,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u37 (R u13 Z2310 13) 37),(R Z6058 u89 89),(R u37 (R u13 Z2310 13) 37),(R u37 (R u13 Z2310 13) 37)⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),Z7002,(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z1023,Z4965,Z1023,Z1023⟩,⟨Z1846,Z5583,Z1846,Z1846⟩,⟨(R u48 Z2465 48),Z6282,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7328,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z288,Z3831,(R Z7717 u89 89),Z288⟩,⟨(R u82 (R u74 Z1353 74) 82),Z5143,(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨(R u112 Z2061 112),Z5764,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2815,Z6656,Z2815,Z2815⟩⟩,⟨⟨(R u74 Z501 74),Z4512,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1523 32),Z5269,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2219,Z5868,Z2219,Z2219⟩,⟨Z3005,Z6839,Z3005,Z3005⟩⟩,⟨⟨Z741,Z4850,Z741,Z741⟩,⟨(R u96 Z1653 96),Z5459,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2350 48),Z6098,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3164,Z7067,Z3164,Z3164⟩⟩,⟨⟨(R Z1121 u18 18),Z5004,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨Z1868,Z5623,Z1868,Z1868⟩,⟨(R u112 Z2482 112),Z6429,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3434,Z7366,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z328,Z3880,Z7737,Z328⟩,⟨Z1405,Z5184,Z1405,Z1405⟩,⟨Z2112,Z5792,Z2112,Z2112⟩,⟨Z2841,Z6698,Z2841,Z2841⟩⟩,⟨⟨Z539,Z4656,Z539,Z539⟩,⟨(R u96 Z1561 96),Z5297,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2239,Z5954,Z2239,Z2239⟩,⟨Z3044,(R Z6890 u89 89),Z3044,Z3044⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4900,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1759 u114 114),Z5506,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2388 112),Z6142,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3207,(R Z7124 u89 89),Z3207,Z3207⟩⟩,⟨⟨Z1167,Z5042,Z1167,Z1167⟩,⟨Z1943,Z5662,Z1943,Z1943⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R Z6512 u89 89),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,⟨Z3528,Z7588,Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3540,Z7595,(R u65 Z30 65)⟩,⟨Z1191,Z5050,Z1191,Z1191⟩,⟨Z1967,Z5692,Z1967,Z1967⟩,⟨Z2674,(R Z6524 u89 89),Z2674,Z2674⟩⟩,⟨⟨Z336,Z3885,Z7753,Z336⟩,⟨(R Z1410 u89 89),Z5192,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2130,Z5801,Z2130,Z2130⟩,⟨Z2861,Z6712,Z2861,Z2861⟩⟩,⟨⟨Z548,Z4724,Z548,Z548⟩,⟨(R u32 Z1575 32),Z5305,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2247 48),Z5968,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3051 u115 115),Z6899,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R u82 Z920 82),Z4906,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1770,Z5529,Z1770,Z1770⟩,⟨(R u48 Z2403 48),Z6148,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3223,Z7130,Z3223,Z3223⟩⟩⟩,⟨⟨⟨Z184,Z3656,Z7620,Z184⟩,⟨(R u32 Z1218 32),Z5067,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u37 Z1992 37),Z5716,(R u37 Z1992 37),(R u37 Z1992 37)⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),Z6556,(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z365,Z4080,Z7821,Z365⟩,⟨(R u96 Z1450 96),Z5224,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2170,Z5831,Z2170,Z2170⟩,⟨(R u113 Z2930 113),Z6741,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u74 Z593 74),Z4762,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1607 96),Z5371,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2285 112),Z6020,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3099,(R Z6987 u89 89),Z3099,Z3099⟩⟩,⟨⟨Z999,Z4931,Z999,Z999⟩,⟨Z1827,Z5560,Z1827,Z1827⟩,⟨(R u112 Z2435 112),(R Z6252 u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3257,Z7159,Z3257,Z3257⟩⟩⟩,⟨⟨⟨Z263,Z3759,(R Z7699 u89 89),Z263⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5111,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R Z2029 u101 101),Z5745,(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨(R Z2785 u114 114),Z6630,(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4232,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u13 Z1485 13),Z5258,(R u13 Z1485 13),(R u13 Z1485 13)⟩,⟨Z2201,Z5857,Z2201,Z2201⟩,⟨Z2982,Z6816,Z2982,Z2982⟩⟩,⟨⟨(R u74 Z714 74),Z4785,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1642 32),Z5414,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u37 (R u13 Z2315 13) 37),Z6073,(R u37 (R u13 Z2315 13) 37),(R u37 (R u13 Z2315 13) 37)⟩,⟨Z3145,Z7017,Z3145,Z3145⟩⟩,⟨⟨(R u82 Z1030 82),Z4971,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z1852,Z5589,Z1852,Z1852⟩,⟨(R u48 Z2471 48),Z6292,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3335,(R Z7344 u89 89),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3861,(R Z7723 u89 89),(R Z296 u66 66)⟩,⟨Z1375,Z5152,Z1375,Z1375⟩,⟨(R u112 Z2071 112),Z5773,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2823,Z6670,Z2823,Z2823⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4560,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u32 Z1534 32),Z5275,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2228,Z5879,Z2228,Z2228⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),Z6847,(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z768,Z4867,Z768,Z768⟩,⟨(R u96 Z1658 96),Z5477,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2361 48),Z6117,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3176,Z7101,Z3176,Z3176⟩⟩,⟨⟨(R u82 Z1140 82),Z5020,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R (R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53) u165 165),Z5638,(R (R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53) u165 165),(R (R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53) u165 165)⟩,⟨(R u113 Z2515 113),Z6437,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3454,Z7395,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z3566,Z7600,(R u2 (R u1 Z39 1) 2)⟩,⟨(R Z1195 u85 85),Z5055,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z1971 u101 101),Z5697,(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨(R (R Z2678 u114 114) u115 115),Z6533,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩⟩,⟨⟨Z346,Z3984,Z7761,Z346⟩,⟨(R u32 Z1414 32),Z5198,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2135,Z5808,Z2135,Z2135⟩,⟨Z2866,(R Z6720 u89 89),Z2866,Z2866⟩⟩,⟨⟨Z557,Z4734,Z557,Z557⟩,⟨(R u32 Z1579 32),Z5309,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2254 48),Z5992,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3056,Z6930,Z3056,Z3056⟩⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z4913,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z5538,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2407 48),Z6153,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3233,Z7134,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3675,Z7628,(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1232 96),Z5071,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2002,Z5723,Z2002,Z2002⟩,⟨Z2762,Z6576,Z2762,Z2762⟩⟩,⟨⟨Z378,Z4104,Z378,Z378⟩,⟨(R u96 Z1457 96),Z5231,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u74 Z2178 74),Z5836,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z2946,Z6746,Z2946,Z2946⟩⟩,⟨⟨Z616,Z4770,Z616,Z616⟩,⟨(R u32 Z1628 32),Z5376,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u37 Z2300 37),Z6028,(R u37 Z2300 37),(R u37 Z2300 37)⟩,⟨Z3104,(R Z6991 u89 89),Z3104,Z3104⟩⟩,⟨⟨(R Z1015 u18 18),Z4935,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z1834,Z5564,Z1834,Z1834⟩,⟨(R u48 Z2457 48),Z6265,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3262,Z7172,Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z275,Z3763,(R Z7703 u89 89),Z275⟩,⟨(R Z1330 u10 10),Z5133,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u48 Z2041 48),Z5750,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2796,Z6638,Z2796,Z2796⟩⟩,⟨⟨(R u74 Z488 74),Z4400,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R (R Z1515 u77 77) u89 89),Z5262,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨Z2205,Z5861,Z2205,Z2205⟩,⟨Z2991,(R Z6832 u89 89),Z2991,Z2991⟩⟩,⟨⟨Z724,Z4816,Z724,Z724⟩,⟨(R u96 Z1646 96),Z5423,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2343 u77 77) u101 101),Z6080,(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,⟨Z3153,(R Z7057 u89 89),Z3153,Z3153⟩⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z4982,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1857,Z5611,Z1857,Z1857⟩,⟨(R u112 Z2475 112),Z6411,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3393,(R Z7349 u89 89),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z308,Z3873,(R Z7728 u89 89),Z308⟩,⟨Z1380,Z5163,Z1380,Z1380⟩,⟨Z2083,Z5777,Z2083,Z2083⟩,⟨Z2833,Z6680,Z2833,Z2833⟩⟩,⟨⟨Z519,Z4588,Z519,Z519⟩,⟨(R u96 Z1548 96),Z5283,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2232,Z5934,Z2232,Z2232⟩,⟨Z3028,Z6863,Z3028,Z3028⟩⟩,⟨⟨(R Z773 u77 77),Z4880,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1712,Z5484,Z1712,Z1712⟩,⟨(R u112 Z2375 112),Z6129,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3182,Z7105,Z3182,Z3182⟩⟩,⟨⟨(R u21 Z1152 21),Z5028,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 Z1925 37),Z5646,(R u37 Z1925 37),(R u37 Z1925 37)⟩,⟨Z2628,(R Z6494 u89 89),Z2628,Z2628⟩,⟨Z3462,(R Z7581 u89 89),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 Z153 2),Z3615,Z7612,(R u2 Z153 2)⟩,⟨Z1199,Z5059,Z1199,Z1199⟩,⟨Z1977,Z5704,Z1977,Z1977⟩,⟨(R u113 Z2712 113),Z6541,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z351 u67 67),Z4028,Z7768,(R Z351 u67 67)⟩,⟨(R u32 Z1426 32),Z5211,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2159 u10 10),Z5812,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2879,Z6728,Z2879,Z2879⟩⟩,⟨⟨(R Z563 u67 67),Z4740,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1599 96),Z5330,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2261 48),Z6004,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3067,Z6965,Z3067,Z3067⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z4923,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5547,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2411 48),Z6160,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3248,Z7139,Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3684,(R Z7690 u89 89),(R Z192 u67 67)⟩,⟨(R u96 Z1241 96),Z5091,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2021,Z5730,Z2021,Z2021⟩,⟨Z2770,Z6584,Z2770,Z2770⟩⟩,⟨⟨Z383,Z4152,Z383,Z383⟩,⟨(R u13 Z1472 13),Z5237,(R u13 Z1472 13),(R u13 Z1472 13)⟩,⟨(R u74 Z2182 74),Z5842,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z2965,Z6772,Z2965,Z2965⟩⟩,⟨⟨(R u13 Z634 13),Z4775,(R u13 Z634 13),(R u13 Z634 13)⟩,⟨(R u32 Z1632 32),Z5393,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u37 Z2306 37),Z6040,(R u37 Z2306 37),(R u37 Z2306 37)⟩,⟨Z3115,Z6998,Z3115,Z3115⟩⟩,⟨⟨(R u82 Z1019 82),Z4941,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1843,Z5580,Z1843,Z1843⟩,⟨(R u48 Z2462 48),Z6276,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7325,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z282,Z3828,(R Z7714 u89 89),Z282⟩,⟨(R u82 (R u74 Z1350 74) 82),Z5140,(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,⟨(R u48 Z2048 48),Z5758,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),Z6648,(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R u74 Z495 74),Z4484,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u32 Z1520 32),Z5266,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2212,Z5865,Z2212,Z2212⟩,⟨(R Z2997 u114 114),(R Z6836 u89 89),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R u13 Z738 13),Z4824,(R u13 Z738 13),(R u13 Z738 13)⟩,⟨(R u96 Z1650 96),Z5442,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R Z2347 u77 77) u101 101),Z6090,(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨Z3157,Z7062,Z3157,Z3157⟩⟩,⟨⟨(R u21 Z1099 21),Z4990,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1865,Z5618,Z1865,Z1865⟩,⟨(R u112 Z2479 112),Z6416,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3399,Z7355,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z3877,Z7734,(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨Z1395,Z5177,Z1395,Z1395⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z5786,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R Z2838 u115 115),Z6689,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z4632,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1558 96),Z5290,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2236,Z5946,Z2236,Z2236⟩,⟨Z3035,Z6871,Z3035,Z3035⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4897,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u2 Z1730 2),Z5501,(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u112 Z2385 112),Z6134,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3191,(R Z7121 u89 89),Z3191,Z3191⟩⟩,⟨⟨(R u21 Z1162 21),Z5037,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u37 Z1931 37),Z5658,(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨Z2648,(R Z6506 u89 89),Z2648,Z2648⟩,⟨Z3512,(R Z7585 u89 89),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3619,Z7616,Z158⟩,⟨(R u32 Z1210 32),Z5063,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u37 Z1988 37),Z5708,(R u37 Z1988 37),(R u37 Z1988 37)⟩,⟨Z2748,Z6546,Z2748,Z2748⟩⟩,⟨⟨Z356,Z4052,Z7779,Z356⟩,⟨(R u96 Z1440 96),Z5218,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u74 Z2166 74),Z5816,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2892,Z6735,Z2892,Z2892⟩⟩,⟨⟨(R Z586 u10 10),Z4757,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u96 Z1603 96),Z5339,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2275 112),Z6012,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3077,(R Z6982 u89 89),Z3077,Z3077⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4927,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1821,Z5554,Z1821,Z1821⟩,⟨(R u112 Z2431 112),Z6168,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3253,Z7154,Z3253,Z3253⟩⟩⟩,⟨⟨⟨Z247,Z3716,(R Z7694 u89 89),Z247⟩,⟨(R u96 Z1247 96),Z5101,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2025 u101 101),Z5741,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨Z2780,Z6588,Z2780,Z2780⟩⟩,⟨⟨Z392,Z4188,Z392,Z392⟩,⟨(R u21 Z1481 21),Z5248,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2192,Z5851,Z2192,Z2192⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),Z6808,(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z671,Z4780,Z671,Z671⟩,⟨(R u32 Z1637 32),Z5405,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u13 Z2311 13),(R Z6060 u89 89),(R u13 Z2311 13),(R u13 Z2311 13)⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),Z7004,(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z1025,Z4966,Z1025,Z1025⟩,⟨Z1847,Z5584,Z1847,Z1847⟩,⟨(R u48 Z2466 48),Z6284,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7329,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z289,Z3832,(R Z7718 u89 89),Z289⟩,⟨Z1360,Z5144,Z1360,Z1360⟩,⟨(R u112 Z2064 112),Z5765,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2816,Z6658,Z2816,Z2816⟩⟩,⟨⟨(R u74 Z504 74),Z4520,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1530 32),Z5270,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2223,Z5869,Z2223,Z2223⟩,⟨Z3006,Z6841,Z3006,Z3006⟩⟩,⟨⟨Z743,Z4854,Z743,Z743⟩,⟨(R u96 Z1654 96),Z5464,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2351 48),Z6100,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3165,(R Z7096 u89 89),Z3165,Z3165⟩⟩,⟨⟨(R u82 Z1133 82),Z5007,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z1869,Z5624,Z1869,Z1869⟩,⟨(R u112 Z2483 112),Z6431,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3436,Z7377,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z329,Z3881,Z7748,Z329⟩,⟨Z1406,Z5185,Z1406,Z1406⟩,⟨Z2113,Z5793,Z2113,Z2113⟩,⟨Z2846,Z6700,Z2846,Z2846⟩⟩,⟨⟨Z541,Z4676,Z541,Z541⟩,⟨Z1570,Z5298,Z1570,Z1570⟩,⟨Z2240,Z5956,Z2240,Z2240⟩,⟨(R Z3046 u115 115),Z6891,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4901,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1761 u66 66) u114 114),Z5507,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u112 Z2389 112),Z6143,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3208,(R Z7125 u89 89),Z3208,Z3208⟩⟩,⟨⟨Z1173,Z5044,Z1173,Z1173⟩,⟨Z1950,Z5671,Z1950,Z1950⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R Z6516 u89 89),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,⟨Z3530,Z7590,Z3530,Z3530⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3542,Z7596,(R u65 Z32 65)⟩,⟨Z1192,Z5051,Z1192,Z1192⟩,⟨Z1968,Z5694,Z1968,Z1968⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z6526 u89 89),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩⟩,⟨⟨Z340,Z3886,Z7757,Z340⟩,⟨Z1411,Z5195,Z1411,Z1411⟩,⟨Z2131,Z5804,Z2131,Z2131⟩,⟨Z2862,Z6713,Z2862,Z2862⟩⟩,⟨⟨Z550,Z4728,Z550,Z550⟩,⟨(R u32 Z1576 32),Z5306,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2248 48),Z5980,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3052,Z6900,Z3052,Z3052⟩⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z4907,(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z5531,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2404 48),Z6149,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3228,Z7131,Z3228,Z3228⟩⟩⟩,⟨⟨⟨Z185,Z3658,Z7623,Z185⟩,⟨(R u32 Z1219 32),Z5068,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u37 Z1993 37),Z5720,(R u37 Z1993 37),(R u37 Z1993 37)⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),Z6560,(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z372,Z4088,Z7826,Z372⟩,⟨(R u96 Z1451 96),Z5225,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u74 Z2171 74),Z5832,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u113 Z2933 113),Z6742,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u74 Z594 74),Z4763,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u96 Z1608 96),Z5372,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2286 112),Z6022,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3100,(R Z6988 u89 89),Z3100,Z3100⟩⟩,⟨⟨Z1009,Z4932,Z1009,Z1009⟩,⟨Z1828,Z5561,Z1828,Z1828⟩,⟨(R u112 Z2436 112),Z6253,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3258,Z7161,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u2 Z265 2),Z3760,(R Z7700 u89 89),(R u2 Z265 2)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5116,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2032 48),Z5746,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2786 u114 114),Z6632,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4236,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u21 (R u13 Z1486 13) 21),Z5259,(R u21 (R u13 Z1486 13) 21),(R u21 (R u13 Z1486 13) 21)⟩,⟨Z2202,Z5858,Z2202,Z2202⟩,⟨Z2984,Z6817,Z2984,Z2984⟩⟩,⟨⟨(R u74 Z715 74),Z4787,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1643 96),Z5415,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2327,Z6074,Z2327,Z2327⟩,⟨Z3150,Z7018,Z3150,Z3150⟩⟩,⟨⟨(R u82 Z1031 82),Z4974,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z1853,Z5597,Z1853,Z1853⟩,⟨(R u112 Z2472 112),(R Z6406 u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3337,(R Z7346 u89 89),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3862,(R Z7725 u89 89),(R Z298 u66 66)⟩,⟨Z1376,Z5156,Z1376,Z1376⟩,⟨(R u112 Z2073 112),Z5774,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2827,Z6672,Z2827,Z2827⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4572,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u32 Z1535 32),Z5280,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2229,Z5883,Z2229,Z2229⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z6849,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z770,Z4873,Z770,Z770⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5478,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2362 48),Z6118,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3179,Z7102,Z3179,Z3179⟩⟩,⟨⟨(R Z1145 u85 85),Z5024,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53) u165 165),Z5642,(R (R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53) u165 165),(R (R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53) u165 165)⟩,⟨(R u113 Z2516 113),Z6440,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3455,Z7397,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z3572,Z7601,(R u2 (R u1 Z42 1) 2)⟩,⟨(R Z1196 u85 85),Z5056,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z1972 u101 101),Z5700,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R Z2679 u115 115),Z6534,(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨(R Z347 u67 67),Z4008,Z7762,(R Z347 u67 67)⟩,⟨(R u32 Z1419 32),Z5201,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2136,Z5809,Z2136,Z2136⟩,⟨Z2867,Z6721,Z2867,Z2867⟩⟩,⟨⟨(R Z559 u67 67),Z4736,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1580 32),Z5310,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2255 48),Z5994,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3060,(R Z6960 u89 89),Z3060,Z3060⟩⟩,⟨⟨Z936,Z4916,Z936,Z936⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z5540,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2408 48),Z6154,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3234,Z7135,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3677,Z7629,(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1235 96),Z5072,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2009,Z5724,Z2009,Z2009⟩,⟨Z2763,Z6578,Z2763,Z2763⟩⟩,⟨⟨Z379,Z4124,Z379,Z379⟩,⟨(R u96 Z1458 96),Z5232,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2179,Z5837,Z2179,Z2179⟩,⟨Z2958,Z6747,Z2958,Z2958⟩⟩,⟨⟨(R u13 Z621 13),Z4771,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R u32 Z1629 32),Z5381,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u13 Z2302 13),Z6029,(R u13 Z2302 13),(R u13 Z2302 13)⟩,⟨Z3105,Z6992,Z3105,Z3105⟩⟩,⟨⟨(R u82 Z1016 82),Z4936,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1837,Z5565,Z1837,Z1837⟩,⟨(R u48 Z2458 48),Z6270,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3264,(R Z7321 u89 89),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z276,Z3764,(R Z7704 u89 89),Z276⟩,⟨(R (R Z1333 u10 10) u18 18),Z5137,(R (R Z1333 u10 10) u18 18),(R (R Z1333 u10 10) u18 18)⟩,⟨(R u48 Z2044 48),Z5751,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2797,Z6639,Z2797,Z2797⟩⟩,⟨⟨(R u74 Z489 74),Z4404,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R (R Z1516 u77 77) u85 85),Z5263,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2208,Z5862,Z2208,Z2208⟩,⟨(R Z2993 u114 114),(R Z6833 u89 89),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R u13 Z735 13),Z4818,(R u13 Z735 13),(R u13 Z735 13)⟩,⟨(R u96 Z1647 96),Z5427,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R Z2344 u77 77),Z6084,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3154,Z7058,Z3154,Z3154⟩⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z4983,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1858,Z5612,Z1858,Z1858⟩,⟨(R u112 Z2476 112),Z6412,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3394,(R Z7351 u89 89),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z309,Z3874,(R Z7729 u89 89),Z309⟩,⟨Z1383,Z5164,Z1383,Z1383⟩,⟨Z2084,Z5778,Z2084,Z2084⟩,⟨(R Z2834 u115 115),Z6684,(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z522,Z4604,Z522,Z522⟩,⟨(R u96 Z1549 96),Z5284,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2233,Z5938,Z2233,Z2233⟩,⟨Z3029,Z6864,Z3029,Z3029⟩⟩,⟨⟨(R Z774 u77 77),Z4882,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1723,Z5487,Z1723,Z1723⟩,⟨(R u112 Z2376 112),Z6130,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3184,Z7106,Z3184,Z3184⟩⟩,⟨⟨(R u21 Z1159 21),Z5031,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u37 Z1927 37),Z5649,(R u37 Z1927 37),(R u37 Z1927 37)⟩,⟨Z2645,(R Z6496 u89 89),Z2645,Z2645⟩,⟨Z3465,(R Z7582 u89 89),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 Z154 2),Z3616,Z7613,(R u2 Z154 2)⟩,⟨(R Z1200 u85 85),Z5060,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z1978 37),Z5705,(R u37 Z1978 37),(R u37 Z1978 37)⟩,⟨(R u113 Z2718 113),Z6542,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z352 u67 67),Z4032,Z7776,(R Z352 u67 67)⟩,⟨(R u32 Z1430 32),Z5212,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2161 u10 10),Z5813,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨Z2887,Z6729,Z2887,Z2887⟩⟩,⟨⟨(R Z564 u67 67),Z4743,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1600 96),Z5332,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2269 112),Z6006,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3068,Z6966,Z3068,Z3068⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z4924,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5548,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2428 112),Z6162,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3250,Z7141,Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3688,(R Z7691 u89 89),(R Z193 u66 66)⟩,⟨(R u96 Z1242 96),Z5093,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2022,Z5731,Z2022,Z2022⟩,⟨Z2774,Z6585,Z2774,Z2774⟩⟩,⟨⟨Z385,Z4168,Z385,Z385⟩,⟨(R u21 (R u13 Z1474 13) 21),Z5242,(R u21 (R u13 Z1474 13) 21),(R u21 (R u13 Z1474 13) 21)⟩,⟨Z2183,Z5845,Z2183,Z2183⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),Z6776,(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R (R u13 (R (R Z639 u5 5) u9 9) 13) u141 141),Z4776,(R (R u13 (R (R Z639 u5 5) u9 9) 13) u141 141),(R (R u13 (R (R Z639 u5 5) u9 9) 13) u141 141)⟩,⟨(R u32 Z1633 32),Z5394,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u13 Z2308 13),Z6050,(R u13 Z2308 13),(R u13 Z2308 13)⟩,⟨Z3121,Z6999,Z3121,Z3121⟩⟩,⟨⟨Z1021,Z4944,Z1021,Z1021⟩,⟨Z1844,Z5581,Z1844,Z1844⟩,⟨(R u48 Z2463 48),Z6278,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7326,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z283,Z3829,(R Z7715 u89 89),Z283⟩,⟨(R u82 Z1351 82),Z5141,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u48 Z2050 48),Z5759,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),Z6650,(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R u74 Z497 74),Z4492,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1521 32),Z5267,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2214,Z5866,Z2214,Z2214⟩,⟨(R Z2998 u114 114),(R Z6837 u89 89),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u13 Z739 13),Z4837,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨(R u96 Z1651 96),Z5453,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2348,Z6092,Z2348,Z2348⟩,⟨Z3158,Z7064,Z3158,Z3158⟩⟩,⟨⟨(R u21 Z1104 21),Z4994,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1866,Z5619,Z1866,Z1866⟩,⟨(R u112 Z2480 112),Z6424,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3432,Z7357,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),Z3878,Z7735,(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨Z1403,Z5178,Z1403,Z1403⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z5787,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R Z2839 u115 115),Z6692,(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨(R (R Z537 u3 3) u139 139),Z4640,(R (R Z537 u3 3) u139 139),(R (R Z537 u3 3) u139 139)⟩,⟨(R u96 Z1559 96),Z5291,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2237,Z5950,Z2237,Z2237⟩,⟨Z3038,Z6881,Z3038,Z3038⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4898,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z5503,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2386 112),Z6136,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3205,(R Z7122 u89 89),Z3205,Z3205⟩⟩,⟨⟨(R u21 Z1163 21),Z5040,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u37 Z1932 37),Z5660,(R u37 Z1932 37),(R u37 Z1932 37)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R Z6508 u89 89),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,⟨Z3514,(R Z7586 u89 89),Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3620,Z7617,Z159⟩,⟨(R u32 Z1212 32),Z5064,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u37 Z1989 37),Z5712,(R u37 Z1989 37),(R u37 Z1989 37)⟩,⟨Z2749,Z6548,Z2749,Z2749⟩⟩,⟨⟨Z357,Z4056,Z7783,Z357⟩,⟨(R u96 Z1444 96),Z5220,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2167,Z5824,Z2167,Z2167⟩,⟨(R u113 Z2921 113),(R Z6737 u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z588 u10 10),Z4758,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1604 96),Z5362,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2279 112),Z6014,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3078,(R Z6983 u89 89),Z3078,Z3078⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4928,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1822,Z5555,Z1822,Z1822⟩,⟨(R u112 Z2432 112),Z6242,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3254,Z7155,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u2 Z259 2),Z3719,(R Z7695 u89 89),(R u2 Z259 2)⟩,⟨Z1255,Z5104,Z1255,Z1255⟩,⟨(R Z2026 u101 101),Z5742,(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨(R Z2781 u114 114),Z6592,(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨Z403,Z4212,Z403,Z403⟩,⟨(R u13 Z1482 13),Z5249,(R u13 Z1482 13),(R u13 Z1482 13)⟩,⟨Z2193,Z5852,Z2193,Z2193⟩,⟨Z2973,Z6811,Z2973,Z2973⟩⟩,⟨⟨(R u13 Z679 13),Z4781,(R u13 Z679 13),(R u13 Z679 13)⟩,⟨(R u32 Z1638 32),Z5410,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u37 Z2312 37),Z6062,(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨Z3132,Z7006,Z3132,Z3132⟩⟩,⟨⟨(R u82 Z1027 82),Z4967,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1848,Z5585,Z1848,Z1848⟩,⟨(R u48 Z2467 48),Z6286,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7330,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z293,Z3858,(R Z7719 u89 89),Z293⟩,⟨Z1369,Z5145,Z1369,Z1369⟩,⟨(R u112 Z2065 112),Z5767,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2817,Z6660,Z2817,Z2817⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z4524,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u32 Z1531 32),Z5271,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2224,Z5870,Z2224,Z2224⟩,⟨Z3009,Z6843,Z3009,Z3009⟩⟩,⟨⟨Z744,Z4860,Z744,Z744⟩,⟨(R u96 Z1655 96),Z5472,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2352 48),Z6105,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3167,Z7097,Z3167,Z3167⟩⟩,⟨⟨(R u82 Z1134 82),Z5009,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z1870,Z5628,Z1870,Z1870⟩,⟨(R u112 Z2484 112),Z6432,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3437,Z7382,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z330,Z3882,Z7750,Z330⟩,⟨(R Z1407 u89 89),Z5186,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2115,Z5794,Z2115,Z2115⟩,⟨Z2847,Z6704,Z2847,Z2847⟩⟩,⟨⟨Z542,Z4688,Z542,Z542⟩,⟨Z1572,Z5300,Z1572,Z1572⟩,⟨Z2241,Z5958,Z2241,Z2241⟩,⟨(R Z3047 u115 115),Z6892,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4902,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1762 u66 66) u114 114),Z5508,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u112 Z2390 112),Z6144,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3210,(R Z7126 u89 89),Z3210,Z3210⟩⟩,⟨⟨Z1180,Z5045,Z1180,Z1180⟩,⟨Z1962,Z5678,Z1962,Z1962⟩,⟨Z2671,(R Z6517 u89 89),Z2671,Z2671⟩,⟨Z3531,Z7591,Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),Z3543,Z7598,(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81)⟩,⟨Z1193,Z5053,Z1193,Z1193⟩,⟨Z1969,Z5695,Z1969,Z1969⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z6528 u89 89),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩⟩,⟨⟨Z341,Z3976,Z7758,Z341⟩,⟨(R Z1412 u89 89),Z5196,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2133,Z5805,Z2133,Z2133⟩,⟨Z2864,Z6715,Z2864,Z2864⟩⟩,⟨⟨Z551,Z4732,Z551,Z551⟩,⟨(R u32 Z1577 32),Z5307,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2249 48),(R Z5986 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3054,(R Z6921 u89 89),Z3054,Z3054⟩⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z4910,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),Z5534,(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,⟨(R u48 Z2405 48),Z6150,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3229,Z7132,Z3229,Z3229⟩⟩⟩,⟨⟨⟨Z186,Z3660,Z7624,Z186⟩,⟨(R u32 Z1221 32),Z5069,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1996,Z5721,Z1996,Z1996⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),Z6564,(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z374,Z4092,Z7827,Z374⟩,⟨(R u96 Z1452 96),Z5227,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u74 Z2172 74),Z5833,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R u113 Z2936 113),Z6744,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z600,Z4767,Z600,Z600⟩,⟨Z1624,Z5373,Z1624,Z1624⟩,⟨(R u112 Z2287 112),Z6024,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3101,(R Z6989 u89 89),Z3101,Z3101⟩⟩,⟨⟨(R Z1010 u18 18),Z4933,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨Z1830,Z5562,Z1830,Z1830⟩,⟨(R u112 Z2437 112),Z6256,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3260,Z7166,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u2 Z266 2),Z3761,(R Z7701 u89 89),(R u2 Z266 2)⟩,⟨Z1307,Z5122,Z1307,Z1307⟩,⟨(R u48 Z2038 48),Z5748,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2787,Z6636,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z447 65),Z4384,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5260,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨Z2203,Z5859,Z2203,Z2203⟩,⟨Z2985,(R Z6829 u89 89),Z2985,Z2985⟩⟩,⟨⟨(R u74 Z716 74),Z4802,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u96 Z1644 96),Z5416,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2333,Z6075,Z2333,Z2333⟩,⟨Z3151,Z7021,Z3151,Z3151⟩⟩,⟨⟨Z1040,Z4978,Z1040,Z1040⟩,⟨Z1854,Z5603,Z1854,Z1854⟩,⟨(R u112 Z2473 112),(R Z6408 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3339,(R Z7347 u89 89),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3863,(R Z7726 u89 89),(R Z299 u66 66)⟩,⟨Z1378,Z5160,Z1378,Z1378⟩,⟨(R u112 Z2074 112),Z5775,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2828,Z6674,Z2828,Z2828⟩⟩,⟨⟨Z512,Z4576,Z512,Z512⟩,⟨(R u96 Z1546 96),Z5281,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2230,Z5914,Z2230,Z2230⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z6852,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R Z771 u77 77),Z4875,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5479,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2363 48),Z6120,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3180,Z7103,Z3180,Z3180⟩⟩,⟨⟨Z1148,Z5026,Z1148,Z1148⟩,⟨(R (R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53) u165 165),Z5643,(R (R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53) u165 165),(R (R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53) u165 165)⟩,⟨(R u113 Z2518 113),Z6444,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3456,(R Z7578 u89 89),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3579,Z7603,Z141⟩,⟨(R Z1197 u85 85),Z5057,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R Z1974 u101 101),Z5701,(R Z1974 u101 101),(R Z1974 u101 101)⟩,⟨(R Z2680 u114 114),Z6535,(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨(R Z348 u67 67),Z4012,Z7763,(R Z348 u67 67)⟩,⟨(R u32 Z1420 32),Z5203,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2144,Z5810,Z2144,Z2144⟩,⟨Z2869,Z6722,Z2869,Z2869⟩⟩,⟨⟨(R Z560 u67 67),Z4737,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1581 32),Z5311,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2259 48),Z5996,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3061,Z6961,Z3061,Z3061⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z4921,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨Z1796,Z5541,Z1796,Z1796⟩,⟨(R u48 Z2409 48),Z6156,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3235,Z7136,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3680,Z7632,(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1236 96),Z5077,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2010,Z5727,Z2010,Z2010⟩,⟨Z2764,Z6580,Z2764,Z2764⟩⟩,⟨⟨Z380,Z4140,Z380,Z380⟩,⟨Z1466,Z5233,Z1466,Z1466⟩,⟨(R u74 Z2180 74),Z5838,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z2959,(R Z6768 u89 89),Z2959,Z2959⟩⟩,⟨⟨(R u13 Z622 13),Z4773,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨(R u32 Z1630 32),Z5387,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u37 (R u13 Z2304 13) 37),Z6030,(R u37 (R u13 Z2304 13) 37),(R u37 (R u13 Z2304 13) 37)⟩,⟨Z3108,Z6994,Z3108,Z3108⟩⟩,⟨⟨(R u82 Z1017 82),Z4938,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1839,Z5578,Z1839,Z1839⟩,⟨(R u48 Z2460 48),Z6272,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7322,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z277,Z3826,(R Z7712 u89 89),Z277⟩,⟨(R u82 (R u74 Z1347 74) 82),Z5138,(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨(R u48 Z2045 48),Z5752,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2807,Z6640,Z2807,Z2807⟩⟩,⟨⟨(R u74 Z491 74),Z4464,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5264,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨Z2209,Z5863,Z2209,Z2209⟩,⟨(R Z2994 u114 114),(R Z6834 u89 89),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R u13 Z736 13),Z4822,(R u13 Z736 13),(R u13 Z736 13)⟩,⟨(R u96 Z1648 96),Z5429,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R Z2345 u77 77) u101 101),Z6086,(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨Z3155,Z7059,Z3155,Z3155⟩⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z4985,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1859,Z5615,Z1859,Z1859⟩,⟨(R u112 Z2477 112),Z6413,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3395,(R Z7352 u89 89),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z310,Z3875,(R Z7731 u89 89),Z310⟩,⟨Z1385,Z5167,Z1385,Z1385⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z5784,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨(R Z2835 u115 115),Z6686,(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z531,Z4620,Z531,Z531⟩,⟨(R u96 Z1556 96),Z5287,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2234,Z5942,Z2234,Z2234⟩,⟨Z3031,Z6865,Z3031,Z3031⟩⟩,⟨⟨Z775,Z4888,Z775,Z775⟩,⟨(R u2 Z1725 2),Z5489,(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨(R u112 Z2377 112),Z6132,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3189,(R Z7118 u89 89),Z3189,Z3189⟩⟩,⟨⟨(R u21 Z1160 21),Z5035,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u37 Z1929 37),Z5651,(R u37 Z1929 37),(R u37 Z1929 37)⟩,⟨Z2646,(R Z6500 u89 89),Z2646,Z2646⟩,⟨Z3508,(R Z7583 u89 89),Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 Z155 2),Z3617,Z7614,(R u2 Z155 2)⟩,⟨(R u32 Z1203 32),Z5061,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u37 Z1980 37),Z5706,(R u37 Z1980 37),(R u37 Z1980 37)⟩,⟨(R (R Z2731 u85 85) u101 101),Z6543,(R (R Z2731 u85 85) u101 101),(R (R Z2731 u85 85) u101 101)⟩⟩,⟨⟨Z353,Z4044,Z7777,Z353⟩,⟨(R u32 Z1431 32),Z5213,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2162 u10 10),Z5814,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2890,Z6730,Z2890,Z2890⟩⟩,⟨⟨Z565,Z4751,Z565,Z565⟩,⟨(R u96 Z1601 96),Z5336,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2273 112),Z6008,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3074,Z6969,Z3074,Z3074⟩⟩,⟨⟨Z967,Z4925,Z967,Z967⟩,⟨(R (R Z1817 u67 67) u115 115),Z5550,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2429 112),Z6164,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3251,Z7143,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3708,(R Z7692 u89 89),(R u65 Z221 65)⟩,⟨(R u96 Z1244 96),Z5097,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2023,Z5733,Z2023,Z2023⟩,⟨Z2775,Z6586,Z2775,Z2775⟩⟩,⟨⟨Z386,Z4172,Z386,Z386⟩,⟨(R u13 Z1476 13),Z5246,(R u13 Z1476 13),(R u13 Z1476 13)⟩,⟨Z2189,Z5846,Z2189,Z2189⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),Z6777,(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R (R u13 (R (R Z643 u5 5) u9 9) 13) u141 141),Z4777,(R (R u13 (R (R Z643 u5 5) u9 9) 13) u141 141),(R (R u13 (R (R Z643 u5 5) u9 9) 13) u141 141)⟩,⟨(R u32 Z1634 32),Z5396,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u37 Z2309 37),Z6052,(R u37 Z2309 37),(R u37 Z2309 37)⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),Z7000,(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z1022,Z4947,Z1022,Z1022⟩,⟨Z1845,Z5582,Z1845,Z1845⟩,⟨(R u48 Z2464 48),Z6280,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7327,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z287,Z3830,(R Z7716 u89 89),Z287⟩,⟨(R u74 Z1352 74),Z5142,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u112 Z2058 112),Z5760,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),Z6652,(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R u74 Z498 74),Z4508,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1522 32),Z5268,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2217,Z5867,Z2217,Z2217⟩,⟨Z2999,(R Z6838 u89 89),Z2999,Z2999⟩⟩,⟨⟨(R u13 Z740 13),Z4848,(R u13 Z740 13),(R u13 Z740 13)⟩,⟨(R u96 Z1652 96),Z5455,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2349 48),Z6096,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3163,Z7066,Z3163,Z3163⟩⟩,⟨⟨(R u21 Z1105 21),Z5001,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1867,Z5620,Z1867,Z1867⟩,⟨(R u112 Z2481 112),Z6428,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3433,Z7360,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z3879,Z7736,(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨Z1404,Z5183,Z1404,Z1404⟩,⟨Z2110,Z5788,Z2110,Z2110⟩,⟨Z2840,Z6696,Z2840,Z2840⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z4648,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1560 96),Z5293,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2238,Z5951,Z2238,Z2238⟩,⟨Z3041,Z6888,Z3041,Z3041⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4899,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1749,Z5505,Z1749,Z1749⟩,⟨(R u112 Z2387 112),Z6141,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3206,(R Z7123 u89 89),Z3206,Z3206⟩⟩,⟨⟨(R u21 Z1164 21),Z5041,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z1934 37),Z5661,(R u37 Z1934 37),(R u37 Z1934 37)⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R Z6510 u89 89),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,⟨Z3515,(R Z7587 u89 89),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3653,Z7618,Z160⟩,⟨(R u32 Z1215 32),Z5065,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u37 Z1990 37),Z5714,(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨Z2750,Z6552,Z2750,Z2750⟩⟩,⟨⟨Z359,Z4064,Z7791,Z359⟩,⟨(R u96 Z1445 96),Z5221,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2168,Z5827,Z2168,Z2168⟩,⟨(R u113 Z2924 113),Z6738,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z590,Z4760,Z590,Z590⟩,⟨(R u96 Z1605 96),Z5363,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2280 112),Z6016,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3080,(R Z6985 u89 89),Z3080,Z3080⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4929,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1824,Z5557,Z1824,Z1824⟩,⟨(R u112 Z2433 112),Z6244,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3255,Z7156,Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z261,Z3724,(R Z7696 u89 89),Z261⟩,⟨(R (R (R Z1275 u9 9) u17 17) u153 153),Z5107,(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨(R Z2027 u101 101),Z5743,(R Z2027 u101 101),(R Z2027 u101 101)⟩,⟨(R Z2782 u114 114),Z6596,(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z404,Z4220,Z404,Z404⟩,⟨(R u21 (R u13 Z1483 13) 21),Z5253,(R u21 (R u13 Z1483 13) 21),(R u21 (R u13 Z1483 13) 21)⟩,⟨Z2197,Z5855,Z2197,Z2197⟩,⟨Z2975,Z6814,Z2975,Z2975⟩⟩,⟨⟨(R u13 Z680 13),Z4782,(R u13 Z680 13),(R u13 Z680 13)⟩,⟨(R u32 Z1639 32),Z5411,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u37 (R u13 Z2313 13) 37),Z6064,(R u37 (R u13 Z2313 13) 37),(R u37 (R u13 Z2313 13) 37)⟩,⟨Z3133,Z7008,Z3133,Z3133⟩⟩,⟨⟨(R u82 Z1028 82),Z4968,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z1850,Z5586,Z1850,Z1850⟩,⟨(R u48 Z2468 48),Z6288,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3331,Z7331,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3859,(R Z7721 u89 89),(R Z294 u66 66)⟩,⟨Z1373,Z5146,Z1373,Z1373⟩,⟨(R u112 Z2067 112),Z5771,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2821,Z6664,Z2821,Z2821⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z4536,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u32 Z1532 32),Z5272,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2226,Z5871,Z2226,Z2226⟩,⟨Z3018,Z6844,Z3018,Z3018⟩⟩,⟨⟨Z749,Z4861,Z749,Z749⟩,⟨(R u96 Z1656 96),Z5473,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2359 48),Z6106,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3168,Z7098,Z3168,Z3168⟩⟩,⟨⟨(R u82 Z1138 82),Z5013,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u37 Z1873 37),Z5631,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u112 Z2485 112),Z6434,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3439,Z7390,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z334,Z3883,Z7751,Z334⟩,⟨(R Z1408 u89 89),Z5189,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2121,Z5797,Z2121,Z2121⟩,⟨Z2852,Z6708,Z2852,Z2852⟩⟩,⟨⟨Z544,Z4692,Z544,Z544⟩,⟨(R u32 Z1573 32),Z5303,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2242,Z5960,Z2242,Z2242⟩,⟨(R Z3049 u115 115),Z6894,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4903,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1763 u66 66) u114 114),Z5524,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨Z2401,Z6145,Z2401,Z2401⟩,⟨Z3211,(R Z7127 u89 89),Z3211,Z3211⟩⟩,⟨⟨Z1181,Z5046,Z1181,Z1181⟩,⟨Z1963,Z5679,Z1963,Z1963⟩,⟨Z2672,(R Z6518 u89 89),Z2672,Z2672⟩,⟨Z3533,Z7592,Z3533,Z3533⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40290 ok40290)

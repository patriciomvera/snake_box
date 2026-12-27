import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s29843 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3383707) (lf 548875) (lf 548875)) (node (lf 12416524453) (lf 9150512902146787754038) (lf 12416524453) (lf 12416524453)) (node (lf 999913480378728590) (lf 9002650696090946486284) (lf 999913480378728590) (lf 999913480378728590)) (lf 2023543)) (node (node (lf 112710479126669) (lf 954862082686738484) (lf 112710479126669) (lf 112710479126669)) (node (lf 134153036538020) (lf 1157502079175065608) (lf 134153036538020) (lf 134153036538020)) (node (lf 119311441748167) (lf 6125057700878335901710) (lf 119311441748167) (lf 119311441748167)) (lf 1153060609606975676)) (node (node (lf 12282175635) (lf 6420223625954293252120) (lf 12282175635) (lf 12282175635)) (node (lf 4228341815) (lf 738678859909857306) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956933029609626) (lf 7748371185964799000602) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3244315)) (node (node (lf 1302559) (lf 8043600158137004769310) (lf 1302559) (lf 1302559)) (node (lf 1035941177416278150) (lf 1157560358258262098) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2023655) (lf 9076743951245441122378) (lf 2023655) (lf 2023655)) (lf 3391829))) (node (node (node (lf 1171591) (lf 1143993478645571600) (lf 1171591) (lf 1171591)) (node (lf 12684992677) (lf 8043744288718243676218) (lf 12684992677) (lf 12684992677)) (node (lf 14027448465) (lf 7748326142271943819276) (lf 14027448465) (lf 14027448465)) (lf 140204310323415)) (node (node (lf 43432789811215) (lf 1135019264605519939) (lf 43432789811215) (lf 43432789811215)) (node (lf 8120639543) (lf 88520081440780) (lf 8120639543) (lf 8120639543)) (node (lf 5973401685) (lf 9076689875064563744782) (lf 5973401685) (lf 5973401685)) (lf 1056889)) (node (node (lf 963870386419810438) (lf 6346391615862070296604) (lf 963870386419810438) (lf 963870386419810438)) (node (lf 17114325167) (lf 891802894830452772) (lf 17114325167) (lf 17114325167)) (node (lf 14832804045) (lf 9002920919765170602010) (lf 14832804045) (lf 14832804045)) (lf 3309861)) (node (node (lf 8191210140627843104910) (lf 9372080983420424912926) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1777865) (lf 7748272096877392019464) (lf 1777865) (lf 1777865)) (lf 131956832010408) (lf 3514795))) (node (node (node (lf 110510650499205) (lf 954848888547205148) (lf 110510650499205) (lf 110510650499205)) (node (lf 7583703085) (lf 9372026965513663807564) (lf 7583703085) (lf 7583703085)) (node (lf 120410953375891) (lf 7453376395475658784780) (lf 120410953375891) (lf 120410953375891)) (lf 136905775554777)) (node (node (lf 783713206245908614) (lf 5756068777307456864272) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1531963) (lf 1125988426924900364) (lf 1531963) (lf 1531963)) (node (lf 14564368537) (lf 1098962979258581012) (lf 14564368537) (lf 14564368537)) (lf 3326211)) (node (node (lf 50031738707979) (lf 6862972507520915324956) (lf 50031738707979) (lf 50031738707979)) (node (lf 1515697) (lf 945847192018108454) (lf 1515697) (lf 1515697)) (node (lf 14967070927) (lf 7748524313849688014884) (lf 14967070927) (lf 14967070927)) (lf 3309875)) (node (node (lf 95119098552453) (lf 7896026214343152943150) (lf 95119098552453) (lf 95119098552453)) (node (lf 44535388921869) (lf 9076491713382424199176) (lf 44535388921869) (lf 44535388921869)) (lf 201219084238894) (lf 3260783))) (node (node (node (lf 5033271307) (lf 837764093187670060) (lf 5033271307) (lf 5033271307)) (node (lf 20535754804) (lf 9372026969911710318676) (lf 20535754804) (lf 20535754804)) (node (lf 134704738771155) (lf 738668406630416398) (lf 134704738771155) (lf 134704738771155)) (lf 140204578660539)) (node (node (lf 7674566190327676371080) (lf 9371783738148436525072) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8389107771) (lf 1157560353694859278) (lf 8389107771) (lf 8389107771)) (node (lf 138003542139091) (lf 945864778902454292) (lf 138003542139091) (lf 138003542139091)) (lf 3244303)) (node (node (lf 15944730714125) (lf 9371783744745506291740) (lf 15944730714125) (lf 15944730714125)) (node (lf 14228717700) (lf 1098987171535028294) (lf 14228717700) (lf 14228717700)) (node (lf 1827025) (lf 9224263840848648126502) (lf 1827025) (lf 1827025)) (lf 3293511)) (node (node (lf 1035927981531660455) (lf 9372080992216517935150) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 43435743043599) (lf 7748542312855034740744) (lf 43435743043599) (lf 43435743043599)) (lf 68727329169461) (lf 3424633)))) (node (node (node (node (lf 1204359) (lf 684626312694005776) (lf 1204359) (lf 1204359)) (node (lf 12550791341) (lf 9150666024534118629430) (lf 12550791341) (lf 12550791341)) (node (lf 5436465225) (lf 738667307118788620) (lf 5436465225) (lf 5436465225)) (lf 69826975031351)) (node (node (lf 112711552835717) (lf 1144013269854871604) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228309031) (lf 725164211529007112) (lf 4228309031) (lf 4228309031)) (node (lf 16577667287) (lf 9002749776382260445198) (lf 16577667287) (lf 16577667287)) (lf 2089087)) (node (node (lf 14429905049) (lf 6715425574329711493144) (lf 14429905049) (lf 14429905049)) (node (lf 4228309023) (lf 1157533966220705818) (lf 4228309023) (lf 4228309023)) (node (lf 6241869901) (lf 7305658335394219212826) (lf 6241869901) (lf 6241869901)) (lf 3375389)) (node (node (lf 10551960966121102983182) (lf 9371783745845017919518) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 48933166964745) (lf 1157560360539963508) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781927) (lf 9224480033421971603530) (lf 16577781927) (lf 16577781927)) (lf 3408215))) (node (node (node (lf 1630343) (lf 1134990677303123992) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 9150566947541339553850) (lf 1433647) (lf 1433647)) (node (lf 16174948553) (lf 6125057699778824273932) (lf 16174948553) (lf 16174948553)) (lf 9372063017957968363734)) (node (node (lf 9961448981879765196810) (lf 1080977167783411779) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 8120639529) (lf 1157515273583230988) (lf 8120639529) (lf 8120639529)) (node (lf 5973385289) (lf 9076707889463073259534) (lf 5973385289) (lf 5973385289)) (lf 2105593)) (node (node (lf 84628054252200188107194376) (lf 7822131141761518780444) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 499761) (lf 945846087204503585) (lf 499761) (lf 499761)) (node (lf 14832738461) (lf 9076743924857162055706) (lf 14832738461) (lf 14832738461)) (lf 3227943)) (node (node (lf 270361) (lf 9371765736944066543656) (lf 270361) (lf 270361)) (node (lf 43435877294091) (lf 747672307484491784) (lf 43435877294091) (lf 43435877294091)) (lf 8389533773) (lf 3228003))) (node (node (node (lf 92919001391241) (lf 1116978477548462108) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879702701) (lf 8043744299713359953998) (lf 11879702701) (lf 11879702701)) (node (lf 1089988771796639890) (lf 9224263826554996965388) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 136905641107641)) (node (node (lf 927837191354310790) (lf 6862891436130552741904) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 11585104751533025091610) (lf 725164211931660302) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1794139) (lf 891802890870751252) (lf 1794139) (lf 1794139)) (lf 3482023)) (node (node (lf 102814874558611) (lf 7600869292068403839004) (lf 102814874558611) (lf 102814874558611)) (node (lf 2105521) (lf 1107976778603741222) (lf 2105521) (lf 2105521)) (node (lf 17114587351) (lf 7748542328248197529636) (lf 17114587351) (lf 17114587351)) (lf 3522871)) (node (node (lf 94569275629700) (lf 9371783754641110941742) (lf 94569275629700) (lf 94569275629700)) (node (lf 14027432139) (lf 7453223270889304653832) (lf 14027432139) (lf 14027432139)) (lf 140753663295664) (lf 3482023))) (node (node (node (lf 1155085) (lf 963864884029186092) (lf 1155085) (lf 1155085)) (node (lf 3825639445) (lf 9150666042126304673878) (lf 3825639445) (lf 3825639445)) (node (lf 16443449557) (lf 945833992576466958) (lf 16443449557) (lf 16443449557)) (lf 1144052860663316666)) (node (node (lf 1269907) (lf 9371873810140984098832) (lf 1269907) (lf 1269907)) (node (lf 8389107757) (lf 90170758299668) (lf 8389107757) (lf 8389107757)) (node (lf 122610245066955) (lf 945866977925742612) (lf 122610245066955) (lf 122610245066955)) (lf 3490065)) (node (node (lf 33537050976269) (lf 9150566931048665137180) (lf 33537050976269) (lf 33537050976269)) (node (lf 12027664488512367419458) (lf 1126008769299300422) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1810641) (lf 9076897053841562697766) (lf 1810641) (lf 1810641)) (lf 3539273)) (node (node (lf 1384489) (lf 7822338320538517733428) (lf 1384489) (lf 1384489)) (node (lf 52232104501263) (lf 9002956938666584981512) (lf 52232104501263) (lf 52232104501263)) (lf 136905641320661) (lf 3539321)))) (node (node (node (node (lf 1122437) (lf 783705504496336912) (lf 1122437) (lf 1122437)) (node (lf 1523884) (lf 8043681238323460374586) (lf 1523884) (lf 1523884)) (node (lf 7583965261) (lf 945832893064839180) (lf 7583965261) (lf 7583965261)) (lf 1684415537855774774)) (node (node (lf 918828891648401540) (lf 1144014369366499382) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12416639143) (lf 909815644542287880) (lf 12416639143) (lf 12416639143)) (node (lf 135804116164807) (lf 7453232281387094294542) (lf 135804116164807) (lf 135804116164807)) (lf 140204310257855)) (node (node (lf 14429708423) (lf 9371765728147973521432) (lf 14429708423) (lf 14429708423)) (node (lf 12819325111) (lf 1157540563290570778) (lf 12819325111) (lf 12819325111)) (node (lf 6241820701) (lf 9076545766473557393434) (lf 6241820701) (lf 6241820701)) (lf 3408159)) (node (node (lf 10671579279) (lf 9371873817837565493278) (lf 10671579279) (lf 10671579279)) (node (lf 14027399367) (lf 7453115184498247565320) (lf 14027399367) (lf 14027399367)) (lf 16711999689) (lf 3391835))) (node (node (node (lf 40133852274697) (lf 774704902311346204) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879702671) (lf 9372062984415078187066) (lf 11879702671) (lf 11879702671)) (node (lf 50033618231379) (lf 9002749775282748817420) (lf 50033618231379) (lf 50033618231379)) (lf 9372063017957162926262)) (node (node (lf 96216999387271) (lf 1144030862041055299) (lf 96216999387271) (lf 96216999387271)) (node (lf 12416639129) (lf 909804095509110796) (lf 12416639129) (lf 12416639129)) (node (lf 5973286937) (lf 9224317870850037137422) (lf 5973286937) (lf 5973286937)) (lf 3195139)) (node (node (lf 972878685320454280) (lf 9150296715071022415900) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1564857) (lf 1157559255659610148) (lf 1564857) (lf 1564857)) (node (lf 8523604059) (lf 9224480007033692536858) (lf 8523604059) (lf 8523604059)) (lf 3424553)) (node (node (lf 1319065) (lf 9372080988917983051816) (lf 1319065) (lf 1319065)) (node (lf 12175256454401242972170) (lf 1098953083653881864) (lf 12175256454401242972170) (lf 12175256454401242972170)) (lf 200118633070636) (lf 3178861))) (node (node (node (lf 6198790635083801870468) (lf 1080950779504255006) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11879686313) (lf 9371909873022863589454) (lf 11879686313) (lf 11879686313)) (node (lf 48933972369429) (lf 9224281840953506480140) (lf 48933972369429) (lf 48933972369429)) (lf 69827377979451)) (node (node (lf 26939175854089) (lf 6420223621556246741008) (lf 26939175854089) (lf 26939175854089)) (node (lf 12819325083) (lf 891801246435426318) (lf 12819325083) (lf 12819325083)) (node (lf 52232909840411) (lf 1107975676205760532) (lf 52232909840411) (lf 52232909840411)) (lf 3211529)) (node (node (lf 120409073901723) (lf 8855256896282189807644) (lf 120409073901723) (lf 120409073901723)) (node (lf 614467) (lf 909835981346619425) (lf 614467) (lf 614467)) (node (lf 17114587295) (lf 9002956954059747770404) (lf 17114587295) (lf 17114587295)) (lf 3375425)) (node (node (lf 30239724216359) (lf 9298086850338686091310) (lf 30239724216359) (lf 30239724216359)) (node (lf 121509793849485) (lf 9224110701968642834440) (lf 121509793849485) (lf 121509793849485)) (lf 16846348531) (lf 3342709))) (node (node (node (lf 42334217707533) (lf 837765192699297838) (lf 42334217707533) (lf 42334217707533)) (node (lf 64324987297813) (lf 9372081016405773746266) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106587207) (lf 6051225688587089690638) (lf 48934106587207) (lf 48934106587207)) (lf 8389615733)) (node (node (lf 46731190542357) (lf 5829873772398985314328) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685107357) (lf 141300532297748) (lf 12685107357) (lf 12685107357)) (node (lf 122610245001371) (lf 1098993765584617492) (lf 122610245001371) (lf 122610245001371)) (lf 3277077)) (node (node (lf 85837127663781805736230924) (lf 9372080982320913285148) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1468220762757849154) (lf 1098989370558283850) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 2105561) (lf 9002920943954426413126) (lf 2105561) (lf 2105561)) (lf 3293515)) (node (node (lf 10920724719606218129416) (lf 9372026952319524274228) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 114912858267791) (lf 9224479997138087886856) (lf 114912858267791) (lf 114912858267791)) (lf 139104933028021) (lf 3277179)))) (node (node (node (node (lf 9597689991) (lf 918813493921603600) (lf 9597689991) (lf 9597689991)) (node (lf 3020201997) (lf 9298086856935755857978) (lf 3020201997) (lf 3020201997)) (node (lf 7583965201) (lf 6051225687487578062860) (lf 7583965201) (lf 7583965201)) (lf 136905775440055)) (node (node (lf 1171471) (lf 1135009369000796218) (lf 1171471) (lf 1171471)) (node (lf 135802505322663) (lf 1157560353292206088) (lf 135802505322663) (lf 135802505322663)) (node (lf 14967038151) (lf 9224119712466432475150) (lf 14967038151) (lf 14967038151)) (lf 1153061708849987774)) (node (node (lf 963857191877623942) (lf 9298077831044803428376) (lf 963857191877623942) (lf 963857191877623942)) (node (lf 12819292335) (lf 1125988427864424474) (lf 12819292335) (lf 12819292335)) (node (lf 14832853205) (lf 9002902905366661087258) (lf 14832853205) (lf 14832853205)) (lf 3178789)) (node (node (lf 122608365592731) (lf 9150566932148176764958) (lf 122608365592731) (lf 122608365592731)) (node (lf 14027399367) (lf 639585915219591176) (lf 14027399367) (lf 14027399367)) (lf 16174882985) (lf 3408225))) (node (node (node (lf 92918464454791) (lf 837755297094647836) (lf 92918464454791) (lf 92918464454791)) (node (lf 855780697969049742) (lf 9371873843126332932172) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 120410953392339) (lf 7453232280287582666764) (lf 120410953392339) (lf 120410953392339)) (lf 113643749955258445950812216)) (node (node (lf 113811198713999) (lf 1135026961187029059) (lf 113811198713999) (lf 113811198713999)) (node (lf 16711622837) (lf 1157540562351046668) (lf 16711622837) (lf 16711622837)) (node (lf 16711885015) (lf 747682203089190932) (lf 16711885015) (lf 16711885015)) (lf 3260675)) (node (node (lf 32437539397643) (lf 6862945485923151052828) (lf 32437539397643) (lf 32437539397643)) (node (lf 1548473) (lf 891803996489564198) (lf 1548473) (lf 1548473)) (node (lf 6376054815) (lf 9002758795676143108132) (lf 6376054815) (lf 6376054815)) (lf 3162419)) (node (node (lf 160531650773029) (lf 9372026947921477763116) (lf 160531650773029) (lf 160531650773029)) (node (lf 13826097355) (lf 7305604282303086018568) (lf 13826097355) (lf 13826097355)) (lf 7583948847) (lf 3342701))) (node (node (node (lf 7379454317793767399558) (lf 918826688061136936) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 16174686377) (lf 9372026966613175435342) (lf 16174686377) (lf 16174686377)) (node (lf 64327672045589) (lf 9076897039547911536652) (lf 64327672045589) (lf 64327672045589)) (lf 1702428837122097210)) (node (node (lf 82209907429036952849055752) (lf 7822230214356251344912) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1126004373065261210) (lf 945844441963970574) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 67626072629275) (lf 1098969576328445972) (lf 67626072629275) (lf 67626072629275)) (lf 3293453)) (node (node (lf 981886983952629915) (lf 8043618171436002656284) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 14295834757) (lf 945864778902454305) (lf 14295834757) (lf 14295834757)) (node (lf 729121) (lf 9224480012531250675748) (lf 729121) (lf 729121)) (lf 3522881)) (node (node (lf 100617059377319) (lf 9371927869829187059758) (lf 100617059377319) (lf 100617059377319)) (node (lf 1695823) (lf 7453376393276635529224) (lf 1695823) (lf 1695823)) (lf 2007157) (lf 3309943))) (node (node (node (lf 9887797121270329483274) (lf 837768491234181172) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 103366442524836) (lf 9372081032898448162936) (lf 103366442524836) (lf 103366442524836)) (node (lf 12617996333166656897094) (lf 7748326143371455447054) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 114852675792889672658288700)) (node (node (lf 1243039678521868309) (lf 8043483061248158040088) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 16980091061) (lf 141303619682324) (lf 16980091061) (lf 16980091061)) (node (lf 138003407790235) (lf 1126035154961088532) (lf 138003407790235) (lf 138003407790235)) (lf 3424537)) (node (node (lf 990879889489084556) (lf 6715398556030482104350) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 127008023109831) (lf 1157562556744679498) (lf 127008023109831) (lf 127008023109831)) (node (lf 9445732885817342951584) (lf 9076743949046417866822) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3227987)) (node (node (lf 11879653543) (lf 9371846809433940754486) (lf 11879653543) (lf 11879653543)) (node (lf 122609439662223) (lf 6124958620587021942796) (lf 122609439662223) (lf 122609439662223)) (lf 1135043461982863540) (lf 3416479))))) (node (node (node (node (node (lf 17314627594) (lf 3441023) (lf 17314627594) (lf 17314627594)) (node (lf 11342749833) (lf 9371900852629469298742) (lf 11342749833) (lf 11342749833)) (node (lf 999913480378695822) (lf 9076437672385918910476) (lf 999913480378695822) (lf 999913480378695822)) (lf 69827109511255)) (node (node (lf 112711552868493) (lf 963869282075697204) (lf 112711552868493) (lf 112711552868493)) (node (lf 1098981675520925860) (lf 1157503178686709768) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14564384979) (lf 7305649321597894688782) (lf 14564384979) (lf 14564384979)) (lf 9445872513900345000124)) (node (node (lf 14429659283) (lf 6641584554839210524696) (lf 14429659283) (lf 14429659283)) (node (lf 4228341791) (lf 747686059164614682) (lf 4228341791) (lf 4228341791)) (node (lf 9224362949183415074970) (lf 9002749782979330211866) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3277083)) (node (node (lf 34636696870927) (lf 8043618172535514284062) (lf 34636696870927) (lf 34636696870927)) (node (lf 1035945575462789254) (lf 1126015366369067090) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1892551) (lf 9224317903835385970762) (lf 1892551) (lf 1892551)) (lf 3424597))) (node (node (node (lf 11208351879) (lf 702645109250031640) (lf 11208351879) (lf 11208351879)) (node (lf 11611185293) (lf 9298122885732774887482) (lf 11611185293) (lf 11611185293)) (node (lf 14027432137) (lf 9002704739286475030540) (lf 14027432137) (lf 14027432137)) (lf 140204310323383)) (node (node (lf 43433863553039) (lf 1144026463994478659) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825639449) (lf 141296639574028) (lf 3825639449) (lf 3825639449)) (node (lf 5973401673) (lf 9224263827654508593166) (lf 5973401673) (lf 5973401673)) (lf 1056881)) (node (node (lf 1253401) (lf 6641539521041959993372) (lf 1253401) (lf 1253401)) (node (lf 17114325151) (lf 1157533966891794468) (lf 17114325151) (lf 17114325151)) (node (lf 16980353237) (lf 9076707896060143026202) (lf 16980353237) (lf 16980353237)) (lf 3326245)) (node (node (lf 1318945) (lf 7379481348182792060968) (lf 1318945) (lf 1318945)) (node (lf 1646729) (lf 9076437670186895654920) (lf 1646729) (lf 1646729)) (lf 136354878521512) (lf 3539297))) (node (node (node (lf 92919001325701) (lf 963856087936163868) (lf 92919001325701) (lf 92919001325701)) (node (lf 3288670225) (lf 9298276018015710412876) (lf 3288670225) (lf 3288670225)) (node (lf 133605361344659) (lf 7748524300655548481548) (lf 133605361344659) (lf 133605361344659)) (lf 16712130777)) (node (node (lf 927828394321764486) (lf 6420151563962208682000) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 8254890043) (lf 1157562552583929868) (lf 8254890043) (lf 8254890043)) (node (lf 16711885001) (lf 1107970178647539732) (lf 16711885001) (lf 16711885001)) (lf 3350935)) (node (node (lf 10404224882845128286218) (lf 7895990175650529263644) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1515681) (lf 1157540564095877158) (lf 1515681) (lf 1515681)) (node (lf 17114587355) (lf 9002902910864219226148) (lf 17114587355) (lf 17114587355)) (lf 3326259)) (node (node (lf 99517145063557) (lf 9150404811357684154414) (lf 99517145063557) (lf 99517145063557)) (node (lf 51132458688525) (lf 9224065665972369047560) (lf 51132458688525) (lf 51132458688525)) (lf 1974385) (lf 3285391))) (node (node (node (lf 1812062219) (lf 918828887084392492) (lf 1812062219) (lf 1812062219)) (node (lf 20535787572) (lf 9372081013107238862932) (lf 20535787572) (lf 20535787572)) (node (lf 14832804051) (lf 747675606019375118) (lf 14832804051) (lf 14832804051)) (lf 138005018534075)) (node (node (lf 7674638256168252850316) (lf 9371864802941729341456) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4094074909) (lf 1125988427059118094) (lf 4094074909) (lf 4094074909)) (node (lf 121510733439131) (lf 1098987168514752532) (lf 121510733439131) (lf 121510733439131)) (lf 3293455)) (node (node (lf 33537051025429) (lf 8043681221830785957916) (lf 33537051025429) (lf 33537051025429)) (node (lf 14228750468) (lf 1157559257941311558) (lf 14228750468) (lf 14228750468)) (node (lf 2105567) (lf 9002956955159259398182) (lf 2105567) (lf 2105567)) (lf 3342663)) (node (node (lf 1035923583082487942) (lf 7822239241346715402292) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 6375989323) (lf 9002920909869565952008) (lf 6375989323) (lf 6375989323)) (lf 1675407239156768852) (lf 3449251)))) (node (node (node (node (lf 9798992004) (lf 702640711203520528) (lf 9798992004) (lf 9798992004)) (node (lf 12483674284) (lf 9372026953419035902006) (lf 12483674284) (lf 12483674284)) (node (lf 7583965263) (lf 747674506507747340) (lf 7583965263) (lf 7583965263)) (lf 1684415537923154006)) (node (node (lf 112711552966797) (lf 963870381587324982) (lf 112711552966797) (lf 112711552966797)) (node (lf 7986470967) (lf 693629118063001608) (lf 7986470967) (lf 7986470967)) (node (lf 122609976631495) (lf 9076536752677232869390) (lf 122609976631495) (lf 122609976631495)) (lf 8523833463)) (node (node (lf 12282224787) (lf 7822230218754297856024) (lf 12282224787) (lf 12282224787)) (node (lf 8523341879) (lf 909815645750247450) (lf 8523341879) (lf 8523341879)) (node (lf 8389369947) (lf 7453232287984164061210) (lf 8389369947) (lf 8389369947)) (lf 3391773)) (node (node (lf 10551960982613844549658) (lf 8043681222930297585694) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1477229061658452038) (lf 1126035157578367094) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 15503777959) (lf 9076897078030818508882) (lf 15503777959) (lf 15503777959)) (lf 3424599))) (node (node (node (lf 13356032135) (lf 1143997876692082712) (lf 13356032135) (lf 13356032135)) (node (lf 3154436111) (lf 9298140900131284402234) (lf 3154436111) (lf 3154436111)) (node (lf 14027399313) (lf 7305649320498383061004) (lf 14027399313) (lf 14027399313)) (lf 9372063017957968363702)) (node (node (lf 9961593097067841052682) (lf 1135020364117164099) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 8120639513) (lf 747686058225090572) (lf 8120639513) (lf 8120639513)) (node (lf 8120901717) (lf 9224281842053018107918) (lf 8120901717) (lf 8120901717)) (lf 2105585)) (node (node (lf 12416393353) (lf 7895918118056491204636) (lf 12416393353) (lf 12416393353)) (node (lf 1056817) (lf 945846092506480676) (lf 1056817) (lf 1056817)) (node (lf 16980353181) (lf 9224317877447106904090) (lf 16980353181) (lf 16980353181)) (lf 3260711)) (node (node (lf 270353) (lf 8043618178033072422952) (lf 270353) (lf 270353)) (node (lf 12175256455500821782594) (lf 891787497707831304) (lf 12175256455500821782594) (lf 12175256455500821782594)) (lf 8389533741) (lf 3260771))) (node (node (node (lf 110511187435657) (lf 1134992876326379548) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879702697) (lf 8855401038958056620110) (lf 11879702697) (lf 11879702697)) (node (lf 1089990970819895442) (lf 7748542315054057996300) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 9445854497302812229816)) (node (node (lf 9346855575561) (lf 8043483056850111528976) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685107355) (lf 738678859104550926) (lf 12685107355) (lf 12685107355)) (node (lf 51133398278219) (lf 909817289648668692) (lf 51133398278219) (lf 51133398278219)) (lf 3514795)) (node (node (lf 120407060603027) (lf 7822230220953321111580) (lf 120407060603027) (lf 120407060603027)) (node (lf 2105505) (lf 1157560355305472038) (lf 2105505) (lf 2105505)) (node (lf 14967038111) (lf 9002920925262728740900) (lf 14967038111) (lf 14967038111)) (lf 3359035)) (node (node (lf 98967322140804) (lf 9371864819434403758126) (lf 98967322140804) (lf 98967322140804)) (node (lf 114912724082829) (lf 7748371176069194350600) (lf 114912724082829) (lf 114912724082829)) (lf 16577896691) (lf 3178869))) (node (node (node (lf 15944059559947) (lf 1080958476085649452) (lf 15944059559947) (lf 15944059559947)) (node (lf 3557072917) (lf 9372026971011221946454) (lf 3557072917) (lf 3557072917)) (node (lf 16443482325) (lf 1098956382188765198) (lf 16443482325) (lf 16443482325)) (lf 1135045111048782010)) (node (node (lf 1728659) (lf 9371927853336512643088) (lf 1728659) (lf 1728659)) (node (lf 8389107741) (lf 141298250317844) (lf 8389107741) (lf 8389107741)) (node (lf 138003676356819) (lf 1098989367538040852) (lf 138003676356819) (lf 138003676356819)) (lf 3522833)) (node (node (lf 51129237020685) (lf 9298140883638609985564) (lf 51129237020685) (lf 51129237020685)) (node (lf 12027664488512367419458) (lf 1157562556476244038) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 2105565) (lf 9224471006431507546150) (lf 2105565) (lf 2105565)) (lf 3195211)) (node (node (lf 26940786663461) (lf 9371864822732938641460) (lf 26940786663461) (lf 26940786663461)) (node (lf 5302181903) (lf 9076743914961557405704) (lf 5302181903) (lf 5302181903)) (lf 136905641320629) (lf 3187075)))) (node (node (node (node (lf 11074117765) (lf 810727102260609040) (lf 11074117765) (lf 11074117765)) (node (lf 1523886) (lf 8043699252721969889338) (lf 1523886) (lf 1523886)) (node (lf 5436448785) (lf 1098955282677137420) (lf 5436448785) (lf 5436448785)) (lf 136905775538391)) (node (node (lf 918828892453732493) (lf 954865381221621818) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 135802102669479) (lf 945844441561317384) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430134471) (lf 7748380186566983991310) (lf 14430134471) (lf 14430134471)) (lf 1153061709118619870)) (node (node (lf 14429905055) (lf 7527109335172172431384) (lf 14429905055) (lf 14429905055)) (node (lf 12819325103) (lf 1098966830100152346) (lf 12819325103) (lf 12819325103)) (node (lf 8389369933) (lf 9224119719063502241818) (lf 8389369933) (lf 8389369933)) (lf 3440927)) (node (node (lf 12819095707) (lf 8043735266125826129950) (lf 12819095707) (lf 12819095707)) (node (lf 14564270279) (lf 7748263089678137262088) (lf 14564270279) (lf 14564270279)) (lf 15503794345) (lf 3490139))) (node (node (node (lf 40134926016521) (lf 783712101566103580) (lf 40134926016521) (lf 40134926016521)) (node (lf 12819226791) (lf 9372080998813587701818) (lf 12819226791) (lf 12819226791)) (node (lf 1522263958689046594) (lf 9076536751577721241612) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 9372058511608756486326)) (node (node (lf 113809185431687) (lf 1080981565829988419) (lf 113809185431687) (lf 113809185431687)) (node (lf 16711622839) (lf 909815644810723340) (lf 16711622839) (lf 16711622839)) (node (lf 8120901657) (lf 9076897040647423164430) (lf 8120901657) (lf 8120901657)) (lf 3219847)) (node (node (lf 1269787) (lf 9297870667660967264284) (lf 1269787) (lf 1269787)) (node (lf 1564849) (lf 1157560355171254308) (lf 1564849) (lf 1564849)) (node (lf 6376087583) (lf 7305658340891777351716) (lf 6376087583) (lf 6376087583)) (lf 3457321)) (node (node (lf 1319057) (lf 9371765739143089799212) (lf 1319057) (lf 1319057)) (node (lf 12175256455500754599946) (lf 1107960283042840584) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 200119438377004) (lf 3195245))) (node (node (node (lf 7379382255801213173892) (lf 1134993975838007326) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879686289) (lf 9298140911126400680014) (lf 11879686289) (lf 11879686289)) (node (lf 64327672045651) (lf 9002956940865608237068) (lf 64327672045651) (lf 64327672045651)) (lf 68727731871803)) (node (node (lf 82208726765350394861289480) (lf 6715398548333900709904) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16845889723) (lf 1157533965415399438) (lf 16845889723) (lf 16845889723)) (node (lf 67626072694859) (lf 891803990382395412) (lf 67626072694859) (lf 67626072694859)) (lf 3178765)) (node (node (lf 120409073868947) (lf 9371765730346996776988) (lf 120409073868947) (lf 120409073868947)) (node (lf 680003) (lf 909835987185123398) (lf 680003) (lf 680003)) (node (lf 778329) (lf 9076743930354720194596) (lf 778329) (lf 778329)) (lf 3408193)) (node (node (lf 161631296618535) (lf 9371873826633658515502) (lf 161631296618535) (lf 161631296618535)) (node (lf 14027432077) (lf 7305658325498614562824) (lf 14027432077) (lf 14027432077)) (lf 16577880275) (lf 3211639))) (node (node (node (lf 42334217805837) (lf 918829986596020270) (lf 42334217805837) (lf 42334217805837)) (node (lf 93091568025198314593222676) (lf 9298276037806919712880) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 52232641470535) (lf 6125012664882062114830) (lf 52232641470535) (lf 52232641470535)) (lf 8389615709)) (node (node (lf 46732801155093) (lf 6641530511643681980440) (lf 46732801155093) (lf 46732801155093)) (node (lf 16980091067) (lf 111061479538708) (lf 16980091067) (lf 16980091067)) (node (lf 138003407855819) (lf 1108000964973576212) (lf 138003407855819) (lf 138003407855819)) (lf 3293461)) (node (node (lf 103914386186381) (lf 8043537107742221467678) (lf 103914386186381) (lf 103914386186381)) (node (lf 118211393167559) (lf 1157559258209747018) (lf 118211393167559) (lf 118211393167559)) (node (lf 1777825) (lf 9076707920249398837318) (lf 1777825) (lf 1777825)) (lf 3342667)) (node (node (lf 101716168335525) (lf 9372080995515052818484) (lf 101716168335525) (lf 101716168335525)) (node (lf 122609439695047) (lf 639588114242846732) (lf 122609439695047) (lf 122609439695047)) (lf 136905641074869) (lf 3309947)))) (node (node (node (node (lf 1122439) (lf 954842291477438480) (lf 1122439) (lf 1122439)) (node (lf 11068316686594672459788) (lf 9371873833230728282170) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14027448525) (lf 6125012663782550487052) (lf 14027448525) (lf 14027448525)) (lf 136905775308983)) (node (node (lf 25839664226315) (lf 1135017065582231619) (lf 25839664226315) (lf 25839664226315)) (node (lf 16577388711) (lf 1125988426656464904) (lf 16577388711) (lf 16577388711)) (node (lf 16577650887) (lf 7453376396575170412558) (lf 16577650887) (lf 16577650887)) (lf 2105473)) (node (node (lf 963870386419859602) (lf 9371864807339775852568) (lf 963870386419859602) (lf 963870386419859602)) (node (lf 12819292319) (lf 1157562553523453978) (lf 12819292319) (lf 12819292319)) (node (lf 14832853197) (lf 9076689881661633511450) (lf 14832853197) (lf 14832853197)) (lf 3195173)) (node (node (lf 12819095695) (lf 9298140884738121613342) (lf 12819095695) (lf 12819095695)) (node (lf 14564270279) (lf 6051171642093026263048) (lf 14564270279) (lf 14564270279)) (lf 16711753897) (lf 3440993))) (node (node (node (lf 110510650499207) (lf 900805692213452828) (lf 110510650499207) (lf 110510650499207)) (node (lf 3288719405) (lf 9371900864724097204300) (lf 3288719405) (lf 3288719405)) (node (lf 133605361361107) (lf 7748380185467472363532) (lf 133605361361107) (lf 133605361361107)) (lf 13872528070710259286072)) (node (node (lf 113810124955783) (lf 1135039055815114819) (lf 113810124955783) (lf 113810124955783)) (node (lf 12416524441) (lf 1098966829160628236) (lf 12416524441) (lf 12416524441)) (node (lf 14564384921) (lf 891797393312530452) (lf 14564384921) (lf 14564384921)) (lf 3285391)) (node (node (lf 50029725442059) (lf 8043537106642709839900) (lf 50029725442059) (lf 50029725442059)) (node (lf 1548465) (lf 1157533967026012198) (lf 1548465) (lf 1548465)) (node (lf 8523604047) (lf 9076545771971115532324) (lf 8523604047) (lf 8523604047)) (lf 3195187)) (node (node (lf 160532187643941) (lf 9298276000423524368428) (lf 160532187643941) (lf 160532187643941)) (node (lf 14631403723) (lf 7453178234893030866952) (lf 14631403723) (lf 14631403723)) (lf 8523472943) (lf 3162479))) (node (node (node (lf 7379454317793767399556) (lf 1134999473396146216) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 16174686353) (lf 9298276019115222040654) (lf 16174686353) (lf 16174686353)) (node (lf 12544308438262711230546) (lf 9224470992137856385036) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 1702429936633724986)) (node (node (lf 79724190736521) (lf 7379517363785671557136) (lf 79724190736521) (lf 79724190736521)) (node (lf 1548349) (lf 1157540562485264398) (lf 1548349) (lf 1548349)) (node (lf 104576584825608357357961290) (lf 1107976775717404692) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3326221)) (node (node (lf 981886983818403986) (lf 8855274910680699322396) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 14295867525) (lf 945864784204152902) (lf 14295867525) (lf 14295867525)) (node (lf 106390194915959185433296928) (lf 7453376409769309945894) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3547567)) (node (node (lf 96218610196615) (lf 9372026949020989390894) (lf 96218610196615) (lf 96218610196615)) (node (lf 44535523139655) (lf 7748524298456525225992) (lf 44535523139655) (lf 44535523139655)) (lf 68727597867093) (lf 3342711))) (node (node (node (lf 9887797121271134789642) (lf 900818886352986164) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 1098981675520925860) (lf 141296773898254) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 12618104422856315822162) (lf 9002704740385986658318) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 139105067245789)) (node (node (lf 1243039680132481045) (lf 6641539518842936737816) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12684992669) (lf 135250735710228) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956933029675210) (lf 6125057707475405668378) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3473689)) (node (node (lf 990895282853224602) (lf 7600842271570151194654) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 118211393151111) (lf 1098993768604794962) (lf 118211393151111) (lf 118211393151111)) (node (lf 2900034) (lf 9224317901636362715206) (lf 2900034) (lf 2900034)) (lf 3277139)) (node (node (lf 12416524455) (lf 9371864823832450269238) (lf 12416524455) (lf 12416524455)) (node (lf 999913480378728646) (lf 7305550241306580729868) (lf 999913480378728646) (lf 999913480378728646)) (lf 1117027414004367540) (lf 3506557))))) (node (node (node (node (node (lf 1106053) (lf 3506559) (lf 1106053) (lf 1106053)) (node (lf 12416524425) (lf 8855401025763917086774) (lf 12416524425) (lf 12416524425)) (node (lf 999912930287337614) (lf 9224011624975863758860) (lf 999912930287337614) (lf 999912930287337614)) (lf 69827109511223)) (node (node (lf 95118293049477) (lf 1080962874132160564) (lf 95118293049477) (lf 95118293049477)) (node (lf 1499191) (lf 141296371138568) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 7453223274187839537166) (lf 135804250415303) (lf 135804250415303)) (lf 1153060609606779068)) (node (node (lf 14429708441) (lf 7379481339386699038744) (lf 14429708441) (lf 14429708441)) (node (lf 8523341883) (lf 1157516374034399258) (lf 8523341883) (lf 8523341883)) (node (lf 9224371956382669815962) (lf 9076536759274302636058) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3293467)) (node (node (lf 52228882915343) (lf 9150422816960100646942) (lf 52228882915343) (lf 52228882915343)) (node (lf 1035945575865442438) (lf 1157562557281550418) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1892519) (lf 9076897073632771997770) (lf 1892519) (lf 1892519)) (lf 3539285))) (node (node (node (lf 13355835527) (lf 810731500307120152) (lf 13355835527) (lf 13355835527)) (node (lf 12684992653) (lf 9371909862027747311674) (lf 12684992653) (lf 12684992653)) (node (lf 16174948557) (lf 9076491715581447454732) (lf 16174948557) (lf 16174948557)) (lf 140204310192311)) (node (node (lf 25840603750411) (lf 954876376337989699) (lf 25840603750411) (lf 25840603750411)) (node (lf 8120639541) (lf 725164211797442572) (lf 8120639541) (lf 8120639541)) (node (lf 8120901719) (lf 7748542316153569624078) (lf 8120901719) (lf 8120901719)) (lf 2105599)) (node (node (lf 10330573028833030774804) (lf 6715326497336932417564) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 516153) (lf 909817295487451172) (lf 516153) (lf 516153)) (node (lf 14832803997) (lf 9224281848650087874586) (lf 14832803997) (lf 14832803997)) (lf 3162407)) (node (node (lf 270367) (lf 7822230227550390878248) (lf 270367) (lf 270367)) (node (lf 1663051) (lf 693629111150739464) (lf 1663051) (lf 1663051)) (lf 1117024664419893416) (lf 3162467))) (node (node (node (lf 110511187370117) (lf 981870486714081308) (lf 110511187370117) (lf 110511187370117)) (node (lf 7583703081) (lf 9372062994310682837068) (lf 7583703081) (lf 7583703081)) (node (lf 1089990970954121427) (lf 9002902897670079692812) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 16712114393)) (node (node (lf 927837190414786694) (lf 5829873768000938803216) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 8254906427) (lf 88520215658510) (lf 8254906427) (lf 8254906427)) (node (lf 14564270233) (lf 1125984577425457172) (lf 14564270233) (lf 14564270233)) (lf 3416479)) (node (node (lf 10404369013426366930954) (lf 6715425576528734748700) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 2105529) (lf 1098969579348983846) (lf 2105529) (lf 2105529)) (node (lf 14967070879) (lf 9076689887159191650340) (lf 14967070879) (lf 14967070879)) (lf 3391797)) (node (node (lf 810742502202318980) (lf 8043618181331607306286) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 5167996941) (lf 6125057697579801018376) (lf 5167996941) (lf 5167996941)) (lf 925777) (lf 3309935))) (node (node (node (lf 5033287691) (lf 927836086473351212) (lf 5033287691) (lf 5033287691)) (node (lf 20535787574) (lf 9298140915524447191126) (lf 20535787574) (lf 20535787574)) (node (lf 134705007206611) (lf 891790796242714638) (lf 134705007206611) (lf 134705007206611)) (lf 1144052860663513306)) (node (node (lf 7674638256168252850312) (lf 8043708236831480463376) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8389107765) (lf 1157562552718147598) (lf 8389107765) (lf 8389107765)) (node (lf 138003542139083) (lf 1107994367903711252) (lf 138003542139083) (lf 138003542139083)) (lf 3440913)) (node (node (lf 51129237069845) (lf 9371864809538799108124) (lf 51129237069845) (lf 51129237069845)) (node (lf 1630279) (lf 1107994370789785670) (lf 1630279) (lf 1630279)) (node (lf 1826977) (lf 9076743931454231822374) (lf 1826977) (lf 1826977)) (lf 3424585)) (node (node (lf 1035927981128999046) (lf 9371765743541136310324) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 5302214671) (lf 9076707886164538376200) (lf 5302214671) (lf 5302214671)) (lf 1675405039931916340) (lf 3473785)))) (node (node (node (node (lf 9463472261) (lf 756683906732064784) (lf 9463472261) (lf 9463472261)) (node (lf 12483674284) (lf 9372062982216054931510) (lf 12483674284) (lf 12483674284)) (node (lf 5436465169) (lf 891789696731086860) (lf 5436465169) (lf 5436465169)) (lf 1684415537923153974)) (node (node (lf 774704907479523460) (lf 1080963973643788342) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 7986405415) (lf 1157516372826439688) (lf 7986405415) (lf 7986405415)) (node (lf 135804653068499) (lf 9224110705267177717774) (lf 135804653068499) (lf 135804653068499)) (lf 8523800671)) (node (node (lf 14429708435) (lf 8043591147639215128600) (lf 14429708435) (lf 14429708435)) (node (lf 4228243487) (lf 1157536165243994138) (lf 4228243487) (lf 4228243487)) (node (lf 6241869853) (lf 7748380193164053757978) (lf 6241869853) (lf 6241869853)) (lf 3473693)) (node (node (lf 86441664369572614550798350) (lf 8855364983772758523934) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1477229061188665352) (lf 1157562559697469558) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 16712081639) (lf 9224471030620763357266) (lf 16712081639) (lf 16712081639)) (lf 3473751))) (node (node (node (lf 1122313) (lf 711654507528044572) (lf 1122313) (lf 1122313)) (node (lf 4228243471) (lf 9371927876426256826426) (lf 4228243471) (lf 4228243471)) (node (lf 16174948497) (lf 7453223273088327909388) (lf 16174948497) (lf 16174948497)) (lf 9372063017957968232630)) (node (node (lf 9961593105863934074890) (lf 1144027563506122819) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 12416639157) (lf 1157516373094875148) (lf 12416639157) (lf 12416639157)) (node (lf 5973385241) (lf 9002956941965119864846) (lf 5973385241) (lf 5973385241)) (lf 3162371)) (node (node (lf 14563877001) (lf 8043492070646436053020) (lf 14563877001) (lf 14563877001)) (node (lf 96718788214909369626001440) (lf 945846090358997028) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1826911) (lf 9076897047244492931098) (lf 1826911) (lf 1826911)) (lf 3309863)) (node (node (lf 1319071) (lf 9371864816135868874792) (lf 1319071) (lf 1319071)) (node (lf 99739700883462732043010058) (lf 909801896485748744) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7583932461) (lf 3309923))) (node (node (node (lf 110512261177481) (lf 1144000075715338268) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879702673) (lf 9150548944137946316878) (lf 11879702673) (lf 11879702673)) (node (lf 1089990970954113170) (lf 9002920912068589207564) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 2056315)) (node (node (lf 26939175854093) (lf 7600770206279531741200) (lf 26939175854093) (lf 26939175854093)) (node (lf 16845873339) (lf 747686058359308302) (lf 16845873339) (lf 16845873339)) (node (lf 51133398212635) (lf 945846087204503572) (lf 51133398212635) (lf 51133398212635)) (lf 3547567)) (node (node (lf 120409073885339) (lf 8043591149838238384156) (lf 120409073885339) (lf 120409073885339)) (node (lf 9445588753034933305504) (lf 1125991177113255974) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587343) (lf 9076707901557701165092) (lf 17114587343) (lf 17114587343)) (lf 3506491)) (node (node (lf 98967590576260) (lf 7896134300734210031662) (lf 98967590576260) (lf 98967590576260)) (node (lf 14832738507) (lf 9002749773083725561864) (lf 14832738507) (lf 14832738507)) (lf 16846332147) (lf 3277173))) (node (node (node (lf 24740957921293) (lf 1135001672419401772) (lf 24740957921293) (lf 24740957921293)) (node (lf 7852171301) (lf 9298239996915272777818) (lf 7852171301) (lf 7852171301)) (node (lf 1098999269854716114) (lf 1107963581577723918) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 1144052310303523002)) (node (node (lf 14161240211) (lf 9372026932528314974224) (lf 14161240211) (lf 14161240211)) (node (lf 12685107381) (lf 141298384551956) (lf 12685107381) (lf 12685107381)) (node (lf 122610245066907) (lf 1107996566926999572) (lf 122610245066907) (lf 122610245066907)) (lf 3178773)) (node (node (lf 85837127663781805736280084) (lf 9371927859933582409756) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1468216364308684866) (lf 945866983227408458) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1810593) (lf 9224480013630762303526) (lf 1810593) (lf 1810593)) (lf 3244363)) (node (node (lf 22542605918217) (lf 9298086853637220974644) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912858300615) (lf 9224317867551502254088) (lf 114912858300615) (lf 114912858300615)) (lf 139104664576213) (lf 3219847)))) (node (node (node (node (lf 1155205) (lf 819734301515366416) (lf 1155205) (lf 1155205)) (node (lf 1417261) (lf 9371864826031473524794) (lf 1417261) (lf 1417261)) (node (lf 7583965257) (lf 1107962482066096140) (lf 7583965257) (lf 7583965257)) (lf 140204444672215)) (node (node (lf 918828892453707908) (lf 981886979388497978) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16577405111) (lf 1098966828892192776) (lf 16577405111) (lf 16577405111)) (node (lf 16577650899) (lf 9002758783581515202574) (lf 16577650899) (lf 16577650899)) (lf 9445881521099733975230)) (node (node (lf 14429905031) (lf 8043618169236979400728) (lf 14429905031) (lf 14429905031)) (node (lf 12819325087) (lf 1107974029354909722) (lf 12819325087) (lf 12819325087)) (node (lf 6241755165) (lf 7453376403172240179226) (lf 6241755165) (lf 6241755165)) (lf 3490079)) (node (node (lf 14966579355) (lf 8043744273325080887326) (lf 14966579355) (lf 14966579355)) (node (lf 1646791) (lf 9076428662987640897544) (lf 1646791) (lf 1646791)) (lf 16712081609) (lf 3318163))) (node (node (node (lf 40134926082057) (lf 810733699330375708) (lf 40134926082057) (lf 40134926082057)) (node (lf 11745419407) (lf 9372026963314640552008) (lf 11745419407) (lf 11745419407)) (node (lf 1522266157712302146) (lf 9224110704167666089996) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 2039929)) (node (node (lf 96217938927759) (lf 1135024762163740739) (lf 96217938927759) (lf 96217938927759)) (node (lf 12416622761) (lf 909804099200434188) (lf 12416622761) (lf 12416622761)) (node (lf 14564384981) (lf 9224480000436622770190) (lf 14564384981) (lf 14564384981)) (lf 3227907)) (node (node (lf 32437673631771) (lf 9371657643955939688476) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564833) (lf 1125990077601628196) (lf 1564833) (lf 1564833)) (node (lf 6376054863) (lf 7453232293481722200100) (lf 6376054863) (lf 6376054863)) (lf 3522857)) (node (node (lf 1351717) (lf 8043618180232095678508) (lf 1351717) (lf 1351717)) (node (lf 120410416455883) (lf 1125974681820758024) (lf 120410416455883) (lf 120410416455883)) (lf 8523751503) (lf 3244397))) (node (node (node (lf 7379454313395251101828) (lf 774711499381112872) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16174686381) (lf 9371927887421373104206) (lf 16174686381) (lf 16174686381)) (node (lf 51132995624981) (lf 9076743917160580661260) (lf 51132995624981) (lf 51132995624981)) (lf 69827243499579)) (node (node (lf 82209907429036952849072140) (lf 7379481334988652527632) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 138001528610971) (lf 909815644944941070) (lf 138001528610971) (lf 138001528610971)) (node (lf 50033349713947) (lf 909818389160312852) (lf 50033349713947) (lf 50033349713947)) (lf 3244301)) (node (node (lf 837756402579759250) (lf 7379535384781250838556) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 14295867593) (lf 909835985037639750) (lf 14295867593) (lf 14295867593)) (node (lf 761945) (lf 9224317882944665042980) (lf 761945) (lf 761945)) (lf 3440961)) (node (node (lf 161631833489447) (lf 9150548926545760272430) (lf 161631833489447) (lf 161631833489447)) (node (lf 14832738445) (lf 7748380183268449107976) (lf 14832738445) (lf 14832738445)) (lf 16846315731) (lf 3252619))) (node (node (node (lf 9887652997286160605194) (lf 1080959575597277230) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 134702591025317) (lf 9372063014101892137072) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426781003847) (lf 7305604285601620901902) (lf 65426781003847) (lf 65426781003847)) (lf 8389566557)) (node (node (lf 46732801187861) (lf 6862891440528599253016) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685058221) (lf 115459526115348) (lf 12685058221) (lf 12685058221)) (node (lf 120410684874907) (lf 1126015363751493652) (lf 120410684874907) (lf 120410684874907)) (lf 3326229)) (node (node (lf 121506572230797) (lf 6862963501421172195358) (lf 121506572230797) (lf 121506572230797)) (node (lf 127007486189767) (lf 1107996569813041226) (lf 127007486189767) (lf 127007486189767)) (node (lf 2105553) (lf 9224281872839343685702) (lf 2105553) (lf 2105553)) (lf 3391821)) (node (node (lf 92919941079177) (lf 8043618185729653817398) (lf 92919941079177) (lf 92919941079177)) (node (lf 113813078204559) (lf 5682236762817187397644) (lf 113813078204559) (lf 113813078204559)) (lf 139104664330421) (lf 3375485)))) (node (node (node (node (lf 11208302727) (lf 1080943082922860560) (lf 11208302727) (lf 11208302727)) (node (lf 11879686309) (lf 8043735281518988918842) (lf 11879686309) (lf 11879686309)) (node (lf 14027448521) (lf 7305604284502109274124) (lf 14027448521) (lf 14027448521)) (lf 140204310421719)) (node (node (lf 43431850270731) (lf 1144024264971190339) (lf 43431850270731) (lf 43431850270731)) (node (lf 1107989974287311014) (lf 1157562552315494408) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 9076798002144061571270) (lf 7748524301755060109326) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1056895)) (node (node (lf 963870386017157254) (lf 9372026936926361485336) (lf 963870386017157254) (lf 963870386017157254)) (node (lf 17114325175) (lf 1157516374705487908) (lf 17114325175) (lf 17114325175)) (node (lf 16980353243) (lf 9224263834251578359834) (lf 16980353243) (lf 16980353243)) (lf 3227941)) (node (node (lf 14966579343) (lf 9371927861033094037534) (lf 14966579343) (lf 14966579343)) (node (lf 13490512009) (lf 7305550239107557474312) (lf 13490512009) (lf 13490512009)) (lf 136355549855944) (lf 3473761))) (node (node (node (lf 84122371432581) (lf 918820090991370268) (lf 84122371432581) (lf 84122371432581)) (node (lf 3288719377) (lf 9371909871923351961676) (lf 3288719377) (lf 3288719377)) (node (lf 120410819158163) (lf 9002758782482003574796) (lf 120410819158163) (lf 120410819158163)) (lf 13872528070710125068344)) (node (node (lf 113811198697607) (lf 1144046255204073539) (lf 113811198697607) (lf 113811198697607)) (node (lf 16711622825) (lf 1107974028415385612) (lf 16711622825) (lf 16711622825)) (node (lf 14564368585) (lf 909811792090447892) (lf 14564368585) (lf 14564368585)) (lf 3293443)) (node (node (lf 50031738724379) (lf 6862963500321660567580) (lf 50031738724379) (lf 50031738724379)) (node (lf 1548449) (lf 909818394999078950) (lf 1548449) (lf 1548449)) (node (lf 8523603999) (lf 9224119724561060380708) (lf 8523603999) (lf 8523603999)) (lf 3227955)) (node (node (lf 160532187676709) (lf 9372080991117006307372) (lf 160532187676709) (lf 160532187676709)) (node (lf 14631420107) (lf 7748326140072920563720) (lf 14631420107) (lf 14631420107)) (lf 201219084517454) (lf 3211631))) (node (node (node (lf 1006739467) (lf 783720897659125804) (lf 1006739467) (lf 1006739467)) (node (lf 3959873589) (lf 9372062995410194464846) (lf 3959873589) (lf 3959873589)) (node (lf 12544308438262711230484) (lf 9224479999337111142412) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 139105067229371)) (node (node (lf 114908697059469) (lf 9371765723749927010320) (lf 114908697059469) (lf 114908697059469)) (node (lf 4094124077) (lf 1098966829294845966) (lf 4094124077) (lf 4094124077)) (node (lf 104576584825608357357895706) (lf 1125991174495322132) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3162383)) (node (node (lf 981886983952621714) (lf 9150422815860589019164) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 14228750536) (lf 945864782056669254) (lf 14228750536) (lf 14228750536)) (node (lf 1827037) (lf 7748524314949199642662) (lf 1827037) (lf 1827037)) (lf 3211591)) (node (node (lf 127005338427527) (lf 9298276001523035996206) (lf 127005338427527) (lf 127005338427527)) (node (lf 5436465227) (lf 9002902895471056437256) (lf 5436465227) (lf 5436465227)) (lf 68727597867061) (lf 3375481))) (node (node (node (lf 95117487743109) (lf 918833285130903604) (lf 95117487743109) (lf 95117487743109)) (node (lf 134153036562613) (lf 88521021857818) (lf 134153036562613) (lf 134153036562613)) (node (lf 12618104422856315822150) (lf 9076491716680959082510) (lf 12618104422856315822150) (lf 12618104422856315822150)) (lf 139105067245757)) (node (node (lf 1243039680132513813) (lf 6862900447727854010392) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 16980091053) (lf 141303753916436) (lf 16980091053) (lf 16980091053)) (node (lf 8191345281055680184474) (lf 7305649328194964455450) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3490073)) (node (node (lf 8117414157133615939724) (lf 7822230222052832739358) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1035945575865450695) (lf 1157559258746617938) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1990887) (lf 9224471024023693590598) (lf 1990887) (lf 1990887)) (lf 3293523)) (node (node (lf 11342766217) (lf 7896134305132256542774) (lf 11342766217) (lf 11342766217)) (node (lf 8191291231262545068174) (lf 7453124193896525578252) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1135041812513849524) (lf 3539325))))) (node (node (node (node (node (lf 1204357) (lf 3539327) (lf 1204357) (lf 1204357)) (node (lf 6789194545579406164104) (lf 9298140897932261146678) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1712209) (lf 693631310173995020) (lf 1712209) (lf 1712209)) (lf 66528440148023)) (node (node (lf 112710479093893) (lf 1135006070465912884) (lf 112710479093893) (lf 112710479093893)) (node (lf 3825655847) (lf 693629111620550664) (lf 3825655847) (lf 3825655847)) (node (lf 14564384967) (lf 7748371179367729233934) (lf 14564384967) (lf 14564384967)) (lf 1153060609204125884)) (node (node (lf 14429659271) (lf 7527055291976643887128) (lf 14429659271) (lf 14429659271)) (node (lf 4228309039) (lf 891801247240732698) (lf 4228309039) (lf 4228309039)) (node (lf 6241869909) (lf 9224110711864247484442) (lf 6241869909) (lf 6241869909)) (lf 3326235)) (node (node (lf 52231030431771) (lf 9297996769550045495326) (lf 52231030431771) (lf 52231030431771)) (node (lf 1646665) (lf 1108019659557224564) (lf 1646665) (lf 1646665)) (node (lf 16577781959) (lf 9224471026222716846154) (lf 16577781959) (lf 16577781959)) (lf 3359063))) (node (node (node (lf 1368199) (lf 837753098071392280) (lf 1368199) (lf 1368199)) (node (lf 846773498580074636) (lf 8855419042361449857082) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027432081) (lf 9224065668171392303116) (lf 14027432081) (lf 14027432081)) (lf 135805189939383)) (node (node (lf 43433863536651) (lf 963883575726948419) (lf 43433863536651) (lf 43433863536651)) (node (lf 3825541145) (lf 738678858970333196) (lf 3825541145) (lf 3825541145)) (node (lf 5973401625) (lf 9002920913168100835342) (lf 5973401625) (lf 5973401625)) (lf 2105597)) (node (node (lf 10330573028833030774792) (lf 6862900449926877265948) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 516145) (lf 1157536165915082788) (lf 516145) (lf 516145)) (node (lf 16980353229) (lf 9002956948562189631514) (lf 16980353229) (lf 16980353229)) (lf 3211559)) (node (node (lf 270365) (lf 7379517376979811090472) (lf 270365) (lf 270365)) (node (lf 50033081294923) (lf 738665108095533064) (lf 50033081294923) (lf 50033081294923)) (lf 136355549610152) (lf 3195235))) (node (node (node (lf 110512261111941) (lf 1080949679992627228) (lf 110512261111941) (lf 110512261111941)) (node (lf 7583703057) (lf 9372081008709192351820) (lf 7583703057) (lf 7583703057)) (node (lf 981902380739747986) (lf 9076689873965052117004) (lf 981902380739747986) (lf 981902380739747986)) (lf 16712114361)) (node (node (lf 927837191354318991) (lf 6641530507245635469328) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8254873627) (lf 141296773791758) (lf 8254873627) (lf 8254873627)) (node (lf 16711884953) (lf 747687700647411732) (lf 16711884953) (lf 16711884953)) (lf 3449251)) (node (node (lf 10404369013426501148682) (lf 7379508363183486566428) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1450145) (lf 1157559255793827878) (lf 1450145) (lf 1450145)) (node (lf 14967038159) (lf 9224263839749136498724) (lf 14967038159) (lf 14967038159)) (lf 3359031)) (node (node (lf 98967590600869) (lf 9297996778346138517550) (lf 98967590600869) (lf 98967590600869)) (node (lf 12249052440094493458444) (lf 7305649318299359805448) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 16174948529) (lf 3342703))) (node (node (node (lf 5033385995) (lf 954857684640227372) (lf 5033385995) (lf 5033385995)) (node (lf 1482805) (lf 9371927891819419615318) (lf 1482805) (lf 1482805)) (node (lf 16443416787) (lf 909805195020632078) (lf 16443416787) (lf 16443416787)) (lf 1144052860663513274)) (node (node (lf 7674638256168252833928) (lf 9150512881256066826256) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4094009373) (lf 88521021014036) (lf 4094009373) (lf 4094009373)) (node (lf 121510733373595) (lf 1126008766681628692) (lf 121510733373595) (lf 121510733373595)) (lf 3457297)) (node (node (lf 33537051025421) (lf 8855419025868775440412) (lf 33537051025421) (lf 33537051025421)) (node (lf 47834058006599) (lf 1157560357452955718) (lf 47834058006599) (lf 47834058006599)) (node (lf 1810649) (lf 9224317884044176670758) (lf 1810649) (lf 1810649)) (lf 3457353)) (node (node (lf 1035927981531652230) (lf 8043618184630142189620) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6375989319) (lf 9224281838754483224584) (lf 6375989319) (lf 6375989319)) (lf 1675407238955171892) (lf 3506553)))) (node (node (node (node (lf 11074084997) (lf 774698305241579536) (lf 11074084997) (lf 11074084997)) (node (lf 1425580) (lf 9372080996614564446262) (lf 1425580) (lf 1425580)) (node (lf 5436448841) (lf 909804095509004300) (lf 5436448841) (lf 5436448841)) (lf 1684412239320891446)) (node (node (lf 918820095555379332) (lf 1116992771199623222) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11437512784544570728486) (lf 1157533965012746248) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 14967038163) (lf 7305658328797149446158) (lf 14967038163) (lf 14967038163)) (lf 115457138711704186634616894)) (node (node (lf 14429905043) (lf 7379517368183718068248) (lf 14429905043) (lf 14429905043)) (node (lf 8523341855) (lf 945844442769276954) (lf 8523341855) (lf 8523341855)) (node (lf 8389369941) (lf 9002758790178584969242) (lf 8389369941) (lf 8389369941)) (lf 3359007)) (node (node (lf 10551960982613844549646) (lf 9150512888952648220702) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1477229061658451976) (lf 6051162634893771505672) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 16175128777) (lf 9224480037820018114642) (lf 16175128777) (lf 16175128777)) (lf 3539287))) (node (node (node (lf 22541666230281) (lf 756690503801831452) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879702695) (lf 9372026955618059157562) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 7748371178268217606156) (lf 1728595) (lf 1728595)) (lf 9150697582724241866934)) (node (node (lf 9961593105864873598986) (lf 1135023662652096579) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12416639145) (lf 891801246301208588) (lf 12416639145) (lf 12416639145)) (node (lf 8120901705) (lf 9076743918260092289038) (lf 8120901705) (lf 8120901705)) (lf 3187075)) (node (node (lf 14564139161) (lf 8855148809891132719132) (lf 14564139161) (lf 14564139161)) (node (lf 1564861) (lf 1098968479837356068) (lf 1564861) (lf 1564861)) (node (lf 6376087639) (lf 9224470999834437779482) (lf 6376087639) (lf 6376087639)) (lf 3326247)) (node (node (lf 1319069) (lf 9372026945722454507560) (lf 1319069) (lf 1319069)) (node (lf 12175202411205714526218) (lf 945830694041583624) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 8389238829) (lf 3342691))) (node (node (node (lf 110512261243017) (lf 837756396606275614) (lf 110512261243017) (lf 110512261243017)) (node (lf 16174686383) (lf 9298122896727891165262) (lf 16174686383) (lf 16174686383)) (node (lf 1744981) (lf 9076707888363561631756) (lf 1744981) (lf 1744981)) (lf 69827377979483)) (node (node (lf 44531361898509) (lf 8043492064049366286352) (lf 44531361898509) (lf 44531361898509)) (node (lf 138001394393243) (lf 1157516373229092878) (lf 138001394393243) (lf 138001394393243)) (node (lf 52232909905995) (lf 1098968476816801812) (lf 52232909905995) (lf 52232909905995)) (lf 3383707)) (node (node (lf 102815008776339) (lf 9371756723147742019612) (lf 102815008776339) (lf 102815008776339)) (node (lf 581699) (lf 1157562554328760358) (lf 581699) (lf 581699)) (node (lf 14966972575) (lf 9224281854147646013476) (lf 14966972575) (lf 14966972575)) (lf 3350935)) (node (node (lf 1368103) (lf 9150512897748741242926) (lf 1368103) (lf 1368103)) (node (lf 13758980237) (lf 9076536749378697986056) (lf 13758980237) (lf 13758980237)) (lf 16443662547) (lf 3309941))) (node (node (node (lf 42333143965709) (lf 1144008871808360492) (lf 42333143965709) (lf 42333143965709)) (node (lf 7852171285) (lf 9372026973210245202010) (lf 7852171285) (lf 7852171285)) (node (lf 1761367) (lf 1125977980355641358) (lf 1761367) (lf 1761367)) (lf 2072701)) (node (node (lf 29139004497941) (lf 9372080975723843518480) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685107373) (lf 108862456250388) (lf 12685107373) (lf 12685107373)) (node (lf 138003676356811) (lf 1126010965704917012) (lf 138003676356811) (lf 138003676356811)) (lf 3227925)) (node (node (lf 85837127663781805736280076) (lf 9372026939125384740892) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1468220762355195970) (lf 1157540566511796298) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1777873) (lf 7748542346939895201862) (lf 1777873) (lf 1777873)) (lf 3260747)) (node (node (lf 10920724719606218145800) (lf 9298239976024551850036) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 114912858300559) (lf 9076897037348888281096) (lf 114912858300559) (lf 114912858300559)) (lf 139104933028053) (lf 3244411)))) (node (node (node (node (lf 1351813) (lf 837748700024881168) (lf 1351813) (lf 1351813)) (node (lf 3288702989) (lf 8043708259921224646714) (lf 3288702989) (lf 3288702989)) (node (lf 5436416017) (lf 1125976880844013580) (lf 5436416017) (lf 5436416017)) (lf 140204444672183)) (node (node (lf 7527046286980976582788) (lf 1116994970222878778) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12819292327) (lf 1157559253780561928) (lf 12819292327) (lf 12819292327)) (node (lf 135804653068487) (lf 9076545759876487626766) (lf 135804653068487) (lf 135804653068487)) (lf 1153061709118423230)) (node (node (lf 819742003801768070) (lf 8043699234030272217112) (lf 819742003801768070) (lf 819742003801768070)) (node (lf 17114325179) (lf 1157560354500165658) (lf 17114325179) (lf 17114325179)) (node (lf 8389369885) (lf 7748524308352129875994) (lf 8389369885) (lf 8389369885)) (lf 3522847)) (node (node (lf 122606218076303) (lf 8855419026968287068190) (lf 122606218076303) (lf 122606218076303)) (node (lf 13490512009) (lf 9224002615577585745928) (lf 13490512009) (lf 13490512009)) (lf 16712081577) (lf 3375457))) (node (node (node (lf 1188989886728896521) (lf 819740898585133084) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 12819226767) (lf 9372081006510169096264) (lf 12819226767) (lf 12819226767)) (node (lf 1522266157846519874) (lf 7305658327697637818380) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 66528440393817)) (node (node (lf 113810124972175) (lf 1144031961552699459) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416622745) (lf 945844441829752844) (lf 12416622745) (lf 12416622745)) (node (lf 14564384969) (lf 738675003700232212) (lf 14564384969) (lf 14564384969)) (lf 3252619)) (node (node (lf 50029859676187) (lf 6641584557038233780252) (lf 50029859676187) (lf 50029859676187)) (node (lf 2105535) (lf 1157562554194542628) (lf 2105535) (lf 2105535)) (node (lf 8523604055) (lf 7748380198661611896868) (lf 8523604055) (lf 8523604055)) (lf 3391789)) (node (node (lf 1315079681447624741) (lf 9371864818334892130348) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 119860593524939) (lf 6125012661583527231496) (lf 119860593524939) (lf 119860593524939)) (lf 8523751471) (lf 3309933))) (node (node (node (lf 7379454317793297612932) (lf 810740296400142376) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11879653521) (lf 9150666037728258162766) (lf 11879653521) (lf 11879653521)) (node (lf 64327135158293) (lf 9224317869750525509644) (lf 64327135158293) (lf 64327135158293)) (lf 1702429936701104218)) (node (node (lf 82209907429036952849072136) (lf 7895990169053459496976) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16845856923) (lf 1157536164438687758) (lf 16845856923) (lf 16845856923)) (node (lf 67626072694811) (lf 945847186716147732) (lf 67626072694811) (lf 67626072694811)) (lf 3260685)) (node (node (lf 981871590655615122) (lf 7822257242551085383708) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 13758963845) (lf 1157536168196784198) (lf 13758963845) (lf 13758963845)) (node (lf 1056857) (lf 9076897052742051069988) (lf 1056857) (lf 1056857)) (lf 3506497)) (node (node (lf 161631833538599) (lf 9371909855430677545006) (lf 161631833538599) (lf 161631833538599)) (node (lf 990906280989769868) (lf 9002758780282980319240) (lf 990906280989769868) (lf 990906280989769868)) (lf 1126035163149394130) (lf 3277175))) (node (node (node (lf 9887797112474236461066) (lf 1135002771931029550) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 134702859460773) (lf 9372081028500401651824) (lf 134702859460773) (lf 134702859460773)) (node (lf 103367511432038939215151174) (lf 7453178238191565750286) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 8389566525)) (node (node (lf 1243022086335823893) (lf 7526974227183351070744) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 12685058205) (lf 134151224066068) (lf 12685058205) (lf 12685058205)) (node (lf 138003407855771) (lf 1108019656671526932) (lf 138003407855771) (lf 138003407855771)) (lf 3408153)) (node (node (lf 846764701413228684) (lf 8043555122140730982430) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 113812943986823) (lf 1157560357721391178) (lf 113812943986823) (lf 113812943986823)) (node (lf 1712289) (lf 9002956972751445442630) (lf 1712289) (lf 1712289)) (lf 3195219)) (node (node (lf 11342766245) (lf 9297996782744185028662) (lf 11342766245) (lf 11342766245)) (node (lf 122609439694991) (lf 6051171644292049518604) (lf 122609439694991) (lf 122609439694991)) (lf 1135043461982863572) (lf 3391869)))) (node (node (node (node (lf 13355786375) (lf 1134986279256612880) (lf 13355786375) (lf 13355786375)) (node (lf 11879686285) (lf 9371900854828492554298) (lf 11879686285) (lf 11879686285)) (node (lf 16174948559) (lf 7453178237092054122508) (lf 16174948559) (lf 16174948559)) (lf 135805995245751)) (node (node (lf 25840603766799) (lf 1080976068271767619) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825655833) (lf 725157614727577612) (lf 3825655833) (lf 3825655833)) (node (lf 1777753) (lf 9002902898769591320590) (lf 1777753) (lf 1777753)) (lf 1056893)) (node (node (lf 963870386419859590) (lf 9372080980121890029592) (lf 963870386419859590) (lf 963870386419859590)) (node (lf 12819226783) (lf 891802890870751265) (lf 12819226783) (lf 12819226783)) (node (lf 14832853149) (lf 7748542322750639390746) (lf 14832853149) (lf 14832853149)) (lf 3260709)) (node (node (lf 14966841503) (lf 9372026940224896368670) (lf 14966841503) (lf 14966841503)) (node (lf 1712329) (lf 7453124191697502322696) (lf 1712329) (lf 1712329)) (lf 136355549855912) (lf 3490145))) (node (node (node (lf 92918464454789) (lf 927827290380328988) (lf 92918464454789) (lf 92918464454789)) (node (lf 3288702993) (lf 9371927886321861476428) (lf 3288702993) (lf 3288702993)) (node (lf 133605361377491) (lf 9224119711366920847372) (lf 133605361377491) (lf 133605361377491)) (lf 16712130805)) (node (node (lf 113811198828687) (lf 1144052852273938499) (lf 113811198828687) (lf 113811198828687)) (node (lf 16711622809) (lf 1157560353560641548) (lf 16711622809) (lf 16711622809)) (node (lf 16711885013) (lf 945840589646282772) (lf 16711885013) (lf 16711885013)) (lf 3318163)) (node (node (lf 50031738740763) (lf 8043555121041219354652) (lf 50031738740763) (lf 50031738740763)) (node (lf 2105533) (lf 1157536166049300518) (lf 2105533) (lf 2105533)) (node (lf 14967070935) (lf 7453376408669798318116) (lf 14967070935) (lf 14967070935)) (lf 3277107)) (node (node (lf 99517413531813) (lf 7600878309163263246382) (lf 99517413531813) (lf 99517413531813)) (node (lf 1679437) (lf 9002704737087451774984) (lf 1679437) (lf 1679437)) (lf 201218144714798) (lf 3244399))) (node (node (node (lf 1812045835) (lf 810742495423397932) (lf 1812045835) (lf 1812045835)) (node (lf 168229171806260) (lf 9372081009808703979598) (lf 168229171806260) (lf 168229171806260)) (node (lf 14564368595) (lf 693632409685622798) (lf 14564368595) (lf 14564368595)) (lf 139105067032763)) (node (node (lf 6493974569610265067656) (lf 8043618164838932889616) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 4094124061) (lf 1107974028549603342) (lf 4094124061) (lf 4094124061)) (node (lf 121510733439179) (lf 909835981346619412) (lf 121510733439179) (lf 121510733439179)) (lf 3211535)) (node (node (lf 1286173) (lf 9297996768450533867548) (lf 1286173) (lf 1286173)) (node (lf 13691846788) (lf 1157540566243360838) (lf 13691846788) (lf 13691846788)) (node (lf 1827033) (lf 9002902911963730853926) (lf 1827033) (lf 1827033)) (lf 3260743)) (node (node (lf 819750800968704134) (lf 9372062977818008420398) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 5302214727) (lf 9076689871766028861448) (lf 5302214727) (lf 5302214727)) (lf 66528305913909) (lf 3408249))) (node (node (node (lf 112709673787525) (lf 927840484519862324) (lf 112709673787525) (lf 112709673787525)) (node (lf 134152768102564) (lf 141303619682337) (lf 134152768102564) (lf 134152768102564)) (node (lf 12618104422856248672326) (lf 9224065669270903930894) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 1153060609606975708)) (node (node (lf 10671562899) (lf 8043492068447412797464) (lf 10671562899) (lf 10671562899)) (node (lf 16980091037) (lf 137449758998548) (lf 16980091037) (lf 16980091037)) (node (lf 9224371956933029675162) (lf 7453223280784909303834) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3162395)) (node (node (lf 990895282853224588) (lf 8043591150937750011934) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 963883583378350214) (lf 1108000967859552338) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1982694) (lf 9002956974950468698186) (lf 1982694) (lf 1982694)) (lf 3342675)) (node (node (lf 11879653541) (lf 8855364996966898057270) (lf 11879653541) (lf 11879653541)) (node (lf 936862535504150670) (lf 7748272099076415275020) (lf 936862535504150670) (lf 936862535504150670)) (lf 1135043461982617780) (lf 3359103))))))
set_option maxRecDepth 524288 in
private def p29843 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a6e2b8834b068a006c0984e998ad60d2c19f817e9d2f0cfc19b825f05b13a561358af89d1717547454e9386a201941d74e9187be2daa3bdc4370d73000c3bd87c30d713a3e0c881569d1b36f40eb4e8b8d4e1a9433284f704bd38c63978e3106dd3a2624983849d0f03b40054e8584e206f2741c6a50a9a15e2740c251037e081a73fc4a50d420a841838607065a18ec73087549cfb158c20141498292002a73dc1af02f5396e72d855a9cf3156c34787ff0f2d39de73484fc9ceb17342bf4e73897a11b2733c41d0a8239bc7338579076a39c625e83629cdf146428d83629cdb0ed41fe4e6b8ea60cb2733c41d1cce15e2734c447089217542804e6787260ff2732c377001518b6316857d0c61398e36687a29cc31b1c3f04e5f8ab61c2c3fc87989cbb0cb410d87530ff21cda72dc7990ff21e023cfc6cb0f3e156a3ffc8010ffd2cde1da84fc9553355426a8d4e8e031f543804aa795522a9c1a64b35966a2cdc1a64e598b3617da72bc5d10afd39560df82f504f5394e2c2857e9ca31db43bc4e4f8f2a1fca726cd930ed5392e05786e18e521f54370474b90021d2a724c7791c8f1f543f74e45872a0df2721c22301191e1e40087868f631fac3d84e419b7a074a71fc6ab0d4e1a944f089db0b52272a71ec01b1c4938ee1a4833f002e00541134e399c520db271bc7950ec11ad635a87009c6b0ecc6e0836c8d871b0c3974e338e5e0dc4718c6c30ec538be1a98e1c8dbf1fb436f4e2d892600a40904e019c02075a6fac28d1bea37b2715c34f0d561aa42ce859f070e07a41b681d31c531d843ca872c8d771cfc35d8e278d72000a712c0110015387e1a98e1e9c470064710c0eb0015387e23a8e1d86e210dc446c75d0fda1dda3b6c7d50ed9097e35386a504be19a433285cd0ba2175444646ad8d5a000a446c2c1066e073c1a2829d0d561a9470e8b81051a223270ec2c11c3a387c1468b889c3f0d4c1468dd915f938761608e1c9c3716ac4d947238d861c8a6d8c015079e0d8a6ccc35308692df602f8dac93770d1419f827c8ddb000c6d881bc8d5f1fac376425f8d5e132435386a51b3215f433382c113761afc5be825f051a16045c0488b80be05840a2425f8afa1a9c35485f904ce097c39d86b30e4e1d742c0888a93ff16ec2db89fe9117073c1a28337053a222a35fc57d0d521a9c1a986bf086e10d4237844f0bee386c70ec2650e7e1aec3d583530af5386e35486a5050a0a343168b888d7f15f435486a70efa1afc3a0826504c60a3413385f90b022e2270cc46f086d385e1468475164d381600d800a94b70d4c2ee85db04c6224421a4a438f2a1df24ddc2c11c0a0d4c6f289ba93bb09f44f949bb858215ac2b184fd09921aac35486a70d4a098c70b8e1914e629e42db85b513ba296c10483b5137616b45214e1986a6177c70a4e139c2615ea70bc3530bc238562bd84351c271eac708c7c30ef538162c08e049c1f1d743598e0b8f4e15ea702c1cf068a0cdc14e8b81051a099439d86b30e4e1d74445c6ab0d521a942b885630b0612745af888b03aa075c0f485a7070e0db42dc85bb14153666357856b0ac613f40e78571068a0cdc2bf85cd0ba2198c14e8d9917020a34705849d11160a347024e0b839e0cdc1a48e0b07ea383611c82129c170e547044a098d561aa43528a0d141216d45004e0980520e02703c3950b3936666cc83531c0b15ec3d386b304261c9c701c22903ad36f62bd87270fda1e9a6ccc35309920a345c48aeb0d761dec21a845715f92c9e1a9843704ca22463be87950e81223e11581d691171aa43528353111e2244445860317011abe26481cf0d4e1a941a283370baa13cc33382c10d5e2c9c14e8dbd1c0522366fd8265111a224439d85b71b31380e6c88e031bf62dda701ce031bf62c5a701c0671b8a0ecc6fd83df16cd37ee1468dd58af637541324b73802a002a593c6a90d4a125431446af8baa13cc35386a50cce2c9c2b5857505821abc5b983d71bf5380639386b30e7609926ffc0f315f137f607584489bf7005c6fd859306bd37ee1a2833f04fa37e600b81ca964f1aa43538b269bef058407e4df583ae37ce6c9873a9be309846f7c73b1bc71acc39381d496e71aa43538345067e004c11181cd04fa2c9e23385f68d5f0d1419f8de304f61abc5b98b270b022e246f6c28d04c92c9e1a88de495d71eac2bd46af8d561a9c5758b2704da377c39c873f0d5e1aec38c87ab0af6221444385ab03792bae1a8857b0f561aec39f8dd91bbe2baa6f5c7391bd31fac38c4de79bbe37966ea857a9bc71aa43538345067e378613c85f89bbf09b413146d38fd61b4a6eec3510d6d376e6ca876c9bb309bc6ebc57b04c637563d58dd38f861cfa35ac7d50d69277e30489de9ba3181c52e4dcf9b8a0eca6e6c3b31b971e543b84dc9804a002a35bc3b10eda1adc6e3c6b5000537166ce876c9b870dc46e0cd9f0ed536fe1a8857a9b7b15c41a5834501d600a42498383023a002c6ddc045026136966d287269b7315ec3d68db78d7e1af40014db58042002a6d9c0031b631c643f586ac9b5f019c10c83c51b5b058403d4dab8032002a6d4c3711b4f1d746d2c6b30d631ac40014da38af60dc46d0c7a71b3f1fb43ae4d9d8d6e366e3d4857a9b331acc39381d69b2f124c2264d958faa1ea26c9c7ed0e4d36461a7835116ad) (ReplayFast.packedGroup 6 0x1a9435588ed0d5229d43a4891d096606a403486a714ee1a6c52c8e9513b6028c11e8ad301aa0f9c1ef86e715ae1b241e7879d0072144c2ad4e9586920cdc732c1db0471034e35286ab11da00240028749123a06a403489af005e090c00d86b31d2a1b1c37280d901a6103404c8a591cca104a74ac02f0d4a1aa43558a75055612cc0d48eaa9cbf06a409480d90df21f8c37244138d4a1aac2ba8349069603944768563081a104c52c8039079e0ff23a4ce9b1d2a1b3635586a50d4e29dc3548a750d3603fc72f8103020203ac074899f12de29ac39a862d094a181c1508309162e2e0409b813514b628bc31c8e970fd20a3c36687489d2b39fc005480190021d1a73fc57106960d1400681309cbf15ac1a5833f01d205ea71fc1a7026e14cc71dce5f02dd386e3f38dff8f421bf26f0c023001505c61758170966328f43cb4a458df21f8c3cd4a418d921b9a51ec8010e1d28ee3088a0b8e761f4e3f687d293972244130422d8d561a9c352822d14ee16b44de491b816202cc471c9e10b72297a116c6ab0d4a08b2359c6ab0d52169a116c5a90b5e26e201cca3b141617641b48069045a1aa43528a450d56290434d85750ac60d241a286b31d36246c0d484b30c7a1f8436386e5147a00e447182470832036406a802d0132081c01581db0806272a51eca0b045a1aac353833f0d520d1451e46b3941608b435586a70d520d1419f86b3147b167c365c57d1bc11ace359800b1476282c2ec822d0d4a1a9c19f83490d661aa4522869b0ae2158c1a5834504f227ac2fc85cb0b9a173c1af8395074612741038131147a246c25281a90c7a1f9c36586fd153a1cd4303812504d62cca54ec33f066e07640748a8d85b2084a51dc22d0d4a1aa45228345067e0a9413c89ea93f717746ff40398aea0d2c1a48345007227ec1034a0b8d4a1a9c523822d0d5229141a2833f04f62cc44f549b7804e002a4d6c3a306bd259635586a90b0a07f42cf47e58d9a1baa359c01506d30d2411686a50d4e291c3558a41067e089c4db422d8d4a1a9c52386ab148226dc111822c848b383c1b4422d8d66091450a86a50d5229143538a470d5615d42b8856b06960d241a289ad0b4e08b42ed8a3b08da0e8c073813111c6246c0178a8d1d1619c454e422d8d561aa43528a45135a0aa42d38a15036a08b2122ca150d4a06d43548a450d56176435989ad0b4e0aa4116c6a50d4e291c19f856b069605fc4b282eb034e15c41a287e511c608b40168a0a845b1aac3528a410832091434d8349066e07c439886c70dca1d5406b832d013208b411c8e3e8fcb1aac3528a41048a1aa4522869b0aea0d2c1a480e7005a012c0f8891b0e6612cc36487e50c791ace35286b313d61a9c52386ab148206fc4dbc5ab136d285635586a90b0a07dc2cf46b38d521a9435382670d5629042ba834b06920d1419b86b30bf215f42e585cf0b3e167410181f701ce0a7447187350356091c35386a90d4a1aac5208a470b5626dc1728a450ae2158c12e8a15041238fc73f8a3d072a1272359c6a90d4a29143538a470bba228c6ed86b30af5376e1a283370b0a16045a38b89053a29fe14687348d671e9c359875d0e4e1aa43528a450d4e291c2ee8a7f05ca228c3558a410aea0d2c1a4859f0b3a07a410181f7070e039c5a388e303a607541238e7f06de0e545b147a58f4a15ea51cc57b1bb60eba505c02f1415283638587f90ded272e4e580a31471282e098891a93f7008c07249f9942a194c51f49e5801a089a4d4c6ab0d52167c027859c8ecf1f243b3494f81e603c44a749538026002a05ac0b513c11cd635586a70d4a283c50587351c3524460da82828e6b1a943558a0b0d4e283c39a8ea891bb1aac35481bf0b4d1cd635286a9141a38ec48882ab0352254c4fc84af0d56282c74a8735010623741238ead1d4d1cd674a86a50d5228343538a0f13f617744f28e3b12220aac3558a0b12a627e4257841506920cfc11381b5037e0e3c4d48769048a07c4366873493f71a943548a0d1c76244415586ab1416254c4fc84af082a1a9c507869b0c7a16a43f289fb0d921d9c1c78e958d4a38ec488895313f200b40188e9511b938ee74f8eb71d6215c42b5846d1d3638ec7104eb78d4a1aac50586a71c36283a75ac20303913a7e35286ab14161a9c5078e1b0d521a9c35589530b3a15f42fc85a7068a0cfc74f4eb381d238f2758c6a50d56282c4a986a7141e0d8471d8e1a92a71a943558a0b0d4e283c4a98ea89d431aa43538345067e17fc1b1801704f12a5e014800a940703a400549b38b9e15fa4a9c6a50d56282c3538a0f0b5626cc7508a97005a1aa4506869b0ae215ac1a58345067e0d5450185db0956143c31e87df0d8a1e0422e8131122203c44a94eaf837e089a756c6e50d8e3aae37c8126952f3a847558a969d431a943548a0d0ae20d2c1a282ab1d5a3a8254bc6a50d52283450184ab0d4e283c2ed86ab141616a44fd85ab13661a6c1a4833f0c7a1f8436386e507463a5454b88dd048e17fc2fb8ea70afa089c0df859e9d4f01a404188dd03563a9a756c2a9055626a402789109d571a943558a0b0d4e283c1aa8ea98b5227ea753c41901b13a9626c8b6e92a7254c045817e9d471fe43fb4ea18262244274ac57506960d2404180e69663177474a8b309d3f06fc13c4047808e002a74ec7eb0f49)) (q (ReplayFast.packedGroup 6 0x12608280490d8a1aac3528107020638f406880ff14c20d5451a41038d4e1a943558a7700921b143858103068a0cfc366891d04f2144c4f841078d4a1aac069833f0692040c11389b90aea0d2c036821911da038c0738e3d041e084407482351d2e2c72082c10301a60d2419f8039044e08b2081c1030746040c00786a50d560414359810713e203bc48e8e9b0d9a002a083c103001e06d402486c50fee1cdc35386a50d5629dc17585170d360cfc19b81bf1372041c00c89bb0bb219e4326800b042203a416c41078d4e1a943558a7705d6034c2ba834b0692038c476806d047e086a082c6a50d561a9c53b80490d8a1aa453a82eb0e8a06d408289f111ba1a9c35286ab14ee0bac02486c50a2e040c0d3870b02da04cc00781c903ea2bb474b8210820b1774152827282071aac35280490d8a0344530857506920d2c06980e711da1c2c2b88345020604c448e80ef13e204141aa803900de08b454081bf005e26ba082c6a50d560d2c1a285710262247407789f10aea0d2406980e711da28d435980ff037e01b44dc41038d4a1aac2ba83490696034c07388ed0d4e29dc28b81a702e201bc1b48355146a1a94355857506920d2c06980e711da15c41a28131150a00c448e40d18d4a1aac3c086a714ee145c3548a750bb612ac22e86ab0d4a15c41a5834501e2034207fc6a50d5615d41a4834b01a6039c4768571068a2a0401880d182622472024c6a70d4a1aac53b81a701a61aa453a857506960d2437b87df01a227c4024891d09660aac0938125005a03c40738a6111da00bc01889af146a03fc0df89b906aa16bc01c40ff8d360d1419f81068093034c35286a90d5615d41a5834901fe23b407380490096169a07fc6a50d521aac53a810314d6041415480ff135d041635286ab01a227c40818a6b0d4a1aac34d87df0d5229d4252857106960d1419f8131020a003c083c2830bb218f2082ce9b068a1a9435486ab14ea129434d833f0016052413e85d90c7103fe1a583450ae204c474d86a50d521aac53a84a50f321a9c53b8517034e1a6c0278043146a105c2ad8539133e03fc00541038d4a1aac3a986a714ee0bac0d386a914ea1a6c08281030212041c4cf873505420c2419686a50d561aa42b8834b068a04c40a5823b11da01242d3423b8d561a9412189af0086002a0a5c6ab0d4a012c02788ed048626ba068c7530e221bdc35386a50d5629dc17581a701a61aa453a869b0aea0d2c1a482a5021a24740a58553094a29ac0828109133e1cd4184832d031e026407188ed01a21aac3528327019a063c082899e81a31a9435586a914ea052c2578a35094a29ac2a986f7021a247415287530e221a9c53b82eb034e034c34d81050212267c39a8309065a063c12180d1135e013c54041498d4a1aa4355814914e9052e35286a90d5629d415286a714ee177434d86c88293040c0808a6b0c0e1cd2086c2a5034e12cc077812481a71a9c35286ab14ee1aa453a80690e9224740d484b3055608ec4f886c7002a1a94355810d133e034c3a4891d035215ac1a5833f02f604cc0a482e5001628bc3fa814b06061b3c537870f0a66062a172c6a70d4a1aac53b86a914ea08ec4f885dd05ca0054069869b0292002c517814b14de142c32986788a2706a428b80ef02e10ba63e48732847708ec00a8345067e09e411181c88477005435286ab021a144c06987490aea15ac1a58349068a0cfc13c827d036a07d40df89b904760ba40f3811701d205ec046823501c91b9e35486a708ce0f9e2e785f685d304343a4851301a61aa435385710ac615f42c585890bee119c24e811e84771a9c35286ab14ee0ba4086899f0a261aa453a8749123a0aac0d480690d3607644ed830d04763972145c7e30df10436069810d02162dca086c5130d4a1aac3a4891d0d5204342c4862b0b96174c35386a50d5629dc3548a750ae215ac1a2833f04fa11b41f3410d8e6a034c35286a90d5629d43a4891d055612cc0d480690d4e29dc2b5834b068a0cfc086800b002609e44f8828b02f61b1e4b7851701de05c4506812485171a9c35286ab14ee0cfc069810d00160d14009827913e20b94373800d0d5229d43a4891d055612cc0d4869b0aea0d2c1a4819101ca23b43a38125158e2a1437c828b01a21b1c3cec75506591d1e35586a501a60434005833f068a004c13c89f10e922474077896f010a021c209c22d0071043635286a90d5629d42098607021a29aa209c0e908251b9e35586a5068a0cfc009827916662bf413589f08827144c0e786a50d521aac53a8749123a0aac25986a714ee1a6c2b5834b067e0cdc209817b0bb225bc31c851705d61f743ef86cf0d8a1d1c3fb828f0cf20c0432682d9145d144e06986ab0d4a1aa453a8015001603a4289899f0216043439a8a6b0c5a181c58b8b4b04be3a5c5c682c7145d144e35286ab002a034c0058749123a104c2ec86a914ea0aac259869b0a261b14364c7df0c79144e35386a50d5629dc19f801501a6002c074856b069605ec4b782eb0a2e1d2448e84130bb203ac0d480690d36158c38587f702de19e409b864d09fe29ba209c6a70d4a1aac53b86a914ea15c42b5834b068a0cfc07580e904fa11b40bd89f114c2253c2ee8af887cf29844fd89f081a7034c010823d8aea0d2c1a4801b01c9034e00d8021005215d42098e7d01a6) (ReplayFast.packedGroup 6 0x132426983bd15ad062609982130c0229ec2be86ab0d521a9421780ed123a189c3fb844d15ae05441ef86c70c0e14e40c487170eb61e3c23d84a514ba273c2db8a568c0f1aac35286071399247635486a5092a18b23fac7f515c9246e1148e0091db27f43028a4c91c71aac3548a690c0a281246ec65b1c9210da3fbc57d09ea11323a4c19100421d2415447f5866e0d1414e8acf15c21f863458a7e8fbf03a40c881208f9303a40c8815c8f7b0a146ea47af88de368a3c0c34f1b511dd67098436807b00f407347699bea2e323a9cdbd03a91d260058747869615c41a28117007a04c23a2c68b0b81177e35486a50bbd181e52885b71495177e2ef86070c0a180c4e046078d4a1aa42ef87350c0e275a39bc02103220322399c7ed0f791c4671981d68e1f29943288a668e171ebc2bd46fd8032389237cc6a70e6a27d432789f68def195432980968dd71b3c52a865114a51ba600a835e8d9f1a9c3528a171436193c50c46cd8b7616e402446cb8f5236fa364c0490b722762363c6ab0d4a26444c685b712f51b161c3805b8af636841b6405980b6001402c46b5834e03c415381288bdb17b42bf46b385f605fa34dc25301c5177e4e189df13a91456216825b01c9144e17f868489a3106c73644cf8846146c2bc44af8d4e0ae42f8864a82ff06bc0bf44ab8ba20c1a209c011135910462ae856107ad0f1e25b8547083a15e2154c02101810a962ad8b31031d050e00186b50285043615584b30ab6291409240b58042280a04bc097016a1a9c35286a914f20d2c2ba85710ad60d241a2833f0022005400b817f01ce0a0c098897111de27cc48f80ef15f22a142ef803114c60d6451b4097812e04346da423b9c620752086c23b016a1a9c35286a914f20d1419f8af9054a043211dc0090d4e1a941a58571068a0aa41d18131123e0a9453180f1047625c2152c0b50ae215ac15242a9816a15c42b58361054b03ac2364241846a084a116c6ab0d52070e2c18e06812f025c1ca86a9012e1aac2c1859c81a3174c068417b855207c2086ca630bbe277204bc0b50d4e1a941a585750ae215ac1a48345067e043407288ef012e04c40bf891f12e205ec07789dc82f72a8c54280cb158d035e1e7808e812f1a9c35280d700d215d41a4834b021a039447786a914f201242b883450262247c00a817b146e070c01789b1012e09020e1c10d1506070c547417b8966106412381ab006203641c786eb0eb61da206bc0d70d4e1a940bd800b010e021411689bc82f7035c003834b0ad60cfc501817a84832b1c0e18af0847702d435386a5069615c42b58345067e04c40bd891f001603b4739827d14c603cc4f94097816a1a9c3528345067e25c407880ef14c627cc1aa8283037e025a086c3a3021908b635286a7148e16b402441c38d4e1a942ba856307d6070a086c6a90d56169c0fe85750ac60d2419b810c8387100c52f410d880608e408640d7805215d41a480d70d561aa42b183370b4e100c732810d8d4e1a9452f81c30091035e08686a50d4e035c52f40ff8f421ba206bc6a70d4a01241a483370b7227840138238816b1a9c35286a914f2012434d85d9016a3a6c48f81a9055612cc31e87e10fc61b9406b806901fe08f4477824708320364018802f146e26c40868a5f1d2a070a086c5750ac60ddc20140ff81ae01a435386a50d5229e42ec80b51d36247c155869b096618f43f087e30dca06a4024809901aa246c47740d5848e106406a40d78d4e1a943548a790bb202d474d891f05561a6c259863d0fc21f8c37281a900920d2c2b58345067e05fc4b880ff11de091c20c810d045a026401180d501ae01b40378031005e26f45238a3713623a041aa85fe845b012435286a7016a15d42b18349066e00a401384030472238a0e1c5b913c1049e3f387a10dfa06a4093410d803602d207fc34b0aea0d24073801901c502d605a83a3067e0d1405a86ab0d52169c10186a70d96167205ac6a70d4a1aa453c834b068a15c4098891f09660aac2ec869b0c7a1f9c3d086fd0352049c05a87e10fc61e6c3ef87f90eea15d42b58349067e1b9c0e1822d06aa291c11d817f01ce25c4477810d005e27cc4d880ff082508ee02484110d4e1a9434d834b0ad6158c19f8069140605ec4b885150ab60f1c1d284fd14e2133c2688b10845b1a9c35280b503861a6c2ec834b068a15c4098891f0d5229e411d856b067e298c1b180f112e205ec07482a483870d5c1ac8ea081a31aa435285810c5102d635386a50d5229e42ec834b068a15c4098891f05561a6c259863d0fce1e8437e87e10fc61d543558349066e28dc2d3859d0afa16042c185850bf2081c74081c3137a0a741168a470d4e1a94507804904821aa453c891f09660aac0d4869b069615d42b885630692049c01888ef01ce0394040800b12e203ac173849d01a202d408f4369801a002a193c5cb060f16042bf42e589260462152c6a90d4e0d1419f800b06b6005c13c85fe84e700441cb835e807301bc01c423b83520aac25981251c3618f210dc017140505c62e5857e82db064411c414b8b9a05262c1857e81a7034c4b68961027e24d2084c3570015034e0698989026e28b2083c6a70d4a04162e6866682070fd41de40d3827a04d44ce40498d561a942b5834b067e034c024817f12dd03fe1a4833f1d5d034615083070659))) (q (q (ReplayFast.packedGroup 6 0x5b61a4833701d205740b682128dd715ac2b1864d09f615d41fd86cf13760f7c56b87c90ad6158c32684fb0d4a25bc5868049058e16d451646cf8d9e1bdc37547478e8e002a38bc6a90d4a15ec3d387ed0eba1c5c1b846eb8d4e1a9437549fd93fa084a35fc1910042055408c86bf001527f635e823893f7032c05640478036011a4fbc26304de2bc24f0c4c90775275672581d693a71a9c35282d7137a19a24e8c0390afd273e35486a70ad6158c12f8e9709fe26a45b58b0916c62d7c4e1c2c709ae28a452d8a2a935300e471549919b4e0db2473c9a902611cbe1608b268dc709b40db46058f2a1b8a29cc349068a08f471e8206847b00e435586a90b3d016e1a7835316bd00e62c185850a7200e404c85750ac60d2419b84030472084c02d89bb1386276c74b405b8072026419b83490472084c10785630aea100c02d85390afa0d144c880ed13b60b5c6c88605047a05442268111001607044f046058b0200e404c8337069208e402d81e90d4e1a944c78b4b16ee2e344e989d103a60194327872f07661d3c3b9423d80720cdc1a28581053a02641a4823900b61aac35486a5069615d44e7823d04060394302423d866e0d142c0829d007202641a48239139e016c35586a90d4a081c11e860591d2239c30289fe847b016c01c8099047a00fc0054991866e0d142c0829d007202641a482390426158c2ba84031d2e2cec5a5834f13aa277c6e1498f84562d2a474c991013e23a2473c98f013e239a4f0c011040d277e35486a513be374439a49df8c06182450049dd869615d41a480e5001a038a02dc58500b52766237812093af0074712405b807202641a483370472016a2efc9d90e21016e2c1805b0bbe275c02d82130a7200e404c86ab0d521a9c35285750ac63a2c74b840313b636444dd89d313a216042d38b67171a2ddc1c3864f00ca38d24ebc05b13ae177e2c08b4a80b7016c4ee85df0c020d1419b829c8bbf14e424985de93bb016c3008039013215d42b18345066e277420189c3053a273a4eec05b0c02084c29c8039013215d42b18345066e0a7474b8403139e26ec4edc4f50779273e4df86a90d4a274c30289ce80b700e435586a90b06169c1c389d71676270c1a7805a93ab00e42be86a70d4a0cfc19b82d9160a19944ea806309920ecc59f49d98c0628024ebc22b0071275629c857d0d4e1a9427986648faf1f0c3eb47f18f861fc24dec4f904bd14e62c185850a7123b64768a508a73160401c8099066e0d2411c85630aea100c1a2829d0ae2127435486a70d4a084c16089bd0112181c4e089b107d608ac2ef89d3139e27445c0864f0a7126f601c8099066e0d2411c821305ae26f474b89c28c0f026419b83490472158c2ba84030ae2127404483eb0c0d26c65b589b1171927064e08b4a939b003c70249bd8afa1a9c352866505ae132474b8b3b137a2d2a4e1c3eb1675270659d8475168526f670f8b4293770f941f58b56937319c45b149b188ea2e124d7c7ed0eba26b61a7836c933f37ac131498d823200f406040398b0a00e24bdc1bd0e3315ec74e87188e8f06443a380c292df25bc7528b1092df135c2698b0c8073160c01c49618ad6158c28080ed09f51be637c86f70d4e1cd437c8651140d012635586a7009229b43288a26807315f435486a70d4a00e433382c105ae097c59d834f1bca098c13385f9168e09bc57644db89b61a3c3c987a11009254600b81c8929f19c42bd86591c8e1ea249ac5b70b6a1c461a78710923f1a9c3528a4f14a2193c524491d869e38e40eb470f8d4e1a9438786f7144a193c51148e18faa1efa3fbc7f71d222de23fbcb8d170a2c6c5bc84d51c3d1e3e345865a8e1f1a9c352870f14411da632d8d9d0fdd00e62c080388ec313243ba403d9cfe0d2c2ba834900791d261608dd48d7f39fc74c4189869e368a021c3d9077900e60c485710ac60d1419b829d0072127402186bd80421f7a021c5710ac6127404486a50ad613fc02186bd051a2d3c5a18b050d1611d426b8a668d7b158c2b584ff067e0cdc16c86a90d4e2e345a58b81162e135c1638a2b145214e652d86be80870cfc19b82d9042608a41a2829d0a721d2201cc337068a0a7401c80ed069615c41a280210322002c08b86bd008604c235ec6ab0d520d2c2b883451b76169a01cc089066e0d1414e834b0ae200e401080eb023a002c00881308a730d3c39a868b1d1a2d3a044c337068a0a745b58b670fc22cea01cc56301d60084005846f067e0cdc16c82110a7208a41a2829d0d4a0d2c2ba856b0272022435e83fb017e02e408b8e7f02fa0a345a78b05155a1a2c16380d312c223841da80388d7b0cfc19b82d90afa1aa435386a5051a2d3c582868b058e025c5188a1b07be2cfc1de84390bee287c2ed8dda811303ac010800b08de0cfc19b82d9068a0a745c68b17058e02241ec80bf0f02045c02f8e7f157d02265c6834f01120ef436783df16ed022658b856b0ac614041dc8089157e017c6dc4139869e0cdc1a2829d0d561cd43a4868b169e2c6c0eb87690e5a1e543b086bd06e2000c2da805f02722b0c04289508e932e345a58b170d8f0b1c7004539866e0d1414e833f04260b64076874883131aa435285750ac60d2419f833715ca2b4c1a787f50472100c10982c105b2062456d85390d8e1c5e23787bd0c591b1e1a787748a73) (ReplayFast.packedGroup 6 0xd1419b829d009214044b0804680930cdc1a2829d0aea158c1fd803d009203b402340498aea158c1fd8337068a0a7401e833f05b2084c108822900fa012423780eb0042002c09c828d169e016c59f407d971a2ddc02dc3df0d9d012647683df16f22cfc14686f8808f00843a3403d807a011c2e889d0808f00f402d834b0aea15c42b18337093a011c03e8b5f04be05b42018ad3077a132427c8b090342018c2bd87ad0f561e543e187050efa1cfc21a8027149e0b0412289650091097e01e804700fa2d9c2b88563093a016c2ba83fb14321dc4569407d808e016c03e82850e92091601c86ab0d52084c0ec859e80fb05b42b18337069601f401e857508060ef427c81a1008e15c424e8039004e01240fe81e482db29340234107879e089a03ec047142a15c42b1849d007a016c01c86ab0d5215d42b583fb1432286c03e84fd05ae041c1098211042a16742cf838703d207644768b8916661b8c1b68d9f0e3501f6023803d1432158c2b8849d00b61a9c352834b066e19a416082d70342259401387bd00930d2c2b883450262047a023c5710ac6127401e8575068a0cdc14e804716ce2cec146825f0e6a274c1fd88ed141216d430188e2808f00f419b8345053a15c42b1849d0aea011c0248403077a26f45a58acf07d623b2024c047007a0cdc1a2829d0ae2158c24e805b0d7a097c4e08b430ec200e435586a9077a0f642ce83870489011e01e8337068a0a742b88563093a19341a489df0fee0b5c4fe403d8d561a9c2ba8563068a0cfc0238b6b0b4a00f450a8b230092100c1938b6304f609b4338809713de16d44f64049807a01f42d2403d808e016c59d857b0f4e1fb4393803d15a608ac0e981e9047900f60238b5f00b6169459d8049064e2d8c2bd87ab0f861cfc3d687950efa181c01e896f07b208a44e7816d01d2132470c86be809316940238b6b16be016c2ba856b0ac60fec5ab84fb09a62dac1938b630af61ea43d587d50f861fbc39f896f0d9e05b40248b090b6a0b1c32d45a58aea15c42b58563093a16942ef898d080624d22efc5a5008e2dac5b3868b16be1a942ba856b0ac60fec5ab84fb1496134c5698a55046a1b222d2c089008f00e435586a90aea15ac2b185df008e01f420185a507720ef448f84fe8c63089c10745a580721aa435585df0d4a011c14d859d070e18c4237807d00b6286c122407d807228c2023c07d169e011c57283eb0e1d011e03e8b4f0bbe011c30387e1007901f62ef805b06920cdc03e823904260b0411e81e90e2e0fac3668e41159d01f62ef8039069615c41a280210dd603a40c889d111ce187a01fc0390d561aa41a585750692083c154807d01ce00fc02085a48dd7177c023860707b20c9c35486a70ad6158c19f833709fe0b64109822913522d0c5a389c31609181e010834b0aea15ac2b1834907720ef427f80e90322002c11e80c300fe283a01ec021067e0cdc10982d901d206444e8800b007a0aa2023c3370692181c11c856b0aea177c02d80390d561aa43528345067e084c50d82c105b203a4107859d0b3e0e1c0238207044607041eb8363089e0db43ae87ed0e761ddc375863108de10cc5a1870f15b51bae14282648c0f15d42b183fb067e0cdc3038b4f16f23a444d4822904261cdc16c46078bbe15d42b183fb067e0cdc37582d90dee27422efc5750ad6158c2ef84030c0e1f7c49ac3b9077a13fc01c86ab0d52247e01380e911cb002c1ab859c8fbf286c3ef89b116f2288c57247df943615ac2b184fb0aea100c2b8849d00b60cfc19b891f0d9e295c16082d9004e03a400587bd13ba009c01c88ed03ca04745c08ae103fa39fc2698a99157e032c47246078bbe1fd430383eb13821c3e11589a88bbf15c42b1849d131a15c42b1849d0d560d1419b829d0bbe2d3c5c689b1051a1cd449a8a048bbf0cdc1a2829d0ae2158c24e85df0ad60cfc01087df09fe0b64109870f13820ef43f0c22900720f6471545df8aea158c19f833707f6177c1208a0d05b1177e2b5856309f615d41fd8345066e0a743f08b4f171a0a342ef47e1866e0d1414e8a0714b20f7c3f08b7694b315c42b1849d0d9e1af474b4a5796ee11d45b74a538582294610a8210949f098c0a280f515e11dc635386a516ae26ec03288ed0af60a143d68dd50f2a0b043b8866909920eca526c03913fe0a1402d87490481292e5b58b5f0d4a15ac2b18b5709f626ec2698a54949308d401180c8948f0fac6d14a45869e286c6d14a3789a6387251ac3bd02a20322518c29b13fd28be1f58e1e931b08d4109833f066e263416c4a198aea158c1fd803906960d2411a802313fe032406281e30216286410749df8aea158c1fd834f0d4e1a942b88345066e2d2c59f8b4f07be0a74476849d0baa199426484f70af62c143d680671b9923b64ef86a90d4a23b2512c46f0311288e0328780943f196c7278770943726ec1ef8ad69433002c03e8a0f807e039a4c6c039046a008c4ff81e3153a06444c6800a923f15d42b183fb0c9a0cfc19b891f0e1e26ec1ef82d915ae283611a8736940f15ac2b1864d09f615c424e89c1167e0f7c48f4a01804e04824ffc2350046079a2efc7350d561aa42ba856307f62de44ff8e910bbd27de16b82128fef097c3fb47698d161da24b7c2c113ed1bde07481910042002c061803d807a187e08b861f0231)) (q (ReplayFast.packedGroup 6 0x9c40dd4a8d88de0a141ec871094c7298c13149d183d227421b4c01f06d12a163b883708f2b1e541de4a8382fe055a540c22b03a529fe0318db6808301040734a7b9d46169253ac3bf089e1bca535c6c303ad29a6269843694cf1f5c5754a65876a13ea3aac05d0ea91c5e02e871694c722446cc4a618372297e6f1871a935f0ebc4d7876a94bb159c2af84c1097639da52dc5190a01296600b835e849f093c2024a578056079a52ac31f0341013e02782bb0261293e25e84b506f929362ea84f701da112a525c3870b41291606480c3146f09340734a3187be0eba511c47506e1286e2a683fa94331a943b94a15897604c2507c6791d4639aa504c28503c91d3614681d48d7f1afc3a64a0789ee03b446e4a0586760d0413e49fd85ea09241a649ef95722adc1a649df96222c3c1a649dd851a09824e9c2550809274613381ca8ff30a340ea81e90ff2072a4dec5851379273e08b84bb0939272e15781ca938711d40d549c1883e0e024dec1f703c51d263a486d884eb080413a81ca8ae3109c2b849bb8b060e024dcc02b004a324a3dac3a30f6926c62498563070610741c188dd0736247a4d4c66d0cca0bcc1ff498f85660d2a373c3e10dce26b24c6c39506bd25be233836292cb132423788dc92c30af41a5493591c6112a48fc4e109d615e23d8c7b10f4923b66f487c291cf119c472c44911c7001c1b148dd8baa1132446c58503f60a440f247f984ce0982365c3af0eda1b2a3fbc42508091fd620f84048fdf0ecc7288d988fdb0d2c2d347eb88ae10ca02ac01100a91f8e2278d988fc300ac3d347df855603423eac39107011f362c1839507011f2e21083fa8f8707b40dc47bf9c1e1eb23dac01106c11ebe20d835e8f4f160c3d347ad87be0dc2359c6b306591b363eb86cc8f5737041d947a98d661d323d3c39507051e8e1df87a1889e0d8a3cdc01506c20d7c25a85210af11e6615e879789720d2a3cac4c9086d1e4e16081548f2309b4130478b870e113c1b0478383da390216ac38705aa0d82378c6f10af51df61af8363070e113c0d58771911a10ca3b2cdb70e8209823b0c19105510b562278432859f0b3c16a475d84de09823adc42701c90b5616a834c85ff14ac17f817e8eb3177c39c475787aa0d8a0e2c26703891d5606580788ea30f843c0474f870e06aa3a4c46f07b20e123a3c1e903c51d0e17e83fe8e7f09ac383473588ae09bc398c9cb08651c9e11481e68e2f032c38acdc70c6201e2387c26d0e0f0984382cdeb03791c0e13586ec8df31f4c30746f788ae32e237ac2c10d991bce00b83628db700a436d46f1948610ca375c01703991b9e1d78387077e0d7a1cbc397003e014a371c3c5075d1b6e0098a028db3135421b46d58052280a368cdcb07651b3e1f083708d9b184421b8689099219b2364c25d03791b061a988dc821b06a408646b58a1a38fa347c4ad0d6918f6350863c8c771a8431d416f834e05ba31cc69d0d1d0dbe350863886d70d3c1b541ab869e0dba06cc1ab01b104a60d48128824b06a409246798d3e19e21d7c351075d0ec61a883b0875b0d441d643ab86a20eaa1d9c35107651afe3d087928d671e8438a40038e9e000a355c74f0e851aa63a787068d4f1d3c37a46a58e9e1b6a34dc7950e091a663ca86f28d2f1e5436c46958fc61e2a349c7e30f051a1e3f187648d0b1fe43c846838f861f32340c7c30e0519fe3e186f08c971f543da46318faa1b52303c7ed0da1177e3f587ca8af71eb42bd455b8f46156a2e4c79b0ab516963cc855a8aeb1e5c2ad432d8eae0cb2001c6c10005136e34f85310c9e142c26d443386a610ca21bc353086d062e0d2818a831b06940c64371869e0dc20c7c1a5031d021604286b289a3150426845138d4e144a2b8c1b30d35035e00a80d68ad7005c1b040d5835603522b1c0291d1114e615a8e808a2b004c7214435856a3952073c1b301cd03860d980e081bf06cc06f40e583660392071c1b301c505e60d7817882ef06bc0bb417d835e05f2202c6ab0b9104c60d8813087ff1a9c343436d8d4a1a621a5c6a90c9506860d681a086931a9434b43458d4a1a5219fc6a50d250cde353868484f71a9c341425f8d4e1a02122c6a70cfd08f60d9851483df07bc196875502db1f8c39841398cde19aa068c32d0ab6398c3ac40978ea20cb2044c32d0eb61d6203ec1910185016e1a78475146d00fe2bd8d950f7d00f6202856107fd00e601e8039092a034201cc03d007200fc023c5d50afd00fe01e803f16d62d9c34580970dce26e201fc04700b600f42b18575007e100c1dc8349142a0cfc19b89db05b2041c108405b808e016c01e802701d6002c50a80390d561aa41a4833f0b3e076400a863080b700e4023802703ca07f402d803f00fa11bc522407d869615c41a281310239016e075803c807f011c01e802301d6002c01c89ff046a2634089803e808f022401e85750ac60d2419f8337008e016c201823913b62a3202dc047007a0cfc19b805b13b60b6410880eb004208f400581c10a71016e19b8345053a011c01e8039067e016c27a82d9042602f405f807d024210fc2bf407d8072110c2bf405b808e00f401c86ab0d520eec075802111c901261148212808f0d3c02387f513761ebc2ba856307f60cdc1a28047053a1fd44dd803911da2d2c4c78e2a808f15d42b183fb0ad6) (ReplayFast.packedGroup 6 0x3c3c781800100be2b0478586c50ae615b4236835c9e172a34784c5811df12be65598af900be01747844af99e022acc54f806315f13c0e1938a8c95833c0c5ad4a8d9e022acc1a181b3035a0cf41a38335151a018c02f8a9f13de24dc2798ac115562af401081b3035a06c406080c304520f643a287c70d86075c14280eb022d2a367808ab3036606b40d88af900ba3c2478789371e1613d45838b0300420aa40758117018608a454681189e172d6c1a18335053a3c2a787c1b3035a3c3601283f501853c2e2b98565035a06c41b2849d02353c2656c84f515913c1e1358ae69e0b074c5814f0389ea2c1a780cab31baf06cc0d780d695f30d0c19e8347066a27bc27a8aa495672be40d981ad035e375c5b68ad500ba018c5598b0b0a2a03b45928155058200540d981af011a0854579826b1dff1c141314dd795f206b40d7806700ca2b2456c80ed02aa0b040328061153e06cc0d7851515960004562826b1bad2be62b281b3035a15dc57c83fb1df700840614af995f20d0c19e8347066a009477d80611dfe0b944f74eff836606bc77ec015011d2be60d981ad0042030c2b2857707f63bec0d981ad01860f641df84c915f13bee5b682e5835a06c407582e49df3174c2bf4af980022be277bc6710f613bd60d681af0016055c00d8a889de704944d3c28b0f39243e24a829c91b706cc0d889a7121e00bc46d4ef1850a045a777c2b103c902e621080b89ddb0ad415681e496bf146429f8b5e9dd7135c21b4ee983221f240748ee782aa3b9628f817e9dc70e7400f83808bd7167c15c85eb04f93b8625b849c861b027c186818e9dbf0aac1b74edd8036048276dc4d71b311ba61e786e89db312f425a83829daf15742b484009dab0fd41dc4ed38b12395a768c027052e079a767c54108053b362c281e49d97079418c82ad00713b2611182109d8f147419b4ec5800a072a75bc21d1d6d3b0e10882130442087411982809d1716140fb82b905663a2c0e54eb7844216140fb8209137a0784002831103960ab41404d918446364274fcebf0691364610782111b223a7a071c5271d6d02e612680b901c53b062a1866106893afe190831704253af626184bf0ad5384e18c8e129d7719a475cc66d0b9a0ffa74dc0171d353ade6d38e81066d3ab675683b89d6314fc1a684b7096a15aa757c3c70a8e15ac25a834c9d5b005c1b183bb14b212f42a08519083a0d32755c3b9077a0e041c28e498a7e39222a5c54b14a93a7e009822315463a5c74f81cc9d5319c42f347ef89a61fba53dca7b0cf13a9e2698d989d43001474dc211041e07240e68e9b05da3a8274fc2ed1d3d3a9616b815a9d430c4c74fc24b05013a76294817e9d37073415a81c89d3316c435287b89d2f088c0098aa3056a07326edc02b1bb53a56290834c9d23072417a81ca9d1b07dc2c281c91d1700140f24e8980560e12740c2f3042139fe17682109cfb106c2004e798a9a0db252bc58b14ad39b62698e42809f13140274e678b0a39d2732c4f311b9398e10982ef041d39762a683489cab0b2c0aa8e5185f60842727c7d31c971a2c3084e49896e133a1d9c3e50765390e1d98e51086d38fe334866d042217343a14e3982fe056271ac2cd042138ce1e68393069938c62c5802b03c60abc10983111c3b38741094e2b807a00ac2a7803d0802162c20e81130705389611282109c3b083c70dc25105de0a0270cc1f70b0a168a70ac1df1c270c441094deb843a083a49bc023126d07d60d981b1003a003c0fa80509bcb06cc0d68937846a0302476c587126d1c960f681d311da1c926f1c3e51d25376e2c583809ba3006c5014dcd896a37162a3834c9b8713641d94dbf86a2373a6dec2fb1cf536ee073824d041d283e30d898e8ab315542ab85590ca20c145074db381d612542e984489b53084c10782ef04a6089a6d3c2fd066d368e26382bf0261368612d80e69b3b131c25d862c934b0cdc2c78e7507fd24de014849b0709240e48189a501e224da08fc3a10b45046e08d8009023d365627983ba9b23083c1898210971b146c290844a97130254047825301c927f60fd829303c900e601c89fc936300e44d8479b80721e6a48fc039123d0b3e01c82ce899f00e426743c780720f1a2bcc0391ccd0d3601c8578850300e41a6427f85020ce413f436b88ea0daa5c2c4c915e12e0630485c0808713240214b798582084a5bbc01700152dbe599899a939304dc4af49c780ba36da4e2c9c71392193c4e24b6b8bce366452187ce96cf0f644d64b63879e104a4bbc1e9039525d629e830f1cf124864908977027a25d25afc43909f92d5e16b8210969f0b041314b4b80c229061a88db88e1b05bc06a8a410e192d1e00a86d496870e1c4d6422d9b661f0a01cc22d00712cfe24d829c9677099439d8d93111d2cce515813512d52cc636f80ac964737a40dd4b1d8e3206ea58dc4d51b312c5e1a88af89623019c1d9403f807e1d12586c02b03c9299e533860a96132bac582cdd304c12bf61a885b515f337141d54af186a63852576c21107760b04264865895cb08a41074ae1804e078a56dc3530ee92b5e34586c095a70d3c6dc4acf80323a1a563c01d00152b0e27a83ba9313193c4c44abf844e084255cc3cf07712ab601583829547088c00981c8953b00541eb460b8d16182a3d8c7b10b652a661468710951f)))) (q (q (q (ReplayFast.packedGroup 6 0xa2c0f780ef11ea04a222ec0f108b910d611f82df026a025c0d681af051e266c33c85dd0b5617644bf8435124124fe0188417025224ee0b080d8925b06b435186a1132e165c4cc48f5835a08fc09a81b3119e07bc19e856d0062262c47a86a30d3e265c4d2899a91eb08fc0f780ef05be068c77947e9805e090c4d38128847f06bc11f87e912d5232e75c83368cdb173433647e98ada0cf419b83ff0b9a19b4181c565066a0c9c1b6423f835a06bc49683030366232c0f7857705c223d44b4823f09660aac34f81af0686068c19e80890fd218f42ec85dd04fa253247fc5d10cd523e62bb8347080908fe11f8247127e274c4b348f58cde07bc47a8669012e06bc0d988cb11f2259c2d5893f11fa2a6c018802f12c6166c49d48fd80360e8c0d9833d068e06c402c80530406279247cc1af0366232c0d885970b2a24ec02c802f153523d633785730aca0d0c19a88f5068a0d2c2e6866a91eb06b40d886170c2a046a04bc565066a19341a4809688f7172434a847a912b06b40d78985026e2572400c1ad035e2722359c1ad035e06c447a813711f90a9606a816102490a3e09a8517133507be0d681af036223fc09a88f8812f15b419e864d066e06b40d780d316de3c844ac8a2b0a2e260c29e830f036224540d988df0d3a15940d18577068e101451385b7083216d44e28a17012e0fec200809903de0a920c7ca3d031d07be25384b114420dcc50840978ada0cf4326833716de3c842bb8347080a289c2da81b311be091c2db868b035a260c0d7895914560bac29e830f0362245434e81a3066a29ac3598239039e07bc4d581d913ea0a7c04b8801051d07be123802f054e07ba359c1b311be15dc1a38405144e091c0d7895905d606c448a81ad130622540d18099046a1acc38586c303ae0c9c5a44a6b8ada0cf4326833716de3c8450b81b311be15dc1a38405144e091c0d68983035e256451582eb0a7a0c3c0d88915112a1a742b281a31e46100c04c82350d6619c43858a6b16891ace14f86b3031d3c8e1a3833507ea08e433881ad03622e1c24d829b02352dbe0d681af0caa19445b74f21835a06bc32789c99392261a77ec1b3035e0cf41a38efd044d3c7e58583c515493c761e7801515720eec76a857906bd3c6e23a87ea943f019c16384d91b861a2c50f4ed99db20d32021c0431b313c6619082390b120db278bc249044d3c5628f8e7a9b7b147c6de4f13846a078a788c08b1d39094e12980e69e17018c001446b88d211ac1a64dcd80ca3732781c383083a0e12780c2f504f13bee1dd841b07793a3e28d83d69baf389c33f8dd301fa373e09e82629b9b0d441f28dce96d7001c7474b438aa20d1259fc51b0ad6108c7584ae3846e08c41404757802a1d5a56fc5f7057217f255fc3cf076d2af61358aab837a2a9e529826295430e4c1b047a9883617545c685d511ba373422546c588be0d82360c32f05a63afc75d418d86060b243d4818c82a7005405a40a78b060e542d0409d800e023a035c06b0ada1594362842f09fa13ec0d781ad05ae029a035c6c5099201ac1ec83b502a6027422786c11b321ddc6cf8b4306bd1b0626486c500d61b040a9409d80d6054c1ec86c50992027403583b506c52a7e10c81b88d830f6404e421b835a06c40028007023102760d681b1000a001c04e8e2e82a72a7c6eb8aab0d8200ac46b821b153e375c5558aa11bae2a7c5558aa70d8a235c360802b035a06bc0d884c904d6054c00381550582098c3a08a43013a10da0a9c33d068e002c0a98abe954f0d0c19e8347066a2a9c02e8aca955706cc0d68936953f2aac03583b51daa0d1c19a82391bae2a7a550caa100ba2b12555cdd7167201ac0d981ad035e1b04557805f160e2aac557805f01d22c1a555c15505820aa40d681b1045202f47788e00953f084c46b815312870d0c0d68335036200a408b8b3f0231235e46b805d00c62a9246bca9f00be2b22397c1d704ca175e1148b78814b099c5a7406b80d60294362842f0ae615940d6856d03621cbc14285d68e5f046c04d849d01d2160c73a84fe8baf1b14052806b085e15941a1856d066a175c0d681af0362132446b8585004e39d408c84ff08de1cbc0aa48d786860cd414e45d781d213fc733829c813b11bc08c409b822e046c014849c80d706cc0d680010992375c03582290136031c54f8add00be2b2427c821315c60b044a7406b814a375c55581b3035a3bec362842f0ae615940d981af068e0cd426485d70afe16142c1849d0d8208e423a8e2f11ae250c04e806b153d175e362842f157a2a7c03185d715492af6362842f00be017456485d789f2175a555c1b3035a2af402e8efb15bd02962c0857f09921b140d981af0ada159421785d109fe035c0524a8d880a1682466c67116d5029647680a50f7b06b40d8802701d20a6c08b46c1955e017456840a5836606b40528aaf00ba3bec56840a5836606b40528aab00ba3bec56640a5835a06bc54680a50582029e0748154814b0004780809b0f7a1b0204dc1b3035a0294053809b11991b062e881ad03622b8c08d846f1c5e16ec3604f01835a06c47808e01050a046a780c58108de184c21b87771b3e364c0d581d315f30e1c559c1e90b452a360d981ad1df51b160d981ad15f23bec54685811e020d0c19e8347066a1b1477c89ee8d8b2acc1da83d915f2) (ReplayFast.packedGroup 6 0x11d454c40d381b217d40694093836606bc1df8f1f0126145477e40d381b203542b2833501a5036607f80d5811206b40d781590aca0cd458c80d5069203643298651133903664c4898281ab06b40d7815901122c642b6833d066e159419a899b130e19541a489a0812f08a40d981ad07b2031c04b40d391fe0db204bc0a3159102260d681b10aca0cd4086808906da1884311811a811304942ec810d01de06bc06a80d9027e06cc0d6813d118a23e44978419048e1a8c0d888f1105a025c0d1833d0ada034c75d8305066e24cc28582e10cf21fec3fe85850b061e7c0448b4d16d2129c25882a7053e08ea092c10d01de06bc06a80d9027e06cc0d6813d118a23e44978419048e1a8c0d888f1012e15cc1a1833d0ada0ffc092893301a6142c1708305025212cc2c0834b1261043607781af01aa036409f81b3035a04f446288f9125e106412386a3036223c404b857306860cf42b6810d07fe24cc28582e1024a034c1828129094e12cc49589310696184c2bf4129835a06c40d788f10ae6068c2ba80d10ffe0a7c1558639124a24c4300898e824b15b419e83ff0bb9043607781af01aa036409f81b3035a04f446288f9125e106412386a3036223c404b81a30bb20434499850b05c219e43fd879f095a129c2598929125624c42f9817b1246034c1518558821b15b419e8e75066d03be06a80d9027e06bc0d6813d0aca0cd429785311256034c1b6861d0c4215fa06cc0d5035a06bc06c89270276213c6dc40d981de15b419e88cb036606bc06a8137119223e44ad8419048e06b407780d30d3a036429986b3012e068c40086690a1616ac49e810d112a0aac25980d10f3e19dc3f3863c821b06cc0d788c911fa2a6c018802f12aa166c49c40ff867a15b475d40ef835e035409b8577068e03bc202895a81df035409b81af01de25040d988c90a661acc2b2833d0ada0cd41b6834901fe18042e8889509660434285895f07fe176476f87dd147a0c32077c0d901aa14cc09b86b30aca06bc19e856d068e0cd41b683490c02174407f889509660434285895f07fe17640778edf1e321f7404c818e821b035435984b3055606cc0d7813711921064351853303460cf42b6879f0fce0dbc2ec83ff0cd503fe0d681b10c2e05ec08d40ef835e0cf42b6850b0a0e257c4ab85ed07fd03660d781ad061e1e1206ac0ef0aee0d1c09481b101de245406c8a2909660aac0b681af12b206cc46f81ad1306068c19e856d048e106406a8b33066e0ffc2e6810d01fe0b8c173816302ce279c4da8e5f005a00bc4d58e530a7104360d68983035e0c3c18180d281ff03fc20c824701a20cb40b28dff024903fe12380fe81ab091c25982ab05d6035407fc187030a0cb407f8dff0549035617585170832091c25982ab01a2156c0c187e501aa058408640d982da03bc0d88915035e25640d988df035a260c04b85730686068c19e856d05160364153829f054626ac4fa89e70b2e185c51380d3083214f40f783ff0696166c59986011422145c258897483df06c448a81af12b206b44c181a30bb217cc2f88a1d166614442568a7a82db03bc2bb83470d4604a62028a2681b303bc147828b025206c448a81af12b206cc46f81ad1306025c0d1833d0ada0d1c1968e6b0f3a03fc6ff823f1d4605b45088243135600bc3478a1d03de0ffc599859503e2289c0da84190b5603644da8069044d090e077828f051604a4121428f835a260c0d7830f0612034c30b89f4851706bc0778959035a260c19e856d05c60bac4f388f51665090e0d88915035e25640d988df03460cb411f859b142108fe6ff80ff096224fa0f7c5d90bde2ccc28b8678825306cc46f8243048e26ac2cb8a2681df025c0d981ad034606bc0f7823f026a0b7c46780ef0aa6155c2aa84ad094e12c42598993132a262c4cc812902f6034c145828f0112090c12389730b32265a147c1ad054e166c4b9428b8ae60d0c0d688070ffa18e4300834b0bb217bc22e417b8aca0cd430a836c825306b40d78301060a260430b80d281df06b411f81350366233c16f81ef0686068c0d7833d051625cc0178243054e0a3c06988f9132e1a8c20c83250602260430b89990252397c06c80ef0dca25fc730816d0c7a05ec2ec891082530a9c121802f035a06bc19e834700d201b40b089210252089c37d81b505d205ea192c2a7048600bc19687e901fe24ea147c1ef054e06cc0d68135119e090c01782df034615dc1a3869d060a1fa4196816101fe036420c8434851706b411f81350366233c0f78097034606bc19e856d125a0a2c192829f05560a8c4c0899912fe165c4cb84190c2e034c34686010c36265429b8639100a1e7c14788f58be20ffa346c1ad035e04d430b80d30366233c20c82df0ae6068c257898f051e266c33485d9171619e43fd868d0f3d185e2b283350c2e0db2145c1ad035e0a2c182878581a617d42eec565066a17722fac33d0ada0c0c1ff45dd86da23fc1a4428b847e04d40d981ad119e15dc1a3828b048e10d62028996851708fc09a892d036606b446782df03de068c3ce832d051603fc49f898b086a166c4cc445d8cf2266a21ac23f026a06b42ee897f03de06cc46781a3125a0b7c3ce828b065a03fc49f898b0b32265c04487850ffa0cf42b6843507fe17642fa89930a2211722eec1a3047e04d449682df0f3a)) (q (ReplayFast.packedGroup 6 0x24c60a3869b0e8124be3a08262925b13cc1de492b94be249a2abc5570e151dc61368770925313e41de492784d606ea492c26b0ee104e634182c1099204e42f34923869e29fa490c1d7123b08a44fb49198e821c8455e41c58d5607a40e28262922f1324531491583d21d32489c0e9196d24462648b26920f0d3c47fc0631b7123f60748cc091f31d8c3bf861291ef048c07d48f58e461aac55548f1846a068a467c26d119d23be1a7857a91d708d410748df853618ba346c7230d19233e57585530f4923361358b08919709bc07d48c9848e100a462c2c71bcd22e60018dd70efe366244ac247077613bc20148919b6e18da09dc0fd02763662446c55d0ad20fea427c13b01f9201e26a83df1c5d201655c83cf048e3b3c1dd408d811a02442948e7a9003151c1de47ff843e08423fec54114b51fee249838287970f2c1a683ed0771096e12a825b01211fa61de83b90a7e146c27f47e787e60f2a3adc08d0eb602523f2c1af036602323efc6830bcd1f762ef87a48f670ee42a084fe8f63134c46647a98ad2100a3cfc2f51cfd1e5633886588f0b06f42d9864b0e391dc613087070e7608546c98e03041d1d6644884328ea31d8c0d54321864218aa299c31105010f2e1e585328e8f1c8c114874703751d2e32f82f304f51ca61de8efb1b891c5600e81e48e1b31dc1ef8c748e130f7c50f46fb83762c1438f46f186420d22373c51d04891b96136868e8d8b1d642f346b589aa0ec2359c7210e821a3e0dd81e914120982346c6ab157919e60fe80568cc31c2c39181ed0f8617c47204655858e253a327c4750a2118f627283ba8c7700a41cd8487070518de39081ba8c47146429083ba8c3b186c3bf86d88c37019c001461784da277230ace371486184e1b883d90f2900360068e048beb07b43e181d30be30854572439d89e636543d483bc803f007c1ce83828bdb135403386b68bd709840f68b230e71177624d85c580520e0a2cbc26d03751656256870a8ab71c8c3558abd18cd15662698af08aaf1b0c6ea85558bae075a2a9cde91ba62aaa29ec2150e7d14e61128e348a670f441a6453189fe0222291c2c709ae298a28bce490779144e03286e681ab06a406a451186a61bc2285c57d0bd514160328750834b06944ba45038b0626c2258c3911c65091e20d82468487173c12144ad869e000a22ec2331c2910d61298dba885b38c452b422f845e37aa0b1c4b302c504962c0812486df008c789432d87421b12192c0eb1b2d0c3e2c089fc861b019c6e1430986420db20d1c0270345061618b8184860b0bec78842e580520b92181c58b1d110c062c18ee285d30c8c5a142e78b162ab2171c4b9141d0b862168da085bb0c5c76042ab8a4e369a153c027111902162928084854b14ac28942a3938611d43b8429f85fa148c19b428f83760a2e136826b18d5091e20e835e8487119c224823f800e0d8211dc3eb04561c420f8c5050aba140a0f7c45715e1079e47087288347162414d81e6831f0adc13e418d87920d7c0c3c41d0771061633081678a860d220b1c2ab0c7504a62c4857e821b19ac33485d11cf103fe19a83471c19036655280cb1511035625987de81a7119c1ff409781962b22049c50b0ca61372044ca5101b206b40d7815901120354585809301a606cc0868b010a2a2a94030816301fe2c64335866f0b661ecc3db8d930d2e372c1d7807907b206b405080971592292478240ff835a06bc0ac808901aa024c58583510f62193407f81ad035e056404480d50126159419a83490251058e04481ad035e056406a8b0b03661454552806101fe03641a8809301a6159419e856d068e06c438a81631226245c47b853302ce0b7c58c818d1d7619ac04c809f07fe241c78c8e7482c7058c017800f151105ee0288a8882db0b243a5870882cf0cf42b681b10c9a194c19b891882c707a40d981b1005e2a2402880091de904a64fc864f0ca2284a092c63f0b3904360da80ff1dfa084207fc56d01aa15dc0d783d7002a06cc0468215035a0564044851516022c2c1a88f0712f503660d681af02b2022406a8b0b012615941a181b3067a15dc2b68347066a101406c8b1506da3aec19b8b190d1603fc58985cf13be134c4b68a2d147e29bc53888eb05be0f5c28b80691bba019438640ff835a06bc0ac8089162a1a2c06a8b0b06a2024c0698a7d0ae60d0c0d985d90ce23bdc1a5897114ee29c44778a3305ba01b453c85c50c6e1ad206cc577068e10142b28343067a15b419a85d10b96174c19b8b1906922c4c4ef867109a629b457e8a7081ab06b40d7815901120cf42b683bd042608441ec83bb045208541df80d507fe2c4c06c80ff021a174477b8b18821b06b40d781590112159419e856d066a2c541b6803f1d762c6207fc56506860cf41a3833506a6277c2e985d5162a0db458c80ef8d1619c445f40d9835a06bc0ac8089066a19ac58c8e5d0ce23bdc45c88bf0caa226206ac211042615940d981af067a15dc1a380d5160608d42018ac90b1603641df821506860cf41a38335044607d4552857f1512173c4ef83530e2d03561a3821304520f641088343067a0cd40e782391e1e2c1c06a857f01de03fc1c3856b089e119c4ef8581162a11d454240ff923a0a342c08b1481df06cc0d7833d068e036606b822681ab0d0c19e8347066a172c2e78b1513be) (ReplayFast.packedGroup 6 0xcc46149bf82ae2c1a4bcc35f070e2642469c9bf11a602844bc409d836606bc04e4f1187be0f945684efd87c226b25b6c439011129c61a7835116a51c0e2b983430b0a15fc788859c836f03a407581b3035a24dc10a81070e062db457a8b0f06a209ac5388db7036d1c0e0d981ad126e03a410a83531dfa3c643818ae6820f0cf41a381069e333bf41a98eff0e062bca77fc3bf0bdb0d4c2f64efd836606bc46b806b01ae02241608eff04d62bcc0338ae6836f1d0439080eb004e15cc2b281ad036206dc13081e9050a079408d85891df93c4e1de85650aee0cd42bf866506da161c2014f118b9e0d2a783c565036606b42bb802307f6030a782c52108d93bf62c5849c9deb130408d40e784ae039a779c31b02390f9e1f3827c9ddb006c08b45a58b4a35ec26c8d168b4b13542698d1c89bb169434284dc9dc7173c2fe4edf8ad205fa040c427010214a41eb420b8446082a3f3c9c70fcd1bbe31886ee9db30bdc0bf446588ca2e22299c2ad0a653b3e1a98db68a47115c29147c18e8a1a2c3e04ecb8536009c0f24ec1873e16822a1c5190a860d326e7cdcf1b313aee5548d071a02134c67f4aa99552136426b8d489c5700f4715854f14aa295a75cced908053a8e01381169c6b188c71a4e95883e093a744c51b076a140273fc51b0a011f0632d87f10f8107c673f81f09cdf39bc27f4e7f89fe146c1dc4e7b847209241084e798046077a0bec52b02f939ae2928e7a9cc3173c0048449000a38325c4c5cf089502ce047842101662e2272fc5cf08ce1122728c57d0776112c22685211c6b12d43944e338a3212d429f834c9c1b38341b046498c92131c08e811906360a7232bc4d30cad38c677d8e830779385672483cd078e0ef2706c3631c92112a702c547080127061b0835f096a3a521ccc399138216726ffc3cf06bd370e1248dc29be3017453d49fb845627ea0b8c58702e137ae632805d181937960438e9c8cab0d4c32a4dd786a21c2a4c9c065132537161a78db68c370d4430d477b86a61dea4c8c34f1321069634e81a48a0700a4281439b8b060e6a33cc01d0cf12cfe59f86f2872f00441cb48e78b9e239a31dc5830c75007e2c1801e8bbb161c2ee4dc382ba0c7c11c4dbb89920572555c1cd155607223f2c0130fc91c5621489d2885b00ac21641fd8b0a07f438a4a0b804616145054da78406003c0e54da184d633aa6cbc26f19bd268601289a094972a645254d918012001c50781f70b0a0a9c19e81cb1cea09f25c5c75f0ec6374c3fcc6c30ff11d6623a87589497367c6c989ad1496074a4fec141086d06e66f4828513fa06e2505cde5046a09041b7820f05a607ec70d472f88ea0a3439788f892ef1cbc3b1460f8bfa17dc133863504c2282c30747598eb210cc3bb877f1b261aac4bb89dc96df07dc766497784ce09744bb475988ea1d646f64b4f81d233f25a6c0e91a292d162128b449693168c5a2c25908092d0e0748cba947728ec1324b3388ea10ca535c475051a29aa593c47515ad283e2c28a0e9647172c31f85f69633113c2e586599ba61fc432c826293fb07a40ef465993fa1962094c5cb0251201e23a880696230f7c02d4b0588ea3baa581c4d516212bf612b80e4959b152419f474989aa1dfc3b9874916212ab614689249237246c1084a4b83d2292a555c26703d237c22aac5551bd92a6e191836c942f0a346fd8a170e152a662e185be94ff03a467d4a7d851a223a53dcda5111d26962698e4b134a10da53cc0e91a2129de6db892e94e3019c0318ca494df1e1c23e4531866a15b419e82d90a6127262c3800901d22722291c26f0a4529b6243837e8d7f09b4678464581d633ca164c6bf05910e6e1cd86450b391b2636481d694d710cc52fca4312a9296e0748d22947f03a466140a5839a02941084a3d81d23412519caeb0fae392a516cacd1b222fe2515c061183528a6032806117f1289e0748d069443172c31f85fa8a2f3c3c1fa85171da9287611181cc942f1b0c2aa46298c7e18a2509c4d907610a7e31f81cd0bf60a7c2fc4a1184de3aa24bbc97703a9283e4de81f703963b2c0e44a099dda00e218bc31706d91f966c882230fc910b66f28235085927961468954939327240d189e511da153c52a49fd8cde099c2fe49f981d633824fac0e901d6345a4f3c26f1a85279647689c9017e068a4e4c29b093627242ee49df858209924e4c1e5009e046a4e2c22312363b224dac26f161126c613c8f011cfd0fe61fc83f1069924c64988264935713e41dd49a780be2ff23f3c72d03a90f2e3f384ef09ca0f2a48dc20f0582246a4d2ca430fb11f9e1de87e7077526861fa8f0f1d5526760358db8933712141c1499984321c5a35ac0670d69265e22b8d98932b0fac642499387c21eac367496781d6259a4c5c4d515e1262626a898780ce26161ef8dbe930703a4681498181d233fa4bfc4570a21058e0758cd681ef069c0d480f6824f049c0b1497581d633a24b9c0e9197925c60338ad292db1dcc518496b8d2e1c824b4cb4f1d911cbe36186ab0e5d259e0748d0092c7018c610495f81d630424aec63100f5256e02e8c7092b30864742417782ee0bc4728465589ae19524abc05f15a5255639687410e5d22e603188b8929b0174569494181d2308a49fc0e9180d24f622b8df69277017c6db493984a2089a499c6df0155))) (q (q (ReplayFast.packedGroup 6 0x86e04b80eb068606b419a81b1000a086c28ac90f022d0e5e04b82e501d606b419e83350362009c751811900160a142378017002a0e5c28a87410a62022416c83bb0baa15ce1ad844a8a630d3c0358db68a2b098413282c1011213cc28a826b15fe0b1c573451586860cf41a38335166a0b1c5804397869e3c1c46b80031b6e1d8c3a08261072e145413586cf164914563678af2872f2b141358aca86d7025c0758343035a06bc19e83350362055c27a809d06d6173c2338db306c209e400285fb022e15fc2c6870305390dae04b81ad035e03ac0ab84f5013a01ac0aa82c105ca0d0c0d9833503620dac002821b022e11bc24a829d126e0e5c27ecf110f010e5e1a78add1bce2b2a1b5c097035a06bc07581570686002c013833503620d8421d843902360366183829c813b06cc0d785770ada296428a83d6813702b437081d2812f025c06c809b16f60d3c2b98343036606b40d7833d0ada0d1c19a81b108da2bd404e836b161e14544f7805f1b6e12b43a087630eba0a1408d856b08de1d3a1b5c09b01b22dec57a826f012e0d3c0d681af01d205540ab82c100d629da04ec09b01b22dec57a826f067a0d0c13e856d0ae611b404e839716820dac00d8f2486d72cac1b58a92872f1ef4769853086d70d0c0d783470362073c0f68207120504de0f6889081b30364004809d012e0d3c0d681af026e26740ab41f58d76377a06cc09d01b203a409b40d9812e02740d681b1022e036429881190c4a0a14237861f01360d3c2b681f500d626a206cc1ad036203620fac77b1b6e13243a089df011104de2558530820f0f7c4d7409d812e0d9404e810706ca15940d981ad0aee24dc2014107813615cc04b8365036206b42b2849d023607d40748285013a009c0d980c3020e2c3c56c8b7b15ea1d744918740820f025c1b2809d0b0a06c40d685730aca127408d81f501d214c409b8d9107720ef42bf8663020e084209bc09706ca06c40d685730aca127408d81f5013a009c0d980c30ada026c23680e9050a086c27e80890582099439d87411b3e290c09b8361070e0e5c1b58b1509aa2dd21b5c36506d63c6c7888ac4872f2e1c5898b7108ea1b6209bc4371b3211d45c3845715f5026e04b83650ae615940d681b1026e03a4193809a81b3045c08c846f050a0362171c95500be3b3a09bc1370a62025c1b28e67013905ee23a83eb1509026e0fa809a826f1604484409d8ae615941a181ad066a06c424e829d0235025e09b809d01d2025c2c18908826f02740748097068606b419a81b1121204dc08d85810b0a0a7209bc5730aca160424e409d812e15cc2b281ad03620274193809a813b05ec04b809d06a606b40d8828503ea0a6c59c82e3023211bc313813685c706b40d7802115a229ec0358063137d07d62b98565068606b419a81b1093a06de14e8027023105ee04b809d035a06c40148943022e0464142846f02f503660d681af01b105ee2c58137835a06bc48480d982aa055c1608910812f15cc2b6846d012e2bbc01480d9026e2dda06ccae901b204de003810f872a0d8206cc1b115ee09b401481ad1286045c08c858b050a0b8c37d83951565025e04e81ad0362025c07480d904d609bc5978b610db600a44a18abb022e04640fa828508de2a5408784330efe1aac13282c101121324035877a821f06cc0d781b101e603d44608017019602d456e40d981d202740d681af036203645b08029022e0464142846f04c21d0452184370992055a06cc0e9035a06bc22b815502ae0b0448b4097867a0d0c13e856d0ae611b404e8565036606c40878b07162600a4137845711b2242c04b8b0101b213f404482c104c61d0439c8a431bd210cc0dd846f03d200bc10d817a81b306cc0d781b11e1e2b241cb80d701b1025e0d988d9035e252c2bb856d03621454552806f13d20e5c1eb8a891e1e025a087c09d021e09bc5b0826f04d62cbc2b6857308da04d61ca856a821f0cf41a1827d0ada15cc23681b3035e06c4087845716c20e5c54a813511e6231c0188395128d04d62b281b3035a06bc2b681b101e2058447d8abb026e035c27e890c821f06b40d7894b12fa04dc09a8a62813b0d0c0d981ad035e0cf41a381b116b6236c08782851d46001c0748b0f0a622bd44f1839716f609f4549826f126e2b644a28ab70eb6145404e81b7165525160d981af01960584463410f95ea06c40d983971526236c4e48029068606b40d7833d068e0cd4087894513c614c45b989ef126e2b64005815500ba032c00b82c1165609e4132826b10261aea4f1c58b1ce925162c5857306862dec1a5875d0e7237a41ca8e190b462cac0f48a8e821f236c2c580e9021e242673a85318aca14c2087c0290ae60d0c19e856d16f611b413e826f1212043c3d34909835e06c448448db8ae60d0c0d7833d0ada0cd40d889431682001c0748b0f15ea3ca45bf829d051a0e5446d8b7b08da09f4137890993c62424078894491b72d0414681b103660e5c5498361089e236c0f481d50b061cac6e98265058e39d45c148db91b63c9c130873b0e82364c34c81d5006a03ea793c26704d63c9a794c3950bb93c9e0e58b2a9e4b06cc0d880110746014a3a8c0030ea13c8e172849516c93c861a883c51471272601581ad0362272424d81189e3f2bcc1378b709e3337345684f1187d63c445a948c3806a) (ReplayFast.packedGroup 6 0x56a19ac219066928e627c8ea48fbb1f742f24a0f892a124c6b94a0989e206540ab49ef89e6112a4f4c35300be389a072cdd1034100ee215803b01c9278e15d820693bf00a41ca87cd0f4e18ec2a383ed08d60d341e6835c9393150420049c185b20c4c107425f928a097a49ac5cf126926fe135826f1a0526be033805f181d268e0f6899d851a24aa4bec46311c60d741b983bb1119238e471844692d7043c70380a7000a0af43cb87a68ae70c442b9495b85de0b4e169828092970e841b0494780ca36fa4a2c2fd1d01250e5b580b4923f1484263c42306990d1e2138346857f131c15f834a891b174c246844c8e9f0bb418982808633005c015858b03c62c346fc81c906321d3a48bc45f0699043649484f905ae0432488cdb10d762afa487c005121b0ee4485c397077524261e784ce92070d3c70789c28dc3119c37049018842039a47dc05f12b523ce0cd819111d302fc1098e6305b119e636d8efb092600a41fa83f3088e188c33c4595883a0d321d4c3511c16367c2ca83a91359236e1df86ca81b307b406c48d99de606823d7cd0304de32da28cc31900710fe62a0851908be0fe41a683970f5d235e2be8448867b046409084c10679234e010819102310d1601083448ff700a43fd47fd8b0600a42b18325092610ec31d85410ffa3c0c271834c91a31bc431641b788ea001c39d87411b3e290c0db48c7918e2f341378ba6918f09b41358bb091830e7c1af47fd88921ff422647c18b9e119c03547bd86be0ff61e983fc8f3b12d424e479b89a636fa035c06b08911d6e00480c48ea3074c714837080d701ac706474f80d6282239cc06b13811ca60358e348e0701ac71846e380d61ca2370c06b1cc11b6e0358e508a8701ac2a146bb80d638ca299c06b0a651ade0358e148cf301ac75c466380d6283a1fcc06b07f10f2e03583ca873b01ac1ce446b80d611aa313c06b1e3918960358ec28c3f01ac571459380d639222c6c06b167d15e60358eb68aef01ac70e457380d6386a2b6c06b1d6115960358ea08a2b01ac757450380d63a6a258c06b096113f60358eaa899f01ac756403980d600e221dc06b0a050ff6035879a87cf01ac48f42cf80d60b3a1e3c06b099d0eb603583c6872f01ac2bc436b80d63a0a1a6c06b06990a06035828083fb0f241dc410183fa040433c430b8d3a0c2c3ce43478106094a0cbc19714890d160c886bd0687046419ec2b102610cd60de896b0ea90c262c18e4485cb084c78b821085ab001c2b9400f801e3ad210dc3531b7107d626986b6836f0b544e141b386a20f9451c41b1899237320d7c3870ad506b603086e2822b017c1cb40ff83da06ea03ac5f100e903661a78da503a5034e1f28b02813b268c46880311201025e44587011b8d02262378387072d01ae035809705ca03ac0d681b1013a009c751829b050a06b40d780d301122c1c3c9828501122c1c04c8b65085e15940d981ad0aee0cd407f84c9158213dc1fe8b69068a3c4434588e90f810226031808916ee0362044c09905820b1c0448b69099213cc78c8b5281b304cc0d981af04ca1d0434d8db714e20c2406b8aef0992222c55740d3836606b449b8ad0813b0364010809705ca01ac59c80d3013a04545688b390aca06cc0d68577068e0cd411c84030456234a08ac06b012e0b9406c802115a22ce406980eb085e0d0c19a8115053a39942e98b69089a2b041638b3a81b3025c0758343035a0cd40d885150231027604b82e514e201ac5a98b3901a62b440328db70e5a0272069c06b012e06b40d88285051a3c8c08d409d80d6025c1728ad1111e2ce2035c09701d60d0c0d68335036201ac00d8eed0022046424a8ac7053901ae04b80eb068606b419a81b101a601ac21c843b0236046401380d880d7022419e809701d6034c233809d06aa06dc0358387066a0eec07f82d911ba11bc0d5875f0c4e374c579836b16e103fe0d681af02ad034e04b80eb035a06bc19e833501a603fc264809701d607d46d982e5013a06dc0358343035a0cf419a81b10ada086c14e836302360efc237843f09fa0b64279857f0cbe164c2c883e70bee0eb40e5858c89fb13d427e456d812e03ac0d681b10ad903fe04b81b701d606b40d880ff0adb009c08c843f1ca50e5e1a78750836f025c0758343036606b419a81b10042046408b8495126e0a72035c09701d602741c3834f036606b40d78ac5036e119c1ac835515ba0dac3a08db700d6023c0ab88d686d709bc04b81ad03621d74131828505822db408d41b7869e025c0758343035a0cd40d88db303ea000c3b181ab08de06dc08d41f5835a06bc19e833500d6034e04481570896175416c409d869e025c07581ad067a0cd40d8836b072e086c069856d0236045c010861f01120b0416c809d0baa112c23386250c4e2c2c5928b7100c607d2313c46f0a0918965648acb15aa2b7403381f48c3f2d7c1b0458d868e0d0c103833d04f206bc0d88b3d15e62c945488f1f03da240a1d6c3e10d9e37041d6456d81a60dac1cb809701d615941a1856d066a0a7424a85d3089a12ac28040d3812e3c241b583970436025c0758343035a0cf42b6833503620a7408d811700421634044830905b215ac2ea80d31e25163621c83608a630fac3c04309835e06cc06b8565067a15b41a3833501120b6411385d5041e0c2422584671351)) (q (ReplayFast.packedGroup 6 0x11d40db89c311f204543af8c291c22000c4fe8dec854730ac5b38d430b0216442fd8d4504ce27a46e989dc82f72b546648035070e0dac2c08585198e37bc66889771385010e1b583531b822b540218c2b16ce16046a2828d1bc9010e01a838706d60a8c1b58dc10b0230cc02f84ad13221dfc02140f987d6264201ac36b06a6370456a800706c2113c1718a5f006a30ac5b385811a8a0a346f8403586a637440bd80630012001c2c08585186634ec5bf8161127608ac1f5867f132203e439681d3024607a401a8057179d37460bd858119a1297e64185810c9e322a171c36b1b822b546e8858114be351414682e31855379649d895494bf001c1b0844f1ba216041b5818d1b82297c6f28a6b18653796227835300be12b4713877f0cfe2ccc6cc8df7099209bc1de8de51aad297e1b5800706c2113c6f78a5f07b22a1423a8cd094bf0ef42648a5f1b3137be1468cd09bcb0fdc2354dd186d62b545b3800706c2113c2c085850c9e34ea6e7cdb10dd22ae431184bd1b7b0fdc1a6436b86d603ac2c28d3696cf1614699436b95aa0dac0758d4086d737041a78dbd051a0dac4aa8e3716ce24ec6174b678dd22ae41c38b6686d7373c6de874d03d216046e0857d000e06341b5836306c20f3435b844509d21fb61d0834c86d7001c0c6828d026615f4233843d08be118c1de83bb06d626a41e78355123618bc4e987ec9b7b16046de4dcf8d860d3c3854dc192ce2b540748cfd0b0216146828cfb08ea23e40db86c30aab0a342aa4dbd81d6354a45cc457117136961c98481070522e61a988b89b2331cc0338c909aa30aec7774ba7879a18f25c4c35100ca36e25c3c09107752e0e23787ea968b0a345a2499f84d6267c493474f8e9e08425bfc05d1c4d2dee38c89269693019c5204b459bde1e422f5c28d0bd52cde6e780fc8c37186c3a4466b8a4e19aa482c0651b6d1dd6269877491ab168c5a2859c91872d242ce409d813a230c46a802f120918be1a08339044e2704108460d89be0d3218ec74d051a07a430686350b4d059e31f86290c5e0c740b34349869217441b6432b8a3610442804329834e0cac1948e3a923f150448f8b370a360ed473441d9849607641034b75842614e430f4a01853628025b8c6710d892db612387d4863f008418f4a77804e29da33cc0eb0cf1291e1a78a4684af019c12b4aaf84422aba1a2c0e90689065e2b081968c3b0d4430e4b07869e2baa509c06714252a4e0768a928ffb03ac3fe4a6594ca2a6a042c007010918a62e58628926b119c49a4aa580522a924f7c5d513dd234e07488d295fb1504744443b81d610ea2b9c2af0ae52ace1798b069537146c559491f897a247a3a5c51d0e9515462a88a9a944318fc2e585f705f22882215c62f0a9218aa026c42b009a2bf256ac009000e2b2e2c18aca824b0d7c2c08ad5024a18fc2b08b4894df002400380c901862b645378a3696d712e41a64ad980122b645224b69879210d25afc2190f8507d61a983c500c207d23c4c78916be1aea5b2c41f08012d8620d8403090b12141a64b5f96be0f241af4127851a049a3c4c4391ce51a16342878894df109c1af49e793ce09ac1368ce293cf279c66443e787ce23722baca6f0ae906862a2831502a2068218bc549062d2d6e27783bc96a73afc1b64b418a3614fc1a64b3f8ad609e259bc51b0a822cda272c54109ca0fb41a646c58d8a098a382c26d04321c146ef4ae995d215b6276834c8a2b133c1e483cd0ada14541de47ab87be1eac3d64b3d80523c0a14cc4d51b990a4e14c829305012ce627983b6966b002400383f907052cbe21289d29657174c2264b25897e252a58ac02b0b16078a4b5c0270cc50e6e2c183950b3a0e6c32184bf12d52c4e10886690a4e1d0a565c39515952c3e10c83c50ea92c361378d5094cb157c2b38a64961728140e346bf8d7e3332583c65f1d8d0bde17b8de487fb164c29f83fc9603005c3314aff9bee179c35387d08f7b00543de4afb87920d3254acab91bfe36c420e8a9495ef00142a0854501912bd66d1811c95e70d4c3d24aef88ce2e220fec3ed03f92ba6226844b15cf122c4cdc4630699025e02f809681230f341e483f30962161c4cd834c811f023c6de809095c7108c1eb4add8b9e119c379856b0bee130c1e345fb8afa17ea56cc41d0856030a56ac361024a10942354ad187de0ee2565c3830702091c1fc4ac9884a1ce216ac4670b9e0d7416a836082ff250c3e482f102fd2b160f48df8958300845b949938992264a11dc28d0475236e1f0806511b60d8a55dc0651b890ece03283b29267017406589330d6127660c089d8956f009c0ef453385da14ca0d4c535094e06a420483670f0f15d43c384789567150420d834c955f087475f82808923092c1a083330aed0fe62a387388603004400f87b504e60c0425a85210a8e091c1a6437d872a160c24885d307060df40028009021e0fe422646298b0218a2552c49907e60dfa54ac46b06aa13bc1dd4101874600440808ac68d730d4435c41af889e06ba549c4f5079e0f241e6845f069a1464548c54f13b514660ae815705e23a72156c2ad04261464108425789b2377206fc25701bd2a26360810c90071a544014a778536068c52a8120863f0aa448080c8852f3b4414b831f1d4529c610c878494c704440ae4085949a13dc5ab82d7010a) (ReplayFast.packedGroup 6 0x97440a404d806201341e7890f0dd101360188015079e041450186e9009a12ec0478b7e897700541e78e6f07750ad60188029056a126c2c18e0713be1e6215ac2590b321fd44dd42a58fea1fdc1dc4037917e16a445140318062120c1528031020a0d441a7849301d600846ba803708ce10e42318d71048a337c3388b73188205fc68a81790d6d00de1528021006203ac01b856916e60d441a78031092604146ba84bb056a35c41228671105222bc66f80f101e6212c76c8886856b0a94010803101d6123c39c84bb020a0ad457780170a02064408b80f9063d00de1a7873906a200c42498bd9020a35d4075848f054a1e241a6879d002e337c01b8d710b9e2bbc5c6851d1cb20d7201bc351069e07a46208d3f153e1c74325871b0c0e086433882710b660efc1ae8387006e14ac128822705fa1ef2295c06d0a5621b23cec0211c411ce615280310b37004471144bb806212ec15d859b0262123c3ce459b857612ec098803106a20d3c2498c4110021ed2152c03109260a9217bc67110410a9644b87b505490ad62e78278854b225c1a8834f0e72310464d81051aea00c45ec80df0196206c152881f0ce235c42e785fd0bee337c6d1859b10120d841ae80f105ee202a152c81b020a0d441a782a51016337c07a80f11026202415a8a14912f0d441a787391882326c0828d750062119c2318d71048a19c44008bd901be2086065881e90030e8c0088351069e04146ba803108ce35c43388cdf06be080c1df8d3f043209c43c247bd85ea221a35bc1611095131e00a846712de1adc26383608f3b1e241e984128f131adc1a647398062005435b8739091e1ef239cc32d073e1c16247834c8d6f118c3ab4381872a1ef2018c10506a20d4c1a78d831ade0c041ca8be10d6e3604566868b00620e0424c87bc8703301c06f882080630e5444e830115aa160c0128b73070224041f88821062e00c46d1882a8d6f0d441a78353093635ba28bcb6d0e71138600a8011180d0af62b4856f09c1041628b86b705ba04142c18317072a1e5c1a082bd15191ade24d82dc8a2f15bc2b4851705ba04142c184e188da0e461c8836106ba0014270451789260b72270c41b0fa9121676a85171549110624b8484862f160c1ca88c285bb0b7418b85d509c2118c075844a85bb0c5c2ea82dd020a26a418b84f308721634082844109ee1754035836d869e0d4469f8d151ae200546208cdf02f209c40b0827f10690c5e082835106a60d3c6b78d7706da005400b8c4319c2350410c895904e21c8434d8705062e132427c8d1702f20584445883510620b044604317869e0d4c0828d770e0a0d446b783bb0e521adc18b436d869e0d4c1a88d6f06da14546a0436d86da1c161a8834f06a62e9c6b7436d869e0d4c1b68c43020a35dc16e87890e0a0b0471f478986a20d3c1a98d6f09f204143c4875586c6164c1b046219b5a33821b6c351069e0d4c6b78ab9079e18f41d6835e85bb04141a9834f0a92188416e879d1aee12747708567062f0d3c1a9856b1a820d446b780011b620d841ae8c4300220efc10c8ce117b6256439086971b5a1d5468b8c9d09f205fa16ec0eb0c42152416e8a4d09ee12d4231834d10020c5c1b68551065e38e216ec39d0c42152416e84b50872118c1a68801128a154444b4945869e0d4468a8cdf0c4231040bc8161108a04fc18b883885bb0e741a783511a2a175466f81051ae21884225806b09c20b742c680151a7e31040bc821904e2058441a883111830bd46f74897896a118c1a6867b100300541e988c08cf70d3c1a88d1519be31040bc81611059165657d8463167216541af46218c42395a2edc94507fd0bb644988990bb6225a172c39505a904162e6857f020a18842a48b52857303ac1ce4105820a20042e68467002a09e6075806a820b20042e68bf505ca199440084670b9a2fd417285f70bfa0ae429f8add020a0bb413c42e588ce19ec33e8ae30b1a2acc1724def9e2e084a571c93515c60b525fac80109e62a5649a86b705a920061a88353069e052c6b78801002a2a52400c5cd02960d441a783531ade39d46218de510022fd4193849c90030d441a783531ade2bec29f88009bcb0d3c1a984b7097212d41ae85f70bf615ac1df866f04ce29c46a04afb879a2bea272c3b909ca0eea6e8c3b907760fb43064dc19cb6116a036cdc100da01bc4314dc1907a01c44184c0786a20d4c6258be1019632925fac53f16ff151c1db4187830e0d72126c8b101e603c44448ed91099010605a8737018609340204b679daa146c0814aa580520fd455283c916ce0dfa481c5110f16240a5b3c48706992d0619284930afa391256cc30504211836274860c94e72d041de4a5f80ba018c603469f8d461a7c3508a7293d312d477a499386c23c141af474f8c4612f41a64039846208dc01c874e92ef018c5fc490580ce01945fa457188de17121b5c35112090b8e03283e1132105f615289ab02f9016e1f0805a854711d447c41d99cbe2bbc2378992831b1c8439685f4819300840644083810615c20bdc2fd1e2d045629a836709461e1a07cc2af03b1010e55c83ef1b9d00d6003818d006a1ba41e78ab91b9e242a01acad51b820dac01a8043089e05ec22b82a30b0a0e8c003818d06c60f341d0834d0b020e1c08a8c3300be264407c83d91916067456c411586a6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9a439e87f30d260994185865a81df0f3c1a9834f18860e2c0778353069e060c0a68ce109e22bec24f84f9079e310c1e48053096a0efc00083230f6e1ee434b86ab00f601e474f83cf069e0d4c621816b01de060c2788afb093e13e40718d7b16ba2d641e48053096a0acc1798517081a0d4c1a7853b0b921a2c34a847711662cbc43442f3897621ba159c49f06a60d3c5ae8b59056622fc3388d7708d60bda159c353069e16d4455867105660bca191c353069e35ec5ae8b59000216cc2d886710ce635dc2358e9f05ee092c17987410d2e01e420c85b5114e229429b8dc0829b053456c42f786a622c445b88ad08b614d42058e5a85e7194413180f50b6a2292125c83f0b6a21320c1c353069e03bc1e78c4316ba2d641e68053096a0efc0008d17030635ec2778afb093e33840bc81611b5a20fc42186970a6a1edc2d985b10816092c287867510820ace2348d7684970d4c1a7878683070d4c1a78d170992310c1df800103061b5c3104183858e0d4c1a7868111163382079c67f01f903be1de8053879e014c1fb854f0a9a157c296855d0c960ed425a8353069e0e3428c817901de310c64e8ce11a2e0584416884d108621140c1813f1072092c32684c105e60ffc17b86010a56182425785ef106e20d442082b301e61ed4098882285ef0d4c1a7847e849705844168845027e20e44268353069e35ec345824b069103be25a83b50c96014c2ae83cf071a153c28c817907ee15342af841b069e02dc7328b2b088e0914227835b001603bc191801b01c211e45dc8d1d183a0bdc68c4479869e11e46228c4909b709bc1638b7081df0d3c6738ce501de338a23cc32302c20d24426847910850e361e7805307ee153c2a6855f0a5a157432583b5096a0d4c1a780eb193a03a41a9834f19c2310c68b817902c220b44268843108a060c09f8839071a193426082f30cba0ffc2bf84db08ff11fc401863889b7001c29585ef0b220d82260c1611086213433283490ba2173423cc52b0c12263c41b438d86a60d3c68b8161109a35ec34580e3069305841a88353105a2134422884b0306136a191c34f19462fec63a8c9f02c219c442540b788ce173c2224053896a106c1da864b15f61e141d0832300221ed426084030032014c3c4800a80a702dc05d8052864712d41da864b079e0f3457d878506a60d3c1d083231886127c1ec83bf17b60e340c083490156064464e40ab80020d4c1a780cb01561b7436980790717085410c85031a810d261a9834f19c2310c68b817902c2210c426883b0a6e11e43c6876706920e2a1c6cafb074212d41da864b079e0f343c2838d0f130f341e7823f08d21e62191c64b079e12d41da83cd15f61e143c48323071910560b08ce0871b0d3c1a98c43093e0e8467085191a2e05e40b08843108a20ec29784790f1a1d9c1c6838b005a0d2620a8417108e0b844054323864615441a483068f1312d41da83cf079a2bec3c2878908d21e641918551095639723ccc64b069e0d4c1da8799026627d23ccc34f06a635dc6708c431a2e05e40b08845105a04fc41c89e904de20d450285328f13001c4a5478588be1ce607584468e3b31240b08d1c849b093441546e38f4e0c5c0028b248c970fcc25a84b10c960d8435bc0050f4d026e06581ed0135192e56a835b152d181e22f8603847e111a295c843109a180c4244529845637d228bc865165e22a225dcb2f117912d61e483cd023e0eb42c983bc887f0f3c076851886f7006c02b411f823e148425a834d0932047c29084b5069a0d441a9834f06f60f3c2478d6e86f7047c290835b07f21aec1de83d684970bcc19b411f877e04141a88353069e15ac11f824b023e0d840028015153a1f347478c4119be14a42938d6f1a7e35d410c843f08ca19c46b8411f879a047c1bd860d0dc50dee01884b90b4e093c4e9820e823f0f3c125856b077e00c40828353069e0d8400287cd19c235ec6a08c43043229cc25c811f04d615f46f287850ce235da125c56b06a60d3c2a3824b06f62bec25c84bb062e350225dc54715f60f3c25c8031020a0d4c1a7811f0b4e0de42c08b2f1af6310c6bc8acd04321a2c437437b8496151c2b583bf00620d441a9834f1a9235bc1bc837b0a2e33a400a8c4b043209ac0de871d0c9616c42e180a6887f212c45780f50f09092e12583cd09262232125c547009b120c1a64031806201341258547087e120c57d443f809a092c2a3843f097600c41ae84b7075a18344be44bb896a266a21fc24b083a106c1ae824b083600c4026843907750ad62bb820f1cc60ccc113424b856a12d4018804d0ade12dc1de8755087e13d448880110ad60414729862f040e0ccc1258576856b00c415a83c914e50ad61dc803081f316a443540df8902122c57d80df0916120457d83ed06e62b9c1ae40df83fa18341db404d820a0d4c1a7804d056a12ec6bd80df069e0d4c6a080210a56345c4fa819116e61bf418f824b01f2278c08b452b83d20d4c1a78ce1058e267a25dc04d0062121c24c83f515f60ee215ac04d0062037c02182350975037e28a8030809b0d4c1a782b5009a14ac6ae802701bd14ae1a783530062145462181e91a822a7c38d8d9303a608a425dc20f1cc624e206fc2b5069e0d4c0268c43193a040458081f917b6037c6a080cb0432203c113879f1cc60bbc40980f9102e) (ReplayFast.packedGroup 6 0x14008801505c2078c0b28429018a00cc05087ec818b08a41a8834f1ab608ac64d80c5042e03020b2c16503c706a400287cd03c61fd20b2c1a9002200541708005023e08a41a8834f02ca356c1158c9b018a030420f82178a9e0fea0b2c1650fea01aa0b2c03306ba06a400b8011002a001c08f834104aa171c0b2846708c6117c0a6834d0db612341a588c2835300cc0d4835e83c7095457241a9872a00cc1b184bd0852047c1a88353069e06a46b78d5b08c60d342098351069e08ac64d83531ade03ac2478021033a0cf20d4c03306c610a408f8715080a104c4a8825b02ca05341dd416586a60d3c6ae8c4317b6350410c81ed10a9047e08f8229004e16140f1411f8066166452c822903f60d7c00a82b4822b12046e841118aba157c23641098066028447383ad07710416003835e814724341af40a189be25f41db407f80660eea035c0330771014e1a18120806701ac029835106a60d3c0198d6f0b060e542e2406b80a60d441a9834f006635bc01880a1084a029a019c06b006601fc082806b006603b402982ab0146117c0848ae90afa1712084c06b0836085a082c0ed0556108c1aa83930ada111a051c0ed0556111c22484ed0afa0e441a68a9d154102861ca811e80ff124c035c053069e0d4403f8031006603b40358aef1ae202840298351069e099c1368df91a7d0286029834f06a201fc0828d75006603b40358aef1ae219c412f888704fe005c3f2800b0222146203fc35100a60d3c01980ed00d62bbc6b88cdf04de111c2278a071aea19c436282c104220c140ad406b80a60d4403f834f193600cc07683bf014235c42e78e5f08ce0ff4035858d1882337c0088d3f04d60cd45ec40a180a60d3c1a8803309ee35d41df80a10b2610e408f856b0ce20f4c69f8c4104da29c2050c5d900fe13441a7805306a22d545a880a30212337c13780a081471764029834f06a200cc27b8d7509da01fc2688b5506a6113c1aa82db19be0f4c13786e71882028c33887cf113622d44558699119603f40b581a8821300cc2768357065a0f1a051c053069e0d4401984f71aea113c75440a186a615ac13f887f110621ec440840908b2045202ac351069e0a141468121004e356a019c05306a20d3c084803319be01546b8808181d6397a02ac05306a20d3c084803300aa0d5468a80811aea0b1c13782630e7a391c3ca84c90e71020602a8355006617546fe405580660d44029834f021234541218d7119be0154301844f09b635d407588dc80ab00cc12180550212014c051854509d6014c1a783511aea01fc2688d711a2a326c5aa8b5106a6337c3738671113622d445588530812028408a881f02ca020442540a38a360b6c11f8e7680ab04241a88053069e0f4c6208427083615842b48d1500fe326c66f817902c220fc40580a1014619ec52a88328067014c1a8834f02120414018824b023e15a42b083d3084e1404571803317b2006c02a424b80a60d3c0848351020a35d403f8c9b084612dc2c983a301d62f645778d710ce21c141ea852718820384410410980a601fc24980eb005204242b1826906fd04260758493083604241aa891f088d042601483830afa2724192407f849601fc20d810906b60d5416d83f90a9e388c075802106790426029824d049601fc20d83fb0a8e0424159424d80fe106c012839504990b6e29089168567106c11f84470892150454d857d07f600946d2424b80fe106c029835106a60d3c6b780250496093608f87a68497014c1a88353069e0e546b7407f80a601fc1a88353069e35bc01287cc830715f42fd81830bed01fe12680eb004201fc125838504d30d5446b407f84d20934084835100a60d3c0758e5f1ae22d545a882ab06a601fc20383d3084e310403e8d151cd2113c66f817902c209bc41f884310762bfc33a811480fb008403e42ab8a361484223407f804203ac1a6845f1cd21cdc0c8807f018509a60758021033a030c03f80c8821303ac0108108849b03ac010824d0212047a126c0210926123c0758031020a014c1a8834f0ad2108c213805517b200cc577807d0a0100ce1a78351020a35d40188d71048a19c440f889b0066216a058c011159d01fe21380b1001601fc0088a36849700941bf421780520dfa0a6c45f0c1903be155833705f21baa029c0ef096a014c18440f199621a2c65740ef879a0f241e78053096a0efc1a780ef13b624b40a68179077a038c274860d08be09a4160821105b60bbc0788e9f109a093445f88b1098a085c2b582b3111103c61a782ef00021a24078884b0ca23474624824b1d3236b2078c34f05de1c7417686510f3e09f445782b701e220a2177cce7058e32ea176c34f0e3a194445780f5110d09a622f892d13b60d3c13488671062218443689c10f3e217c771821684d3117c1de84e9125a276c16d826905de0b6419983150622089c2b584c5023509a6134883885b72b742e785fd056718bc7804269912622641a7821710f21e7c13f827d1d7a0adc176882701e2338a10bc0f50bc2338a0c1c2f9066d053610a8053096a03bc49689db07920f3c1a783bd0a06084407184c90c1a0b0424f845f13820b6c178879f029a30346248c2b04d62204443883501e219c44128c45098a090a0a6c353069e085c10c8d4719fa2c7c66481611116212c42088350e021a6c338867308b6)) (q (ReplayFast.packedGroup 6 0x1b40008351069e00cc3798d3f00de35cc035809b1ae209b403881e900621bec13f888301d6015430482e9111101c60008351069e01b401986f31a7e026c6b8826d04fe215c0388d5b03da01cc0088bd880e301c404ec06d00d600cc16e85d511c901c6036800106a20d3c01986f31a7e026c6b8826d00d635d4338809d00e2238a04ec00106a20d3c0368d7104da35d40378d7308de027404fc2611c9e1cea04ec285004e3b3204dc06d00020d441a780330de634fc0378d7300d6239c4b786e10062005466f8c4104321cfc142828d1d9a356a037c06b092a01ba039c03306c501c613f86e7110d01be03580eb06a20004036834f00d62cac03785d30892117c231834d09da34541f38d750a8600dc2c08633050a0a6c3638d5a80df01ac2e980710892113c037407181d601aa037c06d06a20d3c000803300d6337c4738d71006e0e7c2c0835f14b2005469f8c4104e201c40f48a8f0e361c7c6c9868303a617946ad863500dd01c613885a30c6a17943e8872312b101be03585d30b12237a036c03300d6124c03f406b80020d441a98033069e35bc035803100fd01ae1a8800106a601b4035834f1ade00dc019806f047a263400284e10f9a3a54408406f80020d441a9834f014e35ba036c00106a20d4c1a7809f1add01ae000835106a60d3c6b78025006e01ac3d387cd00620f6454c80a680d71eec6f4800106a20d4c1a78d6f004a00cc1ca8ad50f4e1f3452c835d16e6151c67483f11a9211ac62589591afd0006036806f013a0824038806b069e0d4c0398249188600cc1dc83bb099e0f642a08e9501723504113832f05f603e468b84e70002001c008815517b6060405f8c9d019602ac40f85a9103900060198247069a0004738810480030f64037806b00e20d3c1a9809d188600dc000800b02aa02f40728c9d004e2f6c04d8d5c81f301cc038806b069e0d4c037803307723a540368249013a133c11382fb01c2105462140e1806620f442385a9109501ce037806d0492027401982fd099e089a036c06b00e20d3c1a9809d188601cc03682ff00de00cc07c8e95077101b6019806c80e701bc04e803301720ee2037c20f0066104c01b809d00e62044019806b069e0d4c038809d006e310c439806f10660bec76f89d310ea16a40be887680e701cc129409d813a00541238ab8813b00cc1dd8071006602746e78403157102762a083b880e300cc76a81fd013e01c431380e080e300cc1dc803300e200144c640718f4e027c01981fd06a601ac01b80310c4e0dcc05383171d2a274c6d188731022027442e80711725027e019827280ff1adc4c6406b8066027c76a8d9500660eec035818500fe027c01984e90772374408a84610e9608420c2c07f0066027c1dd8dd1042611843a5406b80fe00cc04f8ac3006e01ac5bc88710776398c21e81a105b2384c716406b813e01ac74a80f907e60456019809f1586295412483ed00fe374408a874f05ce08e470989e880ff00cc1dc803300fe13a404f83ed0c1a2b0c76a81850351077e19d8238835312042e2857d1bf90616240837506ee13142bf84430213236408c409f80660ee41dd84df013e119c47383ad06b9027e01983bb0772027c20f860d074205341ae40f9806603e406b85ab0b5e227a06bc033114216b445d4095802a025204fc033099e027a062c2c704c5027e01983bb09be0d3c13f81e280e710841dc4037806e00cc084896f030a027c062822907720eec731820f1586137c1b1814d1cd601cc21080d703520592039c033006e04244b7809f00e60d3c4f341098212077c0398037030a027c0628033069e02840f1c9e702c904260c280370066119c084835c83bf005404f8229041e06a617a82830682089a0b2c03302c90616039809f06a20d3c69f8037045200cc0c281e3035209fc473896f0dc200c400a8c4104321c1c14281df1ab60a3450741e380e6027c1a8834f1a7e09ac66f41a980e6031401988850b7216dc43f888914360e7c1ae4185813e00dc03980c500660d3c231846704fe279c0b2c87d110a16a42ed8886813f00cc52c839f00e6027c16e80370066296437984bd07ce03ac01b409f86a201cc1a780370066005c4b7809f1ae21bcc2318a59018a35d41228671117616e42db88ab117e107450d411f87de36f204fc033099d00de039803306a20d4c1a78d6f006e133c0d4403782ca01cc1a7835306a235bc08f8229006632741dc82130a8206140d084030842027c2db803683530084039835106a60d3c6b7803315a235040b284c9045200040d48d5d0426083c6e782c1042a36a4060818102a2345c0a386ff1bd21f0c2098bda835301cc1a88353069e35bc0198ad11a82059426480c5023e08a40008dcf1886086407c82131cc636a41608227018209440c08151156e345c142893081f300cc43680f910c50596039834f06a60d4403f8d6e823f01cc1a88353069e35bc114803307762acc1094073818a047c053406d80da20644058073101d027e062881d013e214208fc02900621e9a062c033018a16640828a5904b200c408f841306be278c1038005055e0472062c11f006606a400280150022005c170816508520d640f180c500d6092c0508217075a13a4471424b86a60d3c5ed8d411aba0d3c1a98c43045200cc0f683bb10b22034731806f1dca20ba10bc11f0352) (ReplayFast.packedGroup 6 0x2f043da844f1986061438589b505421a9c07d84b3024d020e00081ed1639016623387b5198606f45e0401981fe09a400c80b900b2045c10684750105083600087748107020c02b8bb8810707b41068475010629a2106c99d1975045e68e828d08ea09e45e187b5089e0824662405986020e5402c8117174a09ac4ee8741148607562b88a68822f134c0f680e5000a1e9c237843701071ddc6c9874c80b309e45e14057855e1ed200cc26901fe00041398019022e349a00cc01907460b7200cc0010e161b0c16e801108260cb414681d503d2168c15f834b00ae016419883390032020c16c820c84e700044d9827285db119c16a824306ba14fc73f427983da09e2172c3950dc2119c17287cd15fa0d72134c0ff04d2341c05c84d305da2c4467e42ed872a2b54176806500c231c460c82f1804a2dca176c5710ef50ba668181ef196d0b860538e0707362582159c4750ef509a6000828d04d226cc6804259800226fc3b240ff80020acc05c8259008e39d469682e11a36382c385857b1b3e1c8c6e580ff178200441d1851318fa006409681e9151e2a7c51f8b73184903fe000870b0e4603fa170c301178209b409b806101ca00546124137800204da12cc2b304b20ba473a82e10f6a113c0df864f1a310ba618082e19cea0b760df8107177d0ad6000866084b3011c73a825885673414000828d161239d43d742af889e1562155c2ab0705007e00f82ab88de29a2149c0eb1a510a0e3858723124e330a13cc99d198909ce14688cd197d09c60308dc484d3340c4da8cb684bf00046db425b8002379a106ce03041909660df8d2684ab11d4129c0010f7d09360008a16837f0a343b8411795d6374c30b40ff84da03fa083c1ed051a06fa05ec1170a96047205cc0bd020e07dc05e81651a46093468a80b9020e005c124424d820e02f40fb8318820f000467f8107049a348405e85890e161c8c76581e90b2d093605e8129020d092e2c4862b08561bc40d142458c7e172c2c4802b0fc2091c1cc830f092e07e4122846b1441092623a8902820f000469182491a2a02e423a8cff017a16143858db912061c8c00a8c1f153e01740f48106849333fc00080bd00562b2c00a8c1f048e07a438c8a9e848f00ac3e68b151d2a029a122c58905260a041908a5682cb162476540bd817232f405e8d2502ca348411ec45715e6177c50840bd895602f210bc0011dee19c41df87a10bcd04b6008837b025a264a0b2c327017b02f40b280b91a16348c0d783011a2908261358730817b02e46918d0b017a06bc07c8d14835f005c5c580170eb206bc4e140bd9a162eec69180bd19fd07961f5822b0ea1078e000871916bd074e000828d0eca36dc133872d122a072a0d0c635034106fe00087528357087414041a98b123be205cc1a90172342c0d580171a3e03ac4db40b98002348c14681ab002e02e468f80eb1cbe348465e826f0eba1d9439d8d9300161d3401081e918ee37e4748805d04fa3a5c60f41ab835206aa0dec00103da2dea0d5c165037a00440d58d1e837b00040b28585037a348405c8d1f054e32f402782851369013e01380eb03ca0474098804f14ba181a0dec0b90102347a0bcc5cf1ca505966918cff02f2342a0aac5cf002e059205ccd1f092a02e2070c001161102e60008d2302aa02e42378d1f01c2394a0d5c0eb158d02e614281550b0a11bc05c8d1513fe291c63b417d8b9e0596233827882ab02e468a8d0b08de0554690817d0352348c65e875d0e76367c6c987d302c906a67848d1e82fb347c146817c8343367c6c981ab15f207520c2c0010fb905f624a8d2282ab347c2e781550b02348c23387b502fa33fc00b827882fb02f45dd4179955a32f20b2c61106e216ec0eb41559366347a08ac00114f5041e1b78c7681f3005c072c029159502e605c8cff1a3e00042c1849300521ff421d8e450ba634941ec8d2301ca342c4de8229007d03963fe85cf1a42174c6918001051a26d465e40b99a3e124c05c40e18baa28cc69240b99a3e02e41be8d228173347c05c801f177609b42f58d0b00560c0c1ec85830292175469280d7800200fc3a3870a817b07b4146892b197902e668f8d210b9e0522055c51d0a0102760008aea81370e1c08340958baa0f5c233845f0e0626a2039c53f16d501c62af813080df12e4320864880db0004720406b9dce057202ac28d1a6100ee2a6833e806f31f41f08d228067113c4c540318ba6112c3948b2a805f36e4000c03706a201b41a7800100d600cc0178d750baa00ec018857f00aa0d7a018c06b00da0b74503803108ce118c000836c80ab00ec03580370062119c231858f04fe059201dc351000201b41a7806b006e00bc6ba82dd140e345401884671ae2337c231844f006629643f28047188205e457f81610cde163c070403786a201b41a7800100d600c42338d971ae100be035803108c6119c3268245006e0d44036834f000235c4338887719be113c01985e7110e1f3c3e886990e4603ec07e815f00aa34fc00b8a5907462f64075806f10da06fc124885b001600bc010803b103d01be019806d00020d441a78031089e01ac2338d710ce2179c3e8872319be1f3c34c80fd02be015469f8a5908c61934122821501ae16644a8405586a201b41a7800100d600c42338d7119be00cc0de8959042a02546204031813a))) (q (q (ReplayFast.packedGroup 6 0x15244d441bf88d206fc1e5c3cb08c111a631d81be88c32bec2724441820613bc5b383f51daa009424284b106fd06fe0df843d07cf00541e78440837f12ac1f38e75005e017c62281bf188d116e02f802e88971a6449e444195a2112a1f3c3e7005e017c220444b877618f41af84ef0fd90f1e1e38d98888302741798dd30e462af4606443d8dd200541e7890b15710f9e2c08b63056a2f7c14680e104d62eaa1e5c3f316b50ea602f838d84be279205bca95016d0bf631d83ca85cb07b41c68a80858b01846df429380c23092139c57d1c221b32104c09d041209ca0d4c68d1bad04161468e5f15de119c23787551236183c00a82fd0cbe37ba06bc3bf070e0412027c0eb1581006600c80b90b0a16042c180d7009e344468482551a19013e05c80190afa16142c0858301ae013c2c081a905ba02746f48dd3157a330a0d4c5810b0606a405c82a1050638dc6c987ad08ea0a340eb8229041e14f465f41a98352346a027ccfb1a0a340467e804f08ea1eb43af8dd31c221f5c14686f51bd909661468322837b08ac3a240d78032161405c80d7037a32e4125c2dd04d6154c04e42099ba62a9a0dec0b90032035c21785830b02093468d8cc3037a0a4c1508bc1157600446d58c7c83532ab465d40d78b02161467d8cb71a0a035c14689bf01c1035e2c0858519f6341421786e1051a035c0308c1912ce2dca06bc25f12a9016e03083b6808f0f7c1fe4037820200ac12287e115961f3415e80150882110c76b4019803200dc02380b9053627fc02d8089004e2e241ea8c7a8113172c125405b803200dc14d89ff0352011c230404f88b6341201bc047003202e410482e5009e112c02d80b91a3634c469484d3006d016e013808901ae10f41f0806500b632fc135836b06b21f1414287270e89035e63f8b1118f102262d283a8809f0b9405c83e70032009c023804f05ca082405c83ff0506367c0448259058a0f8466080d708790b1663f8c7b0e1a035a12ccd1d1a320b1463a408981720bb41c38c5f1dfa32ea027c42f05ca082400c8101008e02e467e8c7100ca32dc282846f054e0224027828504b10b9620c801884130064080804700561f8456a8acb0f9a11bc00a854708861004715841f07220e64172844f0c6a368c751828508c2074469482091985118605c8ebb1b9a31c222dcd0719fa2c44680444b9a0e341467e8c7100b63402221c36f13fe0fc40738113126d011e2558453088600640238027017239d420c844a8643294c190444b87aa112a22cce371b96144a225cd2d1a4e34642258c7a88a70064221842d01722e2401583ff18bd107e015841e8887006405c844311e22e246384443817234140238d010032282c638844319fa112e23a85048887009c5058e75083f0b843f087cd083e1264200424b8c7e092a044cd0112ce397c04482ec887b0ffc662442980c239b220ec02316e510664ff823506de09042b9820e806f02e463e8037128d105612f86b2881b134c6e6440b84be1d021ffc26b07f10ff63c089651b7d0fe604e82f31ba61c8c34743e7971231f21eac2f30e4602746e986e481af09b406b43a99b9a31d2162c26d07ca035a0e8c6f90505016655d88ee803302e400c81d1058a0f9c68983a91a1e134c02c43a99a260ea468483d511dd0ea656a83271a1e0ea426986b9132e32e21f3c1d100323c2468643db87be1e6a1d4c06500c231cc1788c1a85d309ac19042c59cae0062161c46b0bed07ae73d821283a30f9c00c80b91cae0ba41938f2903a2134c02b8559013a113c6e98e1114d212841fc826d04b607bc229879105860b141438cbb08e607ac1df835d070e0ea20f5caf31bd2134c58b83db037607b40f58a8b150e03421fcc2a11a320fe455d81bd03c631ec47e8ac11845074679481d11a390e0e10a832083a33314135838307be0a0c0e880e087f7097c49742e987ce006472b842f1d760c9c17443f99a5e015c5df43ed804a2b2a1f3c01907ce3c2419382dd1bd232fc6938a8f037a07a45de812d874604b21f3cf091a010f5615f8a431c8e1564534844f08de2c8c314866f0d12195a1e9ce110fc619621e3ce1105e90ede256896c8737113c6d9438d84be1cb20e8c1d1010508b6041828280030004116438b800222421c1c00116f50dde0008782812f000404b4375800223121b9c001129d0db6000893286b300043b24357800224ea1a9c0010fcd0d4600089c6869f00042ab4349800237c21a1c00114650cfe00088fe866b00044cc4323800226d2190c0010dd90c660008f0a8623000477b403f800200fa187c00114cd0c2e000876885f7000435842f980021ab217bc0011b8d0bd60008e2685e7000438542dd80021e9215fc0011b350a86000857a8507000470540038002000a13cc0010e2d09ce000897a828700040a1426980023762102c0011ba9049e0008dfa80a3081402840ff8002233a041c733149501660f78cb88033006468880b900b234340418d1301fe2c4468440ff80020e5457585591c22113c1558005021d020e6888e751a1e020c68486f70c9d020e73a8d0f00020e545758e110b8a2e0c65c40598002006405c80591a1223bc0758db9157601846c88ac1183501661ca87fa803303fc00c8d051a6202e402c8d2909a6020c5e087b5022f113c5784083800207b4141405980020164696826d0106) (ReplayFast.packedGroup 6 0x33b4082813e843f000437e808b043d063612f818d04e502b609b806704be1cb43a08555031a02b209bc51b19be268c5ec408d80021bf4046808b003212ac1b4806704be1d0439682e30aaa09ac09b8bea86d336040838be085c71554679427384be0c84396874117c615541938be4843f2eb40ebcaad17c9074601287a6811b022c00c8b49011904ae2c1861a811b022c00c8001011a04ac02f86fd09560684146891b042a1c3c53081ed17c504ae767872d0e8212ac222408d811a017c09541a19582313a095c6fd158204aa046c5cd0dfa3b3c3a0872d060e02342aa8be483170a3439a40db83160bcc39186c301b5062e093826304d60ad45d6412b856a2e42093cdd30139036e16082110426085411486c881a70e8c0088124811b3b3c0c640518a72008406d808d043e034c095805081a714e41698b748003022c069801901d20002056c4ab17bd000605680010116034c00c812703160214270418b851a0bcc3618920824f022c0698019024e12ac75982b51745049e23a828d024e0a0c04e81d1058209cc0d040ad811600040698019015a14742c1839513ee395c73a82e11d2a3822056c0ad01b231940f6814b168a31aa06ccb9906023192056c28d04d6098439d8d931241000604580d300320e0c05680d903160194282846f140e12ac0008e3d17d5062e04580d30032073c25583691b01036614680d906d614b206cc28d12420a343958dd304c209ac26f40ad87d2102403283e105c60dac28282fb0e5a11c423986df123a03640eb80af015a0a240c58417071d10262558408886f08ac1f5822c881310247598be488132d5c10a89f704521c921f4c64d08ea14142958e3714860d444e18a2308d22ccc21b840907d200542548507156a2ac426e452d8e5a2482295c72d0a550e0e1c180650116034c00c836b0e5a14ac29683010b060c840008e571cea2fba296c06500061dcc00084ab17be104c1df8de28707022c069801907060174045852d0a36160c72b8c4f00522dca296c52b0e56374c4ee861704d6337c2c18e751b410e0e12f872d070609b4255852b1ae6052c6c2452b851a248227bc1811b750e0e1c18b5689bf073c1b48ce880032d5c10a800086d313dc172c2d713ee370c5ab408589ee281c04282d714c6002a09fcb4519d5034e1b480eb06d2022c06982e500ce04fc001898909bd145e001877307cf0f7c58142e5827e3294633826b07ce06de0db89dc834b33ac67681b70c2d04fe17280630c9a04fc0d242e580c6097c3a0872d0e4212ac2aa8abd19d9034e1b4808b05ca034c28b81ed15aa019c12f872d0e9a14762558ca08a2f2b5464e80331739034e1b4808b05ca2b5403380030ee60dac06987410e5a12ac2aa8d78806700cc3da42e58012001c1728acb19350b9603182e50a2d146e2558d728a2f018c004800704be000c17c87410efe1abc5658d6f17b21ed4227837919bd011e03380468a27263400287cc8a1f1b0c355855488ff11bc72f413f87c20a34031822b1c02275423f813f0a031dac1d944e585f6364c53e44e1895632ba26fcdd71949116622c82a0834b141417184a305f61b7c25687c70ee60f8411583b7076602bc2e0840f099a069223fc22b07c2367c6c987330d9e2e04447436986d211fc04589710ab60bca23fc90706d1111619085551b090eb61f5822b01050da619f83ad01162d241b443d180ce0f421b4cc9b02960da46538b9f04da17ac1f3c4ab19510f4635c898b0db2113c23786b7021d0eb604582fd005d0de61358b3685fb019c03189a681170ae404540958baa13cc04a42e98a8e0de4201408b85d20f9c23f808b039e0ba41e88d01190e0bf44838d4085d3022c23f810d1a0206fe22d8c2e81170ba404582b9037e11fc26f408b89f226ac494808b02190ba621e82e8812b0ef41dd8095079a08fc1d6844485d304340df847f0572308463c805d04320ba465f44df997e12ac5568d2881170b5c4fb8b57017e022c0ac4087816a021c4a143d193560f4427c82d713ee1b043ff8238897326ac51c808b16ad11fe23f84b3808610f223fc10d097212cc23f872f0956341226dc6350c590e3e1c786870e2512e6086847f0966136c67e84b9049a341226dc10d08fe12cc63884d182f63062259c10d08fe12cc255824b09a112ce23f84b30882092c65d44d18e5e330a259c10d09a212cc23f872f09563092268c10d096611fc39784d100ba12ac63e44d184be1cbc2558919198512ce23f810d096513064ae82f6896712cc25dc63b079512ce60e8c7500ba0e341908d1b064e34620bdc05d005d043607489ab09f214640c989f716ae05ec086447f8966010c25d81bf08fe116c2558c32897b116c61944bb896606fc220845b185512e62c389a0896710f425944b795f6278225ac05f00c62fda259c1bf09660cfc5fb44b3837e04cc257c8fb005d1286477849f948638dc23a8612892f160c4d04481806a15fa0dfc481008606fc240448d97d20c9c5f541bf837e0d9400a83cf112a2ae2242c84f132d120622d8481090a12ac15c8c54890b0a3448d8215090a0e7439f895e890b1cfc608448188b606fc23f84ab0496305223fc38d054611d414689e50d56099452189fc88f30a341ac447793ca11b671b8a4308d10c8612f874104da0c846ef446996661e2c4e1409587921484279809488c3)) (q (ReplayFast.packedGroup 6 0xe9409580e71c86006464c84c9032202b40e141f999ba10a460541c38a320d72089c113171200dc1d2858b0c3600640178061085a2d1c5f940e780ca039a083c1a9020e0e94520806700c200645a38c0a822709ac2c583f8820f0e940ab40e78a22039c36540f188660ebc073c44f014f0efc1ae409f95aa091c0fd81f9059e056c0ae82ff0aa219a204cc0671d9d00de01d807f006e3ca46a9403780fe00ec01b8ad508da321c0128b73185e01841c6403780fe0e9401d8d370b1600dc03f803b1a6e00ac3e687e10a8e0e0461783d9074a055c6aa8ad50b160c045e58d53143e006404c8c8706de08d44ff8113063d02661ec83a5013237341b684f71dae13240c0804985962a0a01dcf2900762e24024807f15aa027c657802516e6078c62a409f80762e240838049839e0c0403f853d174207445d7846f04d63ca45f5828d013d00ee03f80a713721f3456583d9002a00ec6498c3b00c2012407383270a91039e03f8d670b0609cc56580150f9a0f643d38ad5072a0e946b28a1f0032039c1ae86bb0119039e53281910a3101262c1807f0296395c6b182e10b860afc12d88e1058201242df403b959600543d387cd0b060e941808157052e00ec1b7827301ce064449b403b8f4e1f342a383950b0601fc6348e7d065a1004135835d03860af42f9863f0bde00ec07889f313d616a44f84297874a055c1ec8583060201fc00c8037088632bc50f8cb082af160c5058ed30296107a053c0a707ca150c0328ad5072a0e9403f800305f236fc3b986af09923a4c1df898d06ba005466b844f187609ac1b680fd1bee06040af81570031029e04c8ad5072a150c2c183a5060201fc3f08ddb0a8e0cb420080a703860af40fd81f90c6a368c31f8e75052e0a040158acb002a0e546ed83d90fc211bc0328ad5074a01fc12f800305f21f643b986d3061a006416584f718ae182c62a430d80fe0c3467a8daf18ad15261908d628a870c0403f8bd50056162c180807f07fe2eba27bc06106da13dc6df453d97aa00045f6453b84d6335a20ac26b082914e669a85378496335229aca7d1c9a378a106c46f041914b623782b08a5709ac4ee45258c3e084a28ec24b1815036e16b89f716ae3c5c72a867d01b51376032806117fd0d4e1a989d106b1133635587f889270f9450f407f80fe124c0e842b191a61af41588e1305390fa65a480188527019c149438580262872192c0e10627133413584dc80772b3401d838484e7009413941df983609e45db40df841e084418981df138101fe03f80df03fa03ac1f4857d064a053422443e9805203ac1f4430385ce0c0c1f984b08a3702547324513881637b2222c3ff18cd0fa659e87fb0ac60fcc1f484f5088a1832283c26b0189139616384e1824e098a26fcc910002321226ec26f1a711336663826d19b11316163826889530a34555449b88f21d341338ac489170a3462e446d80ca1392232c06117ed11162628108887f02146c8443b948201840328a2c882f1b4c17c440f88be1652020c0210081059e2c08166853f172c14f40d58d420352204c56f0dc50fc62a38b6087d319e45a042e18b060b820c3c3c9030d0e662c1839881df149c077438389ea10fa059c005016502861e680a086fb01844824001836a000203fc07f06fa160c1c182e109160cb21c1c5830dc20e0a196c32d000a2d943e6432d872a2b244c6407f95aa0df43d38e5f061201fc002841b065a0f862c182e1062e1fd41a0834a861b0c3450983d9077e144a1c7c0ed09c611921c1c7a70f9a119c24583910801011605a849b0bba234c02284c506890da62378ada85c72d2c617427387e21f52118c06701ad08b60c88e551dd1087e24a8db3023a113c47b408581da02120ebc25f1231069626a8067000e03de57887a31bb9011e13583fa8003011c000808b03ae06940d084ab00ce0bec12f82f91b261d0435785550c8a09ac07b8067095a1f1c3b183df076e1eb46df8991081e14bc26684a308f61a8c34e85bc83af06940238001011626240d041a5800206a40238ad516862d2400041a181d2006206bc0030ec61dcc1ef8a3101ae26b209dc3df1c3d04de26a80671b7d01464c5844f1dfe0d8a000c047011600042558051026e0a34556891b042a1c3c67540518956014456a851b1b0a09b452d81a51232115c1908699148604ea028c007051a2b54028846d12a901462178d7104da2d142f581e9025a2f62000c047011600042558051026f03ac6c04051808e0a34045800101d624946744001808e000404580511cea12ac09b818d056a2f920c6c1b714d6099c22785fb0b2208fa09bc0470956022c00080510f6a113c535824b19d901460a58137029612ac6b980070f6a113c66f826b13ba1d045a6869901d201446fb8c4081b715443334047808e2d5c10a89f7045202140c684ab043e12ac000804716ae27dc118808b031a036c1168215045206840eb422d804a160c3e687f505c1075e116872503ad08b63928bac81b712ac5ab821513ee08a4042814b01b6068410fc21f0e4a2ab45f5421f8e4a2eba0d0c1a103521c9412a8bb28343092c15a8baa831b1bf4000413f8b0204161ef822c815b2b04046c9430a4a05fa020c1910081011e045801900021bf4046843b015a011c255808b00021bf40c6805f043e07b4082892b051a0682082c5d50116) (ReplayFast.packedGroup 6 0x9860f5819304c20dcc04e8671077e0b043f88def15d9062671e829506ca0eec1de8efb077e0f341e783f1080615340f5818903260b0c130809d0ce210c41a786830bc60a1426d42c3883e00ba0c9cbd1191a30d40c98d3c83d7322469c8c31179a064e115812180ba0232002ce3d06ca12cc00280df0c5e064c2648e2f08de04842a087a909fd04862e5857f096618bc1dc81f101c6157c2a281208327172c2bf83bb077a3bec07182e90806157c2a781219e0204c42fc8619023500162598365058613242788e2f08de05440908e3d076a100c051856f000a014a0a8c19302a207aa090c3b9075e0f24071812085870eec1de8efb07f2100a14ac3d907d60ee41de8c8d077e13241308327191109861b98a53062104660d881188243172c32082c282331bf4560802107520f6c1ec83ef11e60fdc21a82a904c211bc19e812100a6046414282950ace368c01c84ff0776038c2ff834f0649098611483a900422b0437e88f9150a38bc355844f09920eec31780e315f600e4244812102320a146d182610e2217fc18943db877a1fa40f8855f0a8a014a1d4cac10dfa064472a822507b20fbc1fb84350552187c14a86bd08de122425b8e2e844b0ee45b4807c836306c447889d70b120a6c0d18027017a3544098855f1d3e36720d8c225036108ee02e8dc4844b275c094829b004e2dcc112846f140204740ca8da31d3e18b2112c3eb06e21e043af805d1c2230c43f58c08836323c44eb812919120a6c0d180270466318422b81b107b23974542846f15ea18b20d8cb85077905de1ef899480eb089403a81770362006411d8d531a6e3524033838c8477141423a83a9100e321411d8d3487532b0430e8d35075230b20d8c07505ae06c46a98d371a9208b414683df05ca321c44784c900ca1b4439641b185ae0f6c6a6822d05ca06c464543db85ae08b417284c9145e387c1ef84de845b2b041164177844a01d41ed80190972352401383df06ca002c6668015185e05dc0b08a0b0b0a00f473a827f161a252225cc07507b6006422184b908ea14164c48d4c8973282c17843db80ea0b5c4fb89d7048208a41ed8d491796321c01383df00ca12765b9808d185d0f6e4eb83db0887009c5b943db85e211d46a68c33179e322c1ef84f685e30b8c282846519090b8e298878107be321203ac08b00ea34ec2508d36848f017c0014075848e009c4eb8b7305c62f2c6178ccd00be058417b86311416321c1f580cb00ea0232171c4a112ae30ca123c027048d0ace25c810c848f2dcc08684431a010896171822515520acc123802700420f6c17880671a99091e12382b285e328bc17842b39aaa354c3848d48848f2aa4099800b002a0acc6ac82c7048d0ace23a82b30c3a10e602f8c2c844b0b8c296843881e30f3c55c822501e110e624e80210872150c19f8c8a8a871cbc0178063190114b6013849d96e606fc236c46d1ab233440898c3288db11d447c800300be30d426b82c7164d10e66aa8d5308da34da1edc49d1ab20f6c6a6436f816a2012171c36f00320b8c21c8d551aa634dc6a481e707be321c56082b1185e11bc0308780887310e46ac8d4d07be134c6e68e2f0a5a322a21cc4391582127601782f100ca353c0f38d3488730d940178543056212740bf855d0871127629f84fb0873159c24e42e3887235240138b7305c510e61b2802716e6002c01784690872150e23a850505e30bc464245058a0a14f602e8c2c8a23321464681f517ed11a611a8041141a06441548af70f950dbe1b784691a0111b60f38c8688d3354c6aa84691a6e079c146850f190e1f6c2968e4a88d33acc0138b73185e00bc02e8c87141a10a60c883ef08510dbe017836f08871284682443999160174619441f99020174614436f883e3acc250836f158210f21b7c3651866017464582b1004206442378e5511f23ba435582c104ca0a141b78547032d10a621a8936883f009c5b984a1186601746458235032236a415443f9832a14621d7c3b9077a13c457d41e794fa079c0de4087810e13d40c885191585021e27a808715850dbe0108191139e1af218fc427153601f2186c0231d0d0c2624a8b2a85ff117c560804108720d12178cb1119190b3e14289d8811b032c59882fa808303a404681910a3205fc1ae8569111a0102089c2c70225022614d8088855f11d4725429788ae2842069c58100220e8c20980d311aa190c4c941bd87d606f2123ccd11a0a025c61941f9800e09220eac77f08d1070e02f82f48227135c04b41078992025a078c3bb1e2a02ca073c3571869029e07380a7000200dc08381ed015a01940788005004a043c1578cb481e3018456a87a716e611bc62e8c1514d209ac5218636815b000c3bf877301e200144c6810f077e113c05640f1872a1e9c3e6846f07b203c2083cad50602041c032806117460bc45ca410780020c045f883950b061ae40ea40e7814e0a34000803701ce07b43a6892b005e1cb40308a4300522b543d38b7308de29a460b40e7806e029c1468001060200bc030802915aa1e9c5b9846f134a2e5a056c433075e11bc05640a78052029a056c3d90611029e56580150f4e1f342a383d908de0e542c18107006e044c0fc80ad09a629a473681ef0ef20184514876d187a09cc1d5846b014d02b601b87a708de1f341ec8acb002a30fc0308ad5072a)))) (q (q (q (ReplayFast.packedGroup 6 0x146474e818102b60db416085291851042e01483af072629b2081c029021501260818bc9190a00ac0748b73185a04bc1ec8ed706da0604024854109f50126024815c825f00ac3e641038b1600ac27e83f303fa040c1dd84e7069a0e4c24382e682070c0c2438afa808b03c4022817f1a91011609780f1031a01140818d3502663534345828d13020644158819308de126426484fb0a3e1e4c56b41938f920ac4160846f1475040e01283f502060ebc264839306d20dfa0c6cd4f02ff0fd43138224825f10b4078c0411a7e01045e380f11906048c2788177025e30aa0bbc01511922ae2097c04102f6320a091c3bb077a0efc1e783d91856017413c85f1011903c602081231a6605dc27380e901e22b040108191045a0fbc08f8e55058210d415482290c3e38040978ef082ef0eec1e683cf02fd048e11a8023048212cc2148a34822f00ac085c7cd03fa277c794863b07c104260308f20816704ec5204075847201d2020c005008202cc2ea83068167001405980850572006403383df04620ff2059c005010a0ae400c85d51a9a02cc642892300c60b8c39682f508de03ac53e867f11ba397c2248d3509d6352c2278ccb004e042409188ca8167001404282b9003235340758e3d158230b4665805f02c20e3469a824102ca0b040c08142810f03b404380b28083042c08b804082cb292449b814f884210d208bc3a5000a045c1f4814f14820194645824d1901053e0768a41088604ea09fcc8b1912318412c8c80827701942324117874a045c00c811d00ce0f7c6df84d91ab20e3469e411787be045c51282b0822f001407683a506ca0c3420e846880830014784804082173c2400240b3816203b417f8db2806303b427a80308083001402080b31a9e353464281e71a6a03ac0138b7302163212059c365000a041c08b80eb1c7a0f3c55c8b730776009c05982391e29041e27a89db15863bec2018a910705010600281070276353c6a6804100320b1c6f6874101d62b0421c825e8083073c0028365016203b4560804105620bfc27684e309060d341cf831f06b904ee09d804d049a35646828cd1098a355a026c0eb08ce2bbc72f80a1030e13a40264107800a04fc6a78d351996053c00c82c704d2352c0758ac115de041c616414f800a008c1b280ed061a2dcc234413f823a04ec67d80eb1582255c614413b81da021a08ec5850831046602e821a822f03dc01740bd845202f2085c53d005d03de25a88fb1831039e2af85470a9e014a06fc475148d02f615385851da215dc570404b833a23cc0f883bc806b1dbc58c87ee800b001401a804b1a9208c44b3404b817a012a061c66d162502f60d08989199612ac6a6847512fe352c73a8585031a34d2025c04b12ce35245548986809702f402580071552030c32a80df0182352a06fc2c70b960f4c58340c3800e353c060c06701ed02f60038a2713020f7c0c4404b81d2006475d804b058e2c9c282404b9ab204ec6a74035800a00d4025808b1da612cc1508c2906ae29fa025c0bd000e028c1e780c1000e02f405183cf009600d205ec043017a030661782a106ae259a05ec0350086012e05e804b05e60a8435480e7058e195426b8ccf111630c205ec5cb0901012e4898a27047a260a01ac007006a02f403880a3079e012c617817b190d012e01a80bd000e01c405183cf009607e425e4071808601c205ec08b000e34dc1248d3a80e3002411a820f1b52398c06082270922042c55b4035800e00d46a9896700e2028c1e781be80e3010c617807100be0e3469b407581be3c5c113821306660b62025c007049228f201ac007006a028c1e7804b01d211b4268404b97ee03a42574035800e03a402583f71cde0eec57d800712960e8401a84bf11a9012e021807101d218bc00483bd0fd207c4264854514de03240618237053a046c0258117047d01c60048235048236a4060875b029e0c544744005800a01d4255811902ee01c46a48c8700ca02f469b822b027d02f671e8bcb0346009c114849c80e305dc03880150016009c2c080bd023a05940c4c4d3162e1e8c57841658b0210dc642411d9a6a320403287ef089e236a05ecd4f1a7a3234032826080e338f40bb811d1d7638bc23780710312064a038ce3d0536068c0b2802714ee02f40fd8070823b04740ca41898b0206240bb81eb02ee0a540d88c84852b0174130c3ad05f507ae69a81b189a60b120cac58105860a0c1d68510831330b45fb8c2909a60eb4280411d9c7a0a6c0d1802705e211bc500811d032a368c46841198dfa18045608119165a2ca46a48bcb185e0f7c03083b71b7e26443c08509078214bc1c4847a823304640c48019026e353c6168113199506261b2818902fe15a44468197886a01f20c4c4c91c5e11bc1a285670abe13ea08cc02107b20f7c6a78c2d1996044c00c873700fa065c51b856909f605fa002c075095601d40028e3d1796046464383eb031234dc2c084368313068c013822916e6048461741199c7a35544788ac11a6e333407883d907de23cc21a82a9045216041938083161a1cec06282631a020b0411640f180422b0471e822507b5001603a81b1023208e471e8295000a062406f821503d6132413080f116e508e6197833b0472398a0f5c3bb077e0f3c0f583110325062671e8295000a0d940c484c902a23954130801506dd) (ReplayFast.packedGroup 6 0x11bc2c5807f0146100419383910732029c227863501ea00dc1878d8081eb10cc3bb877f0fa6000c02e8c510c16313a060c027140502b600a87c0814700ac2c5807f0fc21f3415e8e048123007404880a3015a042415082f311ea09ac1b58cde81470404733800701460f3c1df80ad0012161406083d5193d030608680c117720cd460e40c1821a018c20a8106815b3b4c053858b1cea030400480ac818300240fe84fd07960e4c59a40918122007205fc05d12c5024604880f5017e3194060844317f5030613582b318ea0e7464e8e6701ee327a05fc2b3017e0304031843d1cce0c846224107820e018c65d40bf874a02fc0eb810681ef112c48c40f581ea04245c484431881036e73a81290b9a27dc06d81dd16e503d607b89d701ea042663281a9193503d607a826b1712337a07ac05d020e399c02e80f5003227dc114832117ba04841f28d7081eb03d46b788b91ae103d607a805d0641041e2c28e750642338a07bc5d51ca503d614c8d7681e30f140d940c1887a307205fc05d00be326c1598c74816716141ff40b187be0422057c3df035902b61ff83d519d5027e1258cde810f049c28340718046007411a8213041e0b0410a8070806f00dc6c14005800a3502038c2dd03720812025c24b0039012602f8dc4806b15bc32180338742230a018c56107ee291200ec01d00fe010401a8c83006600c40258d330116012469f404b820200ca01ac01d0b3600ce00e807f008200c40198d33011634fc2ea808519fa019c1c683071a8900ce020801d00fe332401882b91a7e00cc5c48c82806701fc15c8d3f010a33f403382410582013c0b28c2b030205840a1401d806a0c0402080350062007469f8033190604040248d32806700446a08dab00662d3a024c41309560efc29a8d44803b00d400880410062022c699801d001601c405183cf05e6043407b8002806b00d404f80490062012c01b814b0956021c09f404b806a027c01880490095027e0248035006202442c184bb029632146658d4b1a6a395c1378d4d14fa37cc4ee40918976055a043c0650159012e015858b006e0e941ca87e10f9a04ac237854707020f6400c832d080204ec721859d057a132431f809e809300c401a804b085a01241d280250b06052c0a4812b04e6174422982e1049e27da025c42d00921104665842d088234d42c1814b03a2395c6a5846f03163532024c091011634da01ec0bf0a3100d6018803500822f1c641804913ee08a416b8133007a34fc03283e51b9a0bec26486df015e06045a7815c807b13e40914035808235046648b21163e00c45058d33011634fc01a8cfd026e1874033898b07ba0f8c1c6845108aa15d201ac2d702662d3c1164031806a00f4018804100fe320c020807f009100c601a859b006100f6020803500fe00f46418045171234fa01ec035016200c6020803500fe351c01e8d330062320c0258cfd058e018c28982f51a8a03ac6e985d3092a0c24062816713cd012e03f8041190603b40228d3f00ca373408a84c9051a0c246a24031808200d403f803d1a66351c0188cfd00962d2469f404b808200d403f8d47007a34cc6648031008201fc6a38cfd058e09a40268d42806301fc02080311a7e012c030804f1855012e076804100fe012c0438d448097000c3ed807f051a11e4725847f13cd00c603f8031049a3512024c33f19f9011603f8106807b00d403f8041178e04746418d47007a33f4163806305ea374c06289e708ce173c32c84c909b2048c69f403d806a01fc0208bc7023a320c6a380ed008a34fc01e8dcd07ca0dac264874115de09fc4f382630582194c27b815b13da30ac0ba817304f5011603f84f5024500d601a8301009200d4022804b00320244059801901822d2464240c1853201bc66540b3991a0a646a7406f80c60b1c26b83191d9e0bd43bf87410d0201bc76d404b820600d2024c035008a01240258091806e3522025c045006a012400c8ebb00960b1c012812b0122148c6654091804a0744095846f1a962b5c1938d4c80df03040a2404b806a01146aa8d070092353c037801500a101260fe8627086a012c7864035808a01046648d471a8233f402480b31906018c2918d4309ae0b1c0488d3f09260ecc1f280351a89024600884d7058e028c1e78090818303d406240b399fa350426b80110166030469f40b39a82135c1638cc90086024604b8c2a809301046648d471a82011467e8bc70092320c14c81131a7e30ac3748ab9024600541cb4049808233246a38d41008a33f40898c2b002a01440218d3e808b3acc0228049168e02cc0378037041a0742037cb4b186901260228041199235040208d4709a6373464180491a6601bc0a98c2a811b1d5c5918a21066d01be2698b21163e018416282fb05ee097c17a877b07ba0f8c6c9876d0e8238441d885551d4e0f0c22885748093134c6e68c830266008c0248b4f16e501262698dcd190606440b24045808a03c4024806f179234d4642808d168e30b2046c22b00ba0d24046828d07b223b46a6406f8c4e01bc5e28b9b171e01741c68bcf11da00a40a88b8680df08e401480e90c4e002c08583d907e605441dd8afb0a32024407184b106b6121c0c085c50afa01bc09f812f06da30ca037c06f0bed054608583f301d200a40fe84e702a20ed41a68393090e0cf41ae412f8776)) (q (ReplayFast.packedGroup 6 0x52c04a411789f22a22088c3111b1d03ce1888c5681c3017c20b8b7c817b03b427a8a93088d02160368084812709bc0a682f507f60f1c09e80f2810b02f40708117017a04440428121002e04e402f845704de027417981ef12fe09a40c28683099a14bc25280930bcd04e622b826f028e0bd41fd812b078e19fc708868311961fac2f384a70a5e024e049868508f9048600b8121005d044608b80bd010a04446204117810a02f408b826f0272115c0a380fd847a115c137809d03de25fc19182690cfe1a0c239828901fa179c1758142829b115c13784ad06b20fec1e3877f0fa20a243f585e708e619dc0a1c2c9012504e600b8ad30243017c02e80b9016a329208bc26f1896115c0d78187189e174404e81ef027209a205ec085017a2d2c00b8c53054201441b589411b6a300205ecb4b010a005c05e8051022d02f600b82f30542000c1b580bc822f115c2ac826f03de02741918269099619fc341828901fa179c175816d02dd03ee22c8ad3017b05dc0c640858fca02f404280e181c2313207ac45b0171038600b82a106a20d5c0908ca6810b02f407080850172116c04280b904de0c8c179833f049a0a143538bfd02ca313a070c0bd01ea02e4137807f06460bcc14686ab01c2031402f84ad1ae903d605e826f002e03b4005802f06460274146868301c2017407a80b5195503d600b8143042d03860c3839b189d02f63f280bc81ab005c00782031b4e0e8c110818f06f502f605e80d51696005c03f8c451846019c0b040bd81aa045c07a85d5002e09bc03f80e1013a0a14146867f1ba6098c16080fb02ea02f46fb844f06c20d8c21183d71d1e19aa05ec07f017a311a07ac0d501e9045e06a801704de01fc07a809d0542374c0758db5022e0d4460e80c5189103d613780e1013a0a14146867f15a604fc0b2829280db088c00989c501ea0974572806c81eb02746e9896881ab005c03f80ed001603d406a80fb805e0194030802117f503d61c28e97016e09f206ac0ed002e002c06a801715a61164030802118010356017806104de005c09982f305420c8c35386ab1c6e372c144826307be094c4d684a3070e0d7c1b083bf08220b6c22783ab080e061407e80fb0a5e0b7c286832901a9037600b8035072a264a050c0b51a4d023e6d8845f01ea02841e7811f157e053406e808e832f03ac01089528067064c1a68ebd00650636030818c83170f6420189ad0abe062a0cacd7b062235da0c9c56f073e264a0c6c067184104462c1801707da0e5409a898d1326044473e8a4e83170e1c4c9418782fe31420c0c17f1891051e0a381c282ff19c43ef809c82f3135c1e94177816a2ffa0baccbb017a346a0b9cba5016a2e62051c06102c1025604a87c10baa025405189ee82cf311462981af18b105861ef8161076d059601080bc82c30efc4bc4031833a00c20aec0ef06aa17da0abc267053d054e60181af17fd054600b87c0829f32c405a8d2a8297001c1ce40df892a173c06f844c80fb065c213807c828f19fc6fb414580ca01846014143842a1592064c61f0502066c064413f85fa0df405c410b8c3e042a064c0c9029e0aa2085c10b041d01b617981c500d904ee4ad8524825f1334151412d8d6a29d458d412b85f6364c24d40c392b62abc27780c2825332940d78ca8824f31f40d78c78822f2fec63a81171945032e10e81ff161502fe05f80ca8247157c1fb83ae807300e41074121816a02e208ec2030259045e1e28256822b06bc5f8827918b9043610a82168217084c10e82d1050100d62c0803481ef01fc15e40df8b96059a053c1b5014d00ee0da803a81b701c469b40c1836a00aa038c071005502f6075821e811b113c04640b785963892039c5cf08ce02dc2bf8187014218340c184c300e6090a031c26f018900ae0158063008102ce13788b88147118c279851b08c2103a044c0030111026604c82a081131d8c0ea407792962bea031c0b300ee018c04480ed1cbe11bc129802a811300ac0318077014602cc05e802f0112030426e408985e60954346808918d902f607480da816701dc0bc80a300ee00ac1258c6918ce04a407b40a380ee028c031802b01da397c2378a4681472e24015807700c602cc05180bd005e01740608c4a817b037c05e85cb0b1218fc523846f11bd02f6099802f00ba313c52d8442814701dc0158365005e01740868327017a028c62a40bd86ca042c1f580bc821b017419383650542092c24f80a3182902f605e803e8217028c62b40b39cce01de031810b021a03fc0598a4100c2009c07480768167009c0598c66821b03fc031810d01830054060410d8056042c4a680591899042e08380ff00560d944a680a30496304a084c26d0189041e145820882030bcc12d872305822944742406380560d94125802f00c6317c52f80a30031018e1b2806300ce017c63380a317e503de2508c6c819731e402f8bfe81531a64521848480ef2dcc600402b8056007201bc4c905f21b4c17d86df0196048405483a7030201dc0af8158805700ac01b824b18c9027e0d68a19161d00de5c4802b006e027a07ac3cf158500de01b802b01470f3c55c83bb0a8205da01bc17b005600dc1258dea806f097c48c8c0c805700dc08b80a3048a00ac2c580a70889024616384d71dd609941678146806f024408b802b159600543f087cd0a8e) (ReplayFast.packedGroup 6 0x884036807304ea0a0402a809501361cbc14682ef1676319204dc0a1182902560908cf281270b1c0bc406f806601bc018807783fa01da037c0330062005c03d84cf0a0600e41df83c9042a08741108305010601bc036827500e6003c140805501c2024c0938c748127017413c838d1781020e281821d099e005c13a80c300e501be01984cf0a060c14110821d079200c401c807b002e01b413a8073001e0a0402a808318862fec624806f1839020e01880330072140c10a84cf077e005c0a9808308ee04540378c24810702fc1c68c5480f70c9c0184077829204d42f4831680e70f24235807680db140c110821d002e09d414084cf079a0f2430f800f04260d1c18a80c707ee047c235894a80ab13c40cc82d102b100e600b809500e500ce07c80390066337c018815519d206bc03d8cec806701b40198039002e2d2c01882f3099a05c460a4033807200cc02a8ce1181a01840fa812b0126339a02ac0330072020c05880548107005c0188c1100c20f1404181d319e5020e04d8124807303e401c4079802e02d2007c00f0406369c3da83a313a6020a01cc06d0071014607580de8073014401c8c41019605ec64d405180f200e45a5805117122fea028cb4b002e014405a8c1c810717cc2d340798062005c01c8b4b02fa310a01cc03300f2028c041803900f604640944039802e00c413a803300f2028c04181af00f602d405c81131b1202ec01c40cb802e02d407a40bb843a12440e44083802e02ec652805d04560fac0e982fb010616046c040bb802e00c413a80bb095600e46c0821d095102ee00b80311b0602d405c805f058e074c1fd81571b01028e62581af00f6313a01cc039044204ea03ccb4b00f100e601c81cc80f300cc03c8055835e005c03d805502c2309405a814480f7005c01882750b9604942c084ab0c7e0e7c14f815d04ee0d8c3be846b08de10ac31482850d2206ac5554079802e03ea02ac3df07ce1dac3b78d9f1c2226b43c58b1a8067005c0be803180f200cc3f2801700aa01e40188c0f054200bc1a889af18ce25cc6e44055806201e400b80550052002c0288b4b127d015603c807f0062015203cc06d00f601e40188ce3099e140c1df82150622339c12680938956339203dc07b00f102161268cf280f700c400b807b010a33c40978cf7023a304c281821d0442085426783bf176209e463580c9054a0c1c100850b1bf102166098515099e02f422d8cc080f701ec217811d099e0efc2818215062201ec1e68743002e00c40d78085022e024c569805f0956330a050cbb304f231b2049c4ab182902165da8c1704f231bc05a808480f7133c1e685030e8608541df851500620c4403d809319ea045c22d8cbe8127005c04a80bd010b116c662407b802e304404a8c1680f301e40188c13169633aa03cc0d5006201e403d80310126303c01881af19da12ac0424093806206bc04980170145024e60a83df002e06242558c16810b00c467780170caa0a844b9823b1b6a319a03cc03100f201ee66f8b4b181901e600b803100f2303c5d688ef0c0a25d46da8c6700ba0fac4fd4079802e00c4150845904e22fcc4af8db480ab33a45a58c10806301b404280310067032c152807f01ba0b82018c031010a133c28183cd077e08543a18033188a015408b814080ab00c40198c4500aa35f403c81131a3101e60188033188a021406582a5021605ec64f4033810a140c26783cd0e8608541df803100aa115c019826f022201e4255811704b2346a03cc457010a140c10a84cf077e09bc0888139010a032c152810b074a08f4079403380aa115c018826f030212ac12c8c468063021402a842f002e133c28183cd077e085401980a101c21cbc03c8d2d023a16045df8279006231ea03cc085085e133c1df8503042a1cbc1e68743002e064c06587f70216024c02e84ad05f20d4c3b188f90da60a24143818b08e611c403d8079075e069c0b58169019e033475e869f01a1024e06584cf0fee042c65985810125028604284cf079a005c02a842f02ce12ac2c0811d18b6024c611806f00623002049c4cf0a060c141e68017014100ce04980548063008401880328127021404984cf077e140c10a80e10175042e2818221099e048c08580fd95f6080475e83a10b4d02860748a090065024e04284570e5e0e9411e80fd014212ac0498c248143021411e8457074a309c049c0a1012503f604283a5026603f20a0c0e11a3104e611e8d1c82232df43778df681e7328c02e813881770e9407e40a988ae02a2050c45715e20504134405580aa02ec6bb8c53010a005c2678503079a0efc10a874301c2349c08b8d8d01e6362c0f380a1195903ce2818215099e0efc1e680170c021604069848d006609e40918cac8177021478480f30176116c1268d2c81e7093462c40bb81da13d456189db008a146405d8b76807b011427a8ac3007a276a02ac08500aa03cc62184cf0a060f341df82150e86065408b80e11a2d03ce07980850956133c28183cd077e08543a1811101c2045c1268d28824302fc1c641118956093462a40f3810a133c28183bf042a03cc0708503042a133c1df8121049a0442090c4cf077e140c10a8311002e160421b814e80ab02140908f090a2a133c28183bf017a08540a180e10622015419141438622122c19140f381e604f61df84ce8243))) (q (q (ReplayFast.packedGroup 6 0x36240468d8680f3092c03c8957181d02060498cec80f300043978957182e0b1c12d8957013a30540498c1280ab010c02a803100f2007425080e9049628fc104826d064e330203cc03103410156021800900aa0174074808114fe1f9403c802e80ab0024074808114fe32e428184cf0fca08541df8055011229e423a897f00da0282044c4ab064e02fa02ac0e90012306c07580070056015413c8089176e034c688408180120242021c00901d2010c6848b430062092c67e404380120204021803119a6140c11180a3186d010e00e833f0102092c632804308b63032040c0090102069469f805d19be000413584e51ae9020600480070062017466980810e8202940188215044630dc1e28b7d14321ad2004c0710012001c33140938b96024a055c5330559027e11781f7054a03cc2c281f70b3e15e474586248103372c521812c80fb02446994069806e1f9407f8d32809b3a2c2cf403989923772019c04d010202b405580330c9a173c2338483007215742b0853f05aa01bc00e80ef07ae396455140398b9e02b405b80ab0066193403f84c7069a03ac71e841b15de0544195807d00e2012c01c805d03b201a461b809f17a502de0758b8c815b02ac233807f0de602da055c0310b9e119c0758449015a123c02680bd01562b7c06040bd8b9e119c07584490906123c01880330c9a0e3c05e834d03060e7c323835d01c603064d885fc817b073c2e7846701d61124241848f15de38f4018838f069a0e7c1ae842511aa3b04323820704a20cec05e8b3f0bf902f65598210815700cc32682ed017a02ac49a40bd8b26149c5714033806601fc0be8017016f01c402840338062031c01980eb015900ce17986ab016e02f406080330d861c8c0f6874d16be3172060c031176a2fc42958bd0817b119c6d940b788ce1ed205ac7e508b630ea03dc0bd158501e60338a2a806f02846af807f1ac601bc69c807b00ba0c045eb807900560f9401b40a180f200ac03d805900b900de03d805d00f200ac0328dbf026e1e6c6878d6b05ae27dc7648229006e30f203cc079187a01ec04bcb4b00b901e605080791abe01ec02e80971a1e019c0cb85171ac5025e00980b480f3160c012807f1ac601bc69c8cd900f6017403c8d0f0e92135435286a90fca30f444582c1042208541e28b7c80f301bc03c8d3880f701ec6b180cb1a7203145eb84cf0a060f3c05b83bf043a30f413c802b054a042c68780cb1a721f9461e80a319b101ee0608d6b019634e403d8515079e02dc66c80bd187a025c68740c181820ae46b140c1895635a406084a11abd03060658d39092e1f9406040cb84963362062c0a1085e0472050c0911a71025e04b84c901420eea04bc2c7012d02de10a80cf0a0634e203dc4cf1a7210bc03d408f887a0054047405d816e30e407a802f00ba00ac03780791a6902de3f2853880d30fac1f28d5a80a301bc025c0411a6500ae025806900a20074015804b01963242034c04b08763242015c0ed0056012e0348c63002e012a034c0c501da02dc649806919322bcc2ef829718c503160628327192d031605b8c93018a113c0878249191d031605b8c9300d2326404e8e111db6193c63986d5191d01a604d806912122fe2034c06901830374057c055005d0146648805100bf01bc3f2801c80a3323c5fc8a2900061dcc057402b992202dc6498c630056115c2c0826f016e324c3d88e57193100ae05b8c9318c6115c64b802b0c9e323a015c5d90181009e02f80ed02aa00ac05b801d004e0824126826b00a231b202fc05f003a1764083405f804e23bc02f8c6f04d20b0476483571809017e17986ab006202dc0fb82c704d2031402f82671d89017e163866316de004c1428bf304ca017c20540ed81da005c018896b192903ce1088e8d0a66071a076c107003902de07680eb01e6007405b8151192902de0138c9918e60b1c05b40f3804e32640768c7305e61aac2838c6281db011401c40b784d2318a01cc03918e603cc0768c95016e03dc07f801c81ef3a5c13e838481e73244514802e81db00e463980ed192201fc6478aef015a397c2648a2908de1eaa01ccb491921009e01c802b004e2c0201cc0eb005e00e41ce843e81cb0adc15d81ca81bf15bc2b08afb099d037627c80d581d20b92023c2c700be011a068c06f1a79033611780cc819f086461e408b8062022a066c625059a0b4a063c0010039030e06183270066029c0618301018e277c5f340c78066031c4d180c3064e0e54019830117e203346c486e903c63172066c0330186032e19380a6818f0c045da803303c6305c00a80e481873ca4060c58301ee0b8418b840506820d2c3cb8408817f343c1888d128177067c08d40b99752028e28184cf042a02861df80e0813701bc00e40958f660eea037c06f012223c4060409180de0c9c10481b50625020e1938d6a80df02540da807100de029c29b407780be0242037c1b500e201dc04a81b500e201bc04182550a6d020e29b808301d606d45a5851d015a0c4c1044095820606d4038807700f6092c2508cd2810714ec104407b841206d41358313009a335a03bc24b19b501be1258cd280ab0154639805d1835015602f897680730004019c01d00631f94018803300ee00e40198031099e0f24007403980f600cc0378031002e020c267850300720efc1828215043a) (ReplayFast.packedGroup 6 0x2c193800300621afc104400b800e02140014005800e000c018801d000200140058cf519e6004467083df0506367c00789ac80230a0c6c982dd1bd2000c1808012801700140018031003a029c00180050062007400880170016015c5d540118006000467c80c304aa339a002c0050022005400bc4d307be0afc141876d1b3e15641d589ad089e0efc1c3835c802b001c0018031003a00442c0800305ba0a0c6f48d93075a31a403c80138bea2eba008c003000e00c400e8013000600c400e80050506364c15f876d05ba37a426983b3002a015c0084015800600c400e8005013a384400f85810506364c16e8de9072a0aac01285f51731004e01d8ce0802317d45d54005800600c400e8001000a030c6734005800600c400e80010b02001c67a83a506ca041402c8099045231bc00c87610e6e008403c80050f95003e1c382831b2602743eb82bf11c21a2c146831d0686170c1b385bc800f000c018801d0066001c008800f00162ec2007c0030062007403f800700223c2400082bf013a23846e987d70016004c5d9800300022ed40188109051a2e94725846f0081001e003800300fe00c400e8001001e00b40338413077e005c00a83a30b02104c0018001002e1ed429083d7084a16840f480331d6601fc0008031027e0cac038838b08de0a2c0f289e6802f000c01881cf008a01d200ac001057e1db4470801501b22fcc02d8c66802b378c6778ced037a337a007c00300620074001803300fe000415f88e10f3a3c24007801397662eac5da81bd1731003e1418d9305ba37a40f68a81051d001e0068003001e08ac018801d002a12cc1bb807f000e2eaa007c0030062007403f8033000200540278c6518de03b4145802705ba05fc6f4844f03761ed40f6817280170ad4001400788b22eb2001c02f0136000c007801315460e14133800b03b6001c105400f800600ac00b822f001e04fc011807a805700ac00b8003001e0cc419c8e9705b2090409f402b802e000c00780cd03e62a8c023813e802f000c117858503ee2a8c00b82210af200ac140823303c20c6c035402b809a3a2c38a8e18802f000c0fb822f01e5001e16084e08007000c1b2806f0096010c01c4003813600d43f2800f00ba00dc00b83ed0056000c6e6840d099203540034003801e017403280030ee6378c1e28299183500de01b87e51876003c02e8061002e0fb4078802a807301240154035806e003c02e8d5d19a600d4003824b1a661f940fa8c36806b01f401b8d5d001e01743f28c3700c20f1401a8d0916ae0b5c01e803900a900d60078034807b08540af84c0806f01fc01e8033006e01a461b4049801e2e2402e403d80fe014401e8043802e020201ec00f00ba00ac00b8458806f025c007c05f00a6003c15c80070092010c01b809d05ba1a0c6f4803d183632e44ac826f19f6140c00b810c807b014c00782b9000e010c01b8ac3077e0c4410a803d041d0126029800f00fe010c01b82a1013a374c0318c0b0092334a031c053001e0ae40318006808700cc007c04300a6003c61d83cf099e026a002c00501cd01de0028076810300146da403d800a00f2035c00500d501ee0028de080f3001437e4073800a38f2038c005165501b60028edc80cf00146d5400b800a002a02ac00502b5003e021805300de036c09e845b1a1a133c28180df042a2cbc085802b04f22f54007811c80a7027c038404380a6010a011c02311d60704110845d050101360f985850099014e0028071002e26da023c235052239e2021c043027a026a021c0050136273404d80170a0608741108515099e010c03982750abe0a040988e130175010e002809b002e002c0108503042a00dc02180dd0622001a021c005006e026c00b800b004200ac28182150fca077c02182790171010e0598c0a801b0014006404180e20ac201ac5ed00b9001e0038d610086359c020805d006a0f44689404380fe3584003c0351a26001c020c0350082359c179808f1a26091c61f4041806a10bc0208db1079e188c04a4041806a344c22d8c3e806b00d402e8041169630fa01ac0350206358201ac0431ace00d404184a11ad900d60238d6d000a010c6b38041187e0a84759823b0c2a00ac2378191004200d402940478086359c23a897f19b9010e01980370086017403d8515003a040466e404380fe358402080b1187d01063f280d0801300fc2eb830a800f25c402e400581d60014003804301b6002402080e91a1a058c28184cf096608541df80e11875010e0048091000b03ac56a800701d200c40028043049632fa021c0eb000e2b540208031000a12cc045804313f235ec0238c428087010425980070496255c4af404195aa001c0758041008600c400240438082001c00480e901d6343405a80da8083002407481b50032010402e8067000e00240758ad501ae3572020c0e9036a00645a48001000e03a407581b50032360c0438ce8800f2b5403c806f00aa01e4004800700ba135403389850085001e0218041000e002403c80e90fca02ba003c06d0fca001c28a8503099e037c110821d13a6032407280810236067407e4081800e02ac4e5406d81d601b408e4079808600c402080550132010c02a800100f212cc0448cef09ae0b1c1ba8e17013a02046754089800209ac0db82f3013a0a8410d86a70d563844054850706f2)) (q (ReplayFast.packedGroup 3 0x60018031003a00041938003056a00c403988c7041100060058007000600c400e800300020afc16e809d05061c046f48dd31c22364c2fa8015001e00245d98cc30036003403b8c148013005400182831b3e02743eb8e11057e391c0088583092e00a427e83d9001200fc26b822b18bd0046008801309ae2c14177878e802b0bcc00a82a1000600c45d9800d182a0d446368497008233942378614802b143c0014013998632ec23a82af06e20a141ec83bd0fd207c42a2806c80232ecc5d28b051755003e0018001198a000c00082831b260b746f485f5176a003460b833f12ae31bc24b8ce68017001c0018031003a) (ReplayFast.packedGroup 0 0x600c400e824b000600140008031003a000c15a80731759))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29843 : (runProg 6 (evenMask 217) (s29843,get4 s29843 0) p29843).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 12] [15] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 12] [63] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h25 h50 h51 h54 h55 h57 h69 h74 h75 h85 h89 h98 h116 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u116 (R u113 (R u98 Z2551 98) 113) 116)
  have u52 := (R u116 Z2628 116)
  have u53 := (R u55 (R u54 (R u49 Z2682 49) 54) 55)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s29843 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3881,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u116 Z1030 116),Z5684,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R Z2027 u119 119),Z6898,(R Z2027 u119 119),(R Z2027 u119 119)⟩,Z2999⟩,⟨⟨Z288,Z4443,Z288,Z288⟩,⟨(R (R Z1358 u74 74) u89 89),Z5956,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2217,Z7082,Z2217,Z2217⟩,(R Z3206 u118 118)⟩,⟨⟨(R u75 Z541 75),Z4938,(R u75 Z541 75),(R u75 Z541 75)⟩,⟨(R u32 Z1573 32),Z6294,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2345,Z7404,Z2345,Z2345⟩,Z3445⟩,⟨⟨Z724,Z5253,Z724,Z724⟩,⟨(R Z1814 u97 97),Z6648,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u116 (R u113 Z2603 113) 116),Z7801,(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,Z3708⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z4047,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨(R u85 Z1126 85),Z5738,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u112 Z2065 112),Z6939,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3042⟩,⟨⟨Z309,Z4615,Z309,Z309⟩,⟨(R u32 Z1420 32),(R Z6034 u74 74),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2243 48),Z7143,(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u75 Z564 75),Z5058,(R u75 Z564 75),(R u75 Z564 75)⟩,⟨(R u96 Z1607 96),Z6367,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2385 112),Z7465,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3495⟩,⟨⟨Z774,Z5312,Z774,Z774⟩,⟨(R u116 (R u98 Z1858 98) 116),Z6741,(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,(R u116 (R Z2677 u114 114) 116),Z3763⟩⟩,⟨⟨⟨Z180,Z4163,Z180,Z180⟩,⟨(R u32 Z1216 32),Z5813,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2122,Z7001,Z2122,Z2122⟩,Z3081⟩,⟨⟨(R Z347 u69 69),Z4733,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1466,Z6098,Z1466,Z1466⟩,⟨(R u112 Z2281 112),(R Z7199 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3327⟩,⟨⟨Z638,Z5104,Z638,Z638⟩,⟨(R u96 Z1652 96),Z6422,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2429 112),Z7532,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3560⟩,⟨⟨Z921,Z5526,Z921,Z921⟩,⟨Z1928,Z6791,Z1928,Z1928⟩,(R u55 (R (R Z2813 u51 51) u53 53) 55),Z3822⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4327,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z5849,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨Z2165,(R Z7039 u74 74),Z2165,Z2165⟩,Z3147⟩,⟨⟨Z401,Z4858,Z401,Z401⟩,⟨(R u32 Z1523 32),Z6164,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2327,(R Z7258 u74 74),Z2327,Z2327⟩,Z3385⟩,⟨⟨Z676,Z5147,Z676,Z676⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u114 114),Z6590,(R (R u98 (R Z1762 u97 97) 98) u114 114),(R (R u98 (R Z1762 u97 97) 98) u114 114)⟩,⟨(R u112 Z2474 112),Z7604,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3649⟩,⟨⟨(R Z984 u81 81),Z5586,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1990,Z6856,Z1990,Z1990⟩,Z2965,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3975,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 Z1070 85),Z5702,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u48 Z2035 48),(R Z6903 u74 74),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3018⟩,⟨⟨Z292,Z4467,Z292,Z292⟩,⟨(R u25 Z1371 25),Z5970,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨(R u75 Z2225 75),Z7092,(R u75 Z2225 75),(R u75 Z2225 75)⟩,Z3211⟩,⟨⟨(R u75 Z548 75),Z4979,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1578 32),Z6316,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2350 48),Z7414,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3451⟩,⟨⟨(R Z746 u11 11),Z5267,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨Z1827,Z6704,Z1827,Z1827⟩,⟨(R u113 Z2616 113),Z7817,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4115,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨Z1148,Z5744,Z1148,Z1148⟩,⟨(R u112 Z2073 112),Z6946,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3046⟩,⟨⟨(R Z321 u3 3),Z4635,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u32 Z1431 32),Z6048,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2253 48),Z7150,(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z591,Z5066,Z591,Z591⟩,⟨(R u32 Z1633 32),Z6373,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2389 112),Z7472,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3501⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5362,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1875,(R Z6751 u74 74),Z1875,Z1875⟩,(R u54 Z2748 54),Z3769⟩⟩,⟨⟨⟨Z184,Z4179,Z184,Z184⟩,⟨(R u96 Z1229 96),Z5823,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2133 u97 97),Z7008,(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3094⟩,⟨⟨(R Z352 u69 69),Z4757,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R Z1490 u21 21),Z6110,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2295,(R Z7206 u74 74),Z2295,Z2295⟩,Z3335⟩,⟨⟨Z650,Z5119,Z650,Z650⟩,⟨(R u96 Z1656 96),Z6442,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2433 112),Z7539,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3579⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5541,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R u98 Z1951 98),Z6798,(R u98 Z1951 98),(R u98 Z1951 98)⟩,(R (R Z2890 u118 118) u119 119),Z3830⟩⟩,⟨⟨⟨Z247,Z4347,Z247,Z247⟩,⟨(R u25 Z1310 25),Z5857,(R u25 Z1310 25),(R u25 Z1310 25)⟩,⟨(R u98 Z2176 98),(R Z7046 u74 74),(R u98 Z2176 98),(R u98 Z2176 98)⟩,(R Z3155 u117 117)⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4882,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,⟨(R u32 Z1534 32),(R Z6178 u74 74),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2332,(R Z7265 u74 74),Z2332,Z2332⟩,Z3397⟩,⟨⟨Z688,Z5184,Z688,Z688⟩,⟨(R Z1786 u51 51),Z6598,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u112 Z2478 112),Z7630,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3660⟩,⟨⟨Z989,Z5618,Z989,Z989⟩,⟨Z1995,Z6866,Z1995,Z1995⟩,Z2975,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3995,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5712,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u48 Z2044 48),(R Z6910 u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R (R Z3025 u51 51) u57 57)⟩,⟨⟨(R Z296 u69 69),Z4511,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u75 Z1394 75),Z5998,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2229,Z7099,Z2229,Z2229⟩,Z3256⟩,⟨⟨(R u75 Z556 75),Z5001,(R u75 Z556 75),(R u75 Z556 75)⟩,⟨(R u96 Z1599 96),Z6324,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2361 48),Z7421,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3462⟩,⟨⟨(R u75 Z761 75),Z5291,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u98 Z1845 98),Z6723,(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R u116 Z2662 116),Z3735⟩⟩,⟨⟨⟨Z159,Z4131,Z159,Z159⟩,⟨(R u85 Z1177 85),Z5751,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2084,Z6956,Z2084,Z2084⟩,Z3050⟩,⟨⟨Z332,Z4671,Z332,Z332⟩,⟨(R u96 Z1445 96),Z6069,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2260 48),Z7157,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3319⟩,⟨⟨(R Z617 u74 74),Z5070,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1644 96),Z6392,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2404 48),Z7488,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3510⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5417,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1896 u53 53),(R Z6761 u74 74),(R Z1896 u53 53),(R Z1896 u53 53)⟩,(R u54 (R (R Z2757 u50 50) u53 53) 54),Z3810⟩⟩,⟨⟨⟨Z188,Z4239,Z188,Z188⟩,⟨(R u96 Z1238 96),Z5827,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2140,Z7015,Z2140,Z2140⟩,Z3109⟩,⟨⟨Z359,Z4785,Z359,Z359⟩,⟨(R u85 Z1506 85),Z6134,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2310,(R Z7213 u74 74),Z2310,Z2310⟩,Z3352⟩,⟨⟨Z660,Z5134,Z660,Z660⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6569,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u112 Z2437 112),Z7549,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3614⟩,⟨⟨Z941,Z5564,Z941,Z941⟩,⟨Z1959,Z6805,Z1959,Z1959⟩,(R u113 Z2930 113),Z3849⟩⟩,⟨⟨⟨Z263,Z4379,Z263,Z263⟩,⟨Z1327,Z5868,Z1327,Z1327⟩,⟨Z2191,Z7068,Z2191,Z2191⟩,(R u54 Z3163 54)⟩,⟨⟨Z472,Z4904,Z472,Z472⟩,⟨(R u96 Z1548 96),(R Z6200 u74 74),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2336,(R Z7275 u74 74),Z2336,Z2336⟩,Z3417⟩,⟨⟨Z697,Z5192,Z697,Z697⟩,⟨(R (R Z1791 u3 3) u51 51),Z6618,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2482 112),Z7773,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3668⟩,⟨⟨(R Z1015 u52 52),Z5649,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z2010,Z6883,Z2010,Z2010⟩,Z2985,Z3870⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4015,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u54 Z1114 54),Z5730,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R u48 Z2050 48),Z6932,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3034⟩,⟨⟨Z300,Z4547,Z300,Z300⟩,⟨Z1404,Z6024,Z1404,Z1404⟩,⟨(R u75 Z2233 75),Z7106,(R u75 Z2233 75),(R u75 Z2233 75)⟩,(R Z3262 u119 119)⟩,⟨⟨(R u75 Z560 75),Z5027,(R u75 Z560 75),(R u75 Z560 75)⟩,⟨(R u96 Z1603 96),Z6346,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2375 112),Z7458,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3488⟩,⟨⟨Z766,Z5304,Z766,Z766⟩,⟨(R u116 Z1850 116),(R Z6731 u74 74),(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u116 Z2673 116),Z3759⟩⟩,⟨⟨⟨Z173,Z4147,Z173,Z173⟩,⟨(R Z1199 u119 119),Z5795,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2110,Z6963,Z2110,Z2110⟩,Z3075⟩,⟨⟨Z336,Z4703,Z336,Z336⟩,⟨(R u96 Z1452 96),Z6076,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2274 112),(R Z7189 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3323⟩,⟨⟨Z626,Z5077,Z626,Z626⟩,⟨(R u96 Z1648 96),Z6414,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2408 48),Z7498,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3553⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5505,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z6784,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,(R u55 Z2797 55),Z3817⟩⟩,⟨⟨⟨Z192,Z4279,Z192,Z192⟩,⟨(R u96 Z1245 96),Z5834,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2155,Z7034,Z2155,Z2155⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨Z379,Z4831,Z379,Z379⟩,⟨(R Z1515 u89 89),Z6142,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2315,(R Z7224 u74 74),Z2315,Z2315⟩,Z3378⟩,⟨⟨(R Z668 u69 69),Z5143,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u98 Z1753 98),Z6573,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u48 Z2467 48),Z7566,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3619⟩,⟨⟨Z967,Z5580,Z967,Z967⟩,⟨Z1977,Z6848,Z1977,Z1977⟩,Z2946,Z3856⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4427,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R (R Z1354 u74 74) u89 89),Z5872,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R Z2211 u11 11),Z7075,(R Z2211 u11 11),(R Z2211 u11 11)⟩,Z3181⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4916,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1558 96),(R Z6224 u74 74),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2341,(R Z7292 u74 74),Z2341,Z2341⟩,Z3434⟩,⟨⟨(R Z719 u74 74),Z5223,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1808,Z6628,Z1808,Z1808⟩,⟨(R u112 Z2487 112),Z7780,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3701⟩,⟨⟨(R u116 Z1022 116),Z5671,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z2021,Z6888,Z2021,Z2021⟩,(R Z2994 u114 114),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z3883,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R u116 Z1031 116),Z5692,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R Z2028 u119 119),Z6899,(R Z2028 u119 119),(R Z2028 u119 119)⟩,Z3005⟩,⟨⟨Z289,Z4447,Z289,Z289⟩,⟨(R Z1359 u74 74),Z5960,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u75 Z2219 75),Z7086,(R u75 Z2219 75),(R u75 Z2219 75)⟩,Z3207⟩,⟨⟨(R u75 Z542 75),Z4939,(R u75 Z542 75),(R u75 Z542 75)⟩,⟨(R u32 Z1575 32),Z6298,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2346,Z7408,Z2346,Z2346⟩,Z3446⟩,⟨⟨Z738,Z5263,Z738,Z738⟩,⟨(R Z1815 u97 97),Z6650,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u116 (R u113 Z2604 113) 116),Z7802,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4051,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1127 85),Z5741,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u112 Z2067 112),Z6943,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3043⟩,⟨⟨Z310,Z4619,Z310,Z310⟩,⟨(R u32 Z1425 32),(R Z6036 u74 74),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2247 48),Z7144,(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z565,Z5060,Z565,Z565⟩,⟨(R u96 Z1608 96),Z6368,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2386 112),Z7466,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3496⟩,⟨⟨Z777,Z5330,Z777,Z777⟩,⟨(R u116 (R u98 Z1860 98) 116),Z6746,(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,(R u116 (R Z2678 u114 114) 116),Z3764⟩⟩,⟨⟨⟨Z181,Z4167,Z181,Z181⟩,⟨(R u32 Z1218 32),Z5814,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2128,Z7002,Z2128,Z2128⟩,(R u116 Z3086 116)⟩,⟨⟨(R Z348 u69 69),Z4737,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u25 Z1473 25),Z6100,(R u25 Z1473 25),(R u25 Z1473 25)⟩,⟨(R u112 Z2285 112),(R Z7200 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3328⟩,⟨⟨(R Z639 u9 9),Z5109,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1653 96),Z6424,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2430 112),Z7536,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3561⟩,⟨⟨Z923,Z5529,Z923,Z923⟩,⟨Z1933,Z6792,Z1933,Z1933⟩,Z2840,Z3823⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4335,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z5852,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨(R u98 Z2167 98),(R Z7040 u74 74),(R u98 Z2167 98),(R u98 Z2167 98)⟩,Z3150⟩,⟨⟨Z403,Z4875,Z403,Z403⟩,⟨(R u32 Z1531 32),Z6166,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2328,(R Z7262 u74 74),Z2328,Z2328⟩,Z3388⟩,⟨⟨Z677,Z5152,Z677,Z677⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u114 114),Z6592,(R (R u98 (R Z1763 u97 97) 98) u114 114),(R (R u98 (R Z1763 u97 97) 98) u114 114)⟩,⟨(R u112 Z2475 112),Z7615,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3651⟩,⟨⟨(R Z985 u81 81),Z5591,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u55 Z1991 55),Z6860,(R u55 Z1991 55),(R u55 Z1991 55)⟩,(R (R Z2967 u50 50) u57 57),Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3979,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5704,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u48 Z2038 48),(R Z6904 u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R (R Z3020 u51 51) u57 57)⟩,⟨⟨Z293,Z4491,Z293,Z293⟩,⟨(R u25 Z1373 25),Z5971,(R u25 Z1373 25),(R u25 Z1373 25)⟩,⟨Z2226,Z7093,Z2226,Z2226⟩,(R u55 Z3222 55)⟩,⟨⟨(R u75 Z550 75),Z4984,(R u75 Z550 75),(R u75 Z550 75)⟩,⟨(R u32 Z1579 32),Z6318,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2351 48),Z7415,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3452⟩,⟨⟨(R Z747 u11 11),Z5272,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R (R Z1839 u34 34) u52 52),Z6710,(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨(R u113 Z2617 113),Z7830,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4119,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u55 Z1167 55),Z5745,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u112 Z2074 112),Z6950,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3047⟩,⟨⟨(R Z322 u3 3),Z4643,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u32 Z1432 32),Z6050,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2254 48),Z7151,(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u75 Z599 75),Z5067,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u32 Z1640 32),Z6374,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2390 112),Z7473,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3503⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5368,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1892 u53 53),(R Z6755 u74 74),(R Z1892 u53 53),(R Z1892 u53 53)⟩,(R u54 Z2749 54),Z3771⟩⟩,⟨⟨⟨Z185,Z4183,Z185,Z185⟩,⟨(R u96 Z1232 96),Z5824,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2134 u97 97),Z7009,(R Z2134 u97 97),(R Z2134 u97 97)⟩,Z3101⟩,⟨⟨Z354,Z4763,Z354,Z354⟩,⟨(R u85 Z1500 85),Z6114,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2300,(R Z7207 u74 74),Z2300,Z2300⟩,Z3337⟩,⟨⟨Z651,Z5120,Z651,Z651⟩,⟨(R u96 Z1657 96),Z6444,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2434 112),Z7543,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3589⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5558,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1954,Z6799,Z1954,Z1954⟩,(R u113 Z2921 113),Z3842⟩⟩,⟨⟨⟨Z249,Z4355,Z249,Z249⟩,⟨(R u25 Z1315 25),Z5859,(R u25 Z1315 25),(R u25 Z1315 25)⟩,⟨(R u98 Z2179 98),(R Z7050 u74 74),(R u98 Z2179 98),(R u98 Z2179 98)⟩,(R Z3156 u117 117)⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4897,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨(R u32 Z1535 32),(R Z6180 u74 74),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2333,(R Z7269 u74 74),Z2333,Z2333⟩,Z3399⟩,⟨⟨Z689,Z5185,Z689,Z689⟩,⟨(R Z1787 u3 3),Z6600,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u112 Z2479 112),Z7631,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3663⟩,⟨⟨Z990,Z5624,Z990,Z990⟩,⟨(R u55 Z1996 55),Z6867,(R u55 Z1996 55),(R u55 Z1996 55)⟩,Z2976,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3999,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5720,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u48 Z2045 48),(R Z6914 u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3028⟩,⟨⟨(R Z297 u69 69),Z4527,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1395,Z6002,Z1395,Z1395⟩,⟨(R u75 Z2230 75),Z7100,(R u75 Z2230 75),(R u75 Z2230 75)⟩,(R Z3258 u119 119)⟩,⟨⟨(R u75 Z557 75),Z5003,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1600 96),Z6338,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2362 48),Z7422,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3463⟩,⟨⟨(R u75 Z762 75),Z5293,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u98 Z1846 98),Z6724,(R u98 Z1846 98),(R u98 Z1846 98)⟩,(R u116 Z2664 116),Z3739⟩⟩,⟨⟨⟨Z160,Z4135,Z160,Z160⟩,⟨(R u85 Z1185 85),Z5752,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R (R Z2107 u9 9) u57 57),Z6957,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,Z3051⟩,⟨⟨Z333,Z4679,Z333,Z333⟩,⟨(R u96 Z1446 96),Z6070,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2261 48),Z7170,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3320⟩,⟨⟨Z618,Z5071,Z618,Z618⟩,⟨(R u96 Z1645 96),Z6396,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2405 48),Z7492,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3512⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5453,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1897 u53 53),(R Z6762 u74 74),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u54 (R (R Z2759 u50 50) u53 53) 54),Z3811⟩⟩,⟨⟨⟨Z189,Z4247,Z189,Z189⟩,⟨(R u96 Z1241 96),Z5830,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2142,Z7019,Z2142,Z2142⟩,Z3115⟩,⟨⟨Z374,Z4814,Z374,Z374⟩,⟨(R u85 Z1507 85),Z6136,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2312,(R Z7218 u74 74),Z2312,Z2312⟩,Z3372⟩,⟨⟨Z663,Z5137,Z663,Z663⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6570,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2457 48),Z7550,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3615⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5565,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u98 Z1963 98),Z6809,(R u98 Z1963 98),(R u98 Z1963 98)⟩,(R u113 Z2933 113),Z3852⟩⟩,⟨⟨⟨Z267,Z4387,Z267,Z267⟩,⟨Z1333,Z5869,Z1333,Z1333⟩,⟨Z2200,Z7069,Z2200,Z2200⟩,(R u54 Z3166 54)⟩,⟨⟨Z475,Z4908,Z475,Z475⟩,⟨(R u96 Z1549 96),(R Z6202 u74 74),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2338,(R Z7276 u74 74),Z2338,Z2338⟩,Z3418⟩,⟨⟨Z705,Z5203,Z705,Z705⟩,⟨Z1796,Z6620,Z1796,Z1796⟩,⟨(R u112 Z2483 112),Z7774,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3670⟩,⟨⟨Z1017,Z5652,Z1017,Z1017⟩,⟨Z2014,(R Z6884 u74 74),Z2014,Z2014⟩,Z2988,Z3871⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4023,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨(R Z1116 u21 21),Z5731,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u112 Z2058 112),Z6933,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3035⟩,⟨⟨Z303,Z4583,Z303,Z303⟩,⟨(R u75 Z1406 75),Z6026,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u75 Z2235 75),Z7137,(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3264⟩,⟨⟨(R u75 Z561 75),Z5028,(R u75 Z561 75),(R u75 Z561 75)⟩,⟨(R u96 Z1604 96),Z6348,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2376 112),Z7459,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3489⟩,⟨⟨(R u75 Z767 75),Z5305,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u116 Z1852 116),Z6734,(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u116 Z2674 116),Z3760⟩⟩,⟨⟨⟨Z174,Z4151,Z174,Z174⟩,⟨(R u32 Z1203 32),Z5801,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2115,Z6964,Z2115,Z2115⟩,(R Z3077 u52 52)⟩,⟨⟨Z344,Z4715,Z344,Z344⟩,⟨(R u96 Z1456 96),Z6090,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2275 112),(R Z7193 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3324⟩,⟨⟨Z627,Z5083,Z627,Z627⟩,⟨(R u96 Z1649 96),Z6416,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2409 48),Z7499,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3555⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5506,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z6785,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,(R u55 Z2807 55),Z3818⟩⟩,⟨⟨⟨Z193,Z4307,Z193,Z193⟩,⟨(R u96 Z1247 96),Z5835,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2157 u34 34),Z7035,(R Z2157 u34 34),(R Z2157 u34 34)⟩,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨Z380,Z4839,Z380,Z380⟩,⟨Z1519,Z6144,Z1519,Z1519⟩,⟨Z2316,(R Z7225 u74 74),Z2316,Z2316⟩,Z3380⟩,⟨⟨(R Z669 u69 69),Z5144,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u98 Z1756 98),Z6574,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u48 Z2471 48),Z7597,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3620⟩,⟨⟨Z968,Z5583,Z968,Z968⟩,⟨Z1978,Z6849,Z1978,Z1978⟩,Z2958,Z3857⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4431,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R Z1355 u89 89),Z5882,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2212 u11 11),Z7079,(R Z2212 u11 11),(R Z2212 u11 11)⟩,Z3190⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4924,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1559 96),(R Z6226 u74 74),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2342,Z7398,Z2342,Z2342⟩,Z3436⟩,⟨⟨(R Z720 u74 74),Z5227,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1809,Z6642,Z1809,Z1809⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),Z7781,(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,Z3703⟩,⟨⟨(R u116 Z1024 116),Z5679,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R Z2024 u119 119),Z6892,(R Z2024 u119 119),(R Z2024 u119 119)⟩,(R Z2996 u114 114),Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3885,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u116 Z1035 116),Z5694,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R Z2029 u119 119),Z6900,(R Z2029 u119 119),(R Z2029 u119 119)⟩,Z3006⟩,⟨⟨Z290,Z4455,Z290,Z290⟩,⟨Z1360,(R Z5964 u74 74),Z1360,Z1360⟩,⟨Z2223,Z7087,Z2223,Z2223⟩,(R Z3208 u118 118)⟩,⟨⟨(R u75 Z545 75),Z4969,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1576 32),Z6300,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2347,Z7409,Z2347,Z2347⟩,Z3447⟩,⟨⟨Z739,Z5265,Z739,Z739⟩,⟨(R Z1817 u97 97),Z6652,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u116 (R u113 Z2605 113) 116),Z7815,(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4071,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1129 85),Z5742,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u112 Z2070 112),Z6944,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3044⟩,⟨⟨Z314,Z4623,Z314,Z314⟩,⟨(R u32 Z1426 32),Z6042,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2248 48),Z7145,(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R Z588 u11 11),Z5061,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1628 32),Z6370,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2387 112),Z7467,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3498⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5345,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1871,(R Z6749 u74 74),Z1871,Z1871⟩,(R u116 Z2679 116),Z3765⟩⟩,⟨⟨⟨Z182,Z4171,Z182,Z182⟩,⟨(R u32 Z1219 32),Z5815,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2130 u97 97),Z7006,(R Z2130 u97 97),(R Z2130 u97 97)⟩,(R u116 Z3092 116)⟩,⟨⟨(R Z349 u69 69),Z4751,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u25 Z1479 25),(R Z6102 u74 74),(R u25 Z1479 25),(R u25 Z1479 25)⟩,⟨(R u112 Z2286 112),(R Z7201 u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3331⟩,⟨⟨(R Z643 u9 9),Z5115,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1654 96),Z6438,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2431 112),Z7537,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3564⟩,⟨⟨(R Z930 u81 81),Z5537,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u54 Z1934 54),Z6793,(R u54 Z1934 54),(R u54 Z1934 54)⟩,(R u55 (R u54 Z2843 54) 55),Z3824⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4339,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z5855,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨Z2168,(R Z7044 u74 74),Z2168,Z2168⟩,(R Z3152 u117 117)⟩,⟨⟨Z404,Z4878,Z404,Z404⟩,⟨(R u32 Z1532 32),Z6168,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2329,(R Z7263 u74 74),Z2329,Z2329⟩,Z3394⟩,⟨⟨Z678,Z5164,Z678,Z678⟩,⟨Z1765,Z6594,Z1765,Z1765⟩,⟨(R u112 Z2476 112),Z7616,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3654⟩,⟨⟨(R Z986 u81 81),Z5597,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u55 Z1993 55),Z6861,(R u55 Z1993 55),(R u55 Z1993 55)⟩,(R (R Z2970 u50 50) u57 57),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3987,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5706,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R u48 Z2039 48),(R Z6908 u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R (R Z3021 u51 51) u57 57)⟩,⟨⟨(R Z294 u69 69),Z4499,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u25 Z1375 25),Z5980,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨Z2227,Z7094,Z2227,Z2227⟩,(R u55 Z3228 55)⟩,⟨⟨(R u75 Z551 75),Z4986,(R u75 Z551 75),(R u75 Z551 75)⟩,⟨(R u32 Z1580 32),Z6320,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2352 48),Z7416,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3455⟩,⟨⟨Z748,Z5288,Z748,Z748⟩,⟨(R (R Z1842 u34 34) u52 52),Z6712,(R (R Z1842 u34 34) u52 52),(R (R Z1842 u34 34) u52 52)⟩,⟨(R u116 Z2659 116),Z7831,(R u116 Z2659 116),(R u116 Z2659 116)⟩,Z3721⟩⟩,⟨⟨⟨Z141,Z4123,Z141,Z141⟩,⟨(R u55 Z1168 55),Z5746,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R u112 Z2076 112),Z6951,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3048⟩,⟨⟨(R Z323 u3 3),Z4647,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u96 Z1440 96),Z6052,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2255 48),Z7155,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3317⟩,⟨⟨(R u75 Z600 75),Z5068,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u32 Z1642 32),Z6375,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2401,Z7486,Z2401,Z2401⟩,Z3505⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5389,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1893,(R Z6756 u74 74),Z1893,Z1893⟩,(R u54 Z2750 54),Z3773⟩⟩,⟨⟨⟨Z186,Z4187,Z186,Z186⟩,⟨(R u96 Z1235 96),Z5825,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2135 u97 97),Z7013,(R Z2135 u97 97),(R Z2135 u97 97)⟩,Z3105⟩,⟨⟨Z356,Z4776,Z356,Z356⟩,⟨(R u85 Z1501 85),Z6118,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2304,(R Z7208 u74 74),Z2304,Z2304⟩,Z3339⟩,⟨⟨Z654,Z5122,Z654,Z654⟩,⟨(R u96 Z1658 96),Z6446,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2435 112),Z7544,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3595⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5560,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R u98 Z1955 98),Z6803,(R u98 Z1955 98),(R u98 Z1955 98)⟩,(R u113 Z2924 113),Z3847⟩⟩,⟨⟨⟨Z261,Z4363,Z261,Z261⟩,⟨(R u25 Z1316 25),Z5864,(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨(R Z2185 u74 74),(R Z7051 u74 74),(R Z2185 u74 74),(R Z2185 u74 74)⟩,(R Z3157 u117 117)⟩,⟨⟨(R u65 Z450 65),Z4900,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1546 96),(R Z6184 u74 74),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2334,(R Z7270 u74 74),Z2334,Z2334⟩,Z3412⟩,⟨⟨Z694,Z5186,Z694,Z694⟩,⟨(R (R Z1788 u3 3) u51 51),Z6602,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2480 112),Z7632,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3665⟩,⟨⟨Z992,Z5630,Z992,Z992⟩,⟨Z2004,Z6868,Z2004,Z2004⟩,Z2978,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4003,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1095,Z5724,Z1095,Z1095⟩,⟨(R u48 Z2047 48),(R Z6915 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3031⟩,⟨⟨(R Z298 u69 69),Z4535,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u75 Z1396 75),Z6018,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u75 Z2231 75),Z7104,(R u75 Z2231 75),(R u75 Z2231 75)⟩,Z3260⟩,⟨⟨(R u75 Z558 75),Z5007,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u96 Z1601 96),Z6342,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2363 48),Z7453,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3465⟩,⟨⟨(R u75 Z763 75),Z5298,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u116 (R u98 Z1847 98) 116),Z6729,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,(R u116 Z2671 116),Z3756⟩⟩,⟨⟨⟨Z161,Z4139,Z161,Z161⟩,⟨(R u85 Z1186 85),Z5785,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R (R Z2108 u9 9) u57 57),Z6958,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,Z3052⟩,⟨⟨Z334,Z4687,Z334,Z334⟩,⟨(R u96 Z1450 96),Z6071,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2269 112),Z7172,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3321⟩,⟨⟨Z621,Z5072,Z621,Z621⟩,⟨(R u96 Z1646 96),Z6398,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2406 48),Z7493,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3515⟩,⟨⟨Z883,Z5459,Z883,Z883⟩,⟨Z1899,(R Z6763 u74 74),Z1899,Z1899⟩,(R u55 Z2795 55),Z3813⟩⟩,⟨⟨⟨Z190,Z4255,Z190,Z190⟩,⟨(R u96 Z1242 96),Z5831,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2143,Z7020,Z2143,Z2143⟩,Z3121⟩,⟨⟨Z377,Z4816,Z377,Z377⟩,⟨Z1508,Z6138,Z1508,Z1508⟩,⟨Z2313,(R Z7219 u74 74),Z2313,Z2313⟩,Z3375⟩,⟨⟨(R Z665 u69 69),Z5138,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u98 Z1749 98),Z6571,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u48 Z2461 48),Z7551,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3616⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5574,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u98 Z1968 98),Z6811,(R u98 Z1968 98),(R u98 Z1968 98)⟩,(R u113 Z2936 113),Z3854⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4407,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨Z1348,Z5870,Z1348,Z1348⟩,⟨Z2203,Z7073,Z2203,Z2203⟩,(R u54 Z3175 54)⟩,⟨⟨Z478,Z4910,Z478,Z478⟩,⟨(R u96 Z1556 96),(R Z6206 u74 74),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2339,(R Z7277 u74 74),Z2339,Z2339⟩,Z3420⟩,⟨⟨Z706,Z5211,Z706,Z706⟩,⟨Z1797,Z6622,Z1797,Z1797⟩,⟨(R u112 Z2484 112),Z7775,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3672⟩,⟨⟨Z1018,Z5658,Z1018,Z1018⟩,⟨Z2016,Z6886,Z2016,Z2016⟩,Z2991,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4035,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1122 85),Z5733,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u112 Z2061 112),Z6937,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3037⟩,⟨⟨Z304,Z4587,Z304,Z304⟩,⟨(R Z1408 u89 89),Z6028,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2236,Z7138,Z2236,Z2236⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u75 Z562 75),Z5053,(R u75 Z562 75),(R u75 Z562 75)⟩,⟨(R u96 Z1605 96),Z6352,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2377 112),Z7460,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3491⟩,⟨⟨(R u75 Z768 75),Z5306,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u116 Z1854 116),Z6739,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u116 (R Z2675 u114 114) 116),Z3761⟩⟩,⟨⟨⟨Z178,Z4155,Z178,Z178⟩,⟨(R u32 Z1209 32),Z5806,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2116,Z6968,Z2116,Z2116⟩,(R Z3078 u52 52)⟩,⟨⟨Z345,Z4719,Z345,Z345⟩,⟨(R u96 Z1457 96),Z6094,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2279 112),(R Z7194 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3325⟩,⟨⟨Z628,Z5091,Z628,Z628⟩,⟨(R u96 Z1650 96),Z6418,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2411 48),Z7500,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3557⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5508,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z6786,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,(R u55 (R (R Z2808 u51 51) u53 53) 55),Z3820⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4315,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u25 Z1255 25),Z5836,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨(R Z2162 u34 34),Z7036,(R Z2162 u34 34),(R Z2162 u34 34)⟩,Z3138⟩,⟨⟨Z383,Z4848,Z383,Z383⟩,⟨(R u32 Z1521 32),Z6158,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2319,(R Z7226 u74 74),Z2319,Z2319⟩,Z3382⟩,⟨⟨(R Z670 u69 69),Z5145,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z6575,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u112 Z2472 112),Z7598,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3644⟩,⟨⟨Z981,Z5584,Z981,Z981⟩,⟨(R u55 Z1980 55),Z6853,(R u55 Z1980 55),(R u55 Z1980 55)⟩,Z2959,Z3858⟩⟩,⟨⟨⟨Z285,Z4435,Z285,Z285⟩,⟨(R (R Z1356 u74 74) u89 89),Z5895,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R Z2214 u11 11),Z7080,(R Z2214 u11 11),(R Z2214 u11 11)⟩,Z3191⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4926,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1560 96),(R Z6228 u74 74),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2343,Z7402,Z2343,Z2343⟩,Z3437⟩,⟨⟨Z721,Z5240,Z721,Z721⟩,⟨(R Z1812 u97 97),Z6644,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2512 113),Z7795,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3704⟩,⟨⟨(R u116 Z1025 116),Z5681,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z2025,Z6893,Z2025,Z2025⟩,(R Z2997 u114 114),Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3886,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1036,Z5700,Z1036,Z1036⟩,⟨Z2030,(R Z6902 u74 74),Z2030,Z2030⟩,Z3009⟩,⟨⟨Z291,Z4463,Z291,Z291⟩,⟨(R u25 Z1362 25),Z5969,(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨(R u75 Z2224 75),Z7088,(R u75 Z2224 75),(R u75 Z2224 75)⟩,(R Z3210 u118 118)⟩,⟨⟨(R u75 Z547 75),Z4970,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u32 Z1577 32),Z6314,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2349 48),Z7410,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3449⟩,⟨⟨Z740,Z5266,Z740,Z740⟩,⟨Z1818,Z6702,Z1818,Z1818⟩,⟨(R u113 Z2615 113),Z7816,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4079,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨(R Z1147 u118 118),Z5743,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u112 Z2071 112),Z6945,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3045⟩,⟨⟨Z316,Z4627,Z316,Z316⟩,⟨(R u32 Z1430 32),Z6046,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2249 48),Z7149,(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R Z590 u11 11),Z5062,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1629 32),Z6372,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2388 112),Z7471,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3500⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5353,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1873,(R Z6750 u74 74),Z1873,Z1873⟩,(R u116 (R Z2680 u114 114) 116),Z3767⟩⟩,⟨⟨⟨Z183,Z4175,Z183,Z183⟩,⟨(R u32 Z1221 32),Z5816,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2131 u97 97),Z7007,(R Z2131 u97 97),(R Z2131 u97 97)⟩,(R u116 Z3093 116)⟩,⟨⟨(R Z350 u69 69),Z4755,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u25 Z1485 25),(R Z6104 u74 74),(R u25 Z1485 25),(R u25 Z1485 25)⟩,⟨(R u112 Z2287 112),(R Z7202 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3333⟩,⟨⟨(R Z644 u9 9),Z5117,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1655 96),Z6440,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2432 112),Z7538,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3572⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5540,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R Z1946 u34 34),Z6797,(R Z1946 u34 34),(R Z1946 u34 34)⟩,(R u116 Z2885 116),Z3825⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4343,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1307,Z5856,Z1307,Z1307⟩,⟨(R u98 Z2170 98),(R Z7045 u74 74),(R u98 Z2170 98),(R u98 Z2170 98)⟩,(R Z3153 u117 117)⟩,⟨⟨Z405,Z4880,Z405,Z405⟩,⟨(R u32 Z1533 32),(R Z6174 u74 74),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2330,(R Z7264 u74 74),Z2330,Z2330⟩,Z3395⟩,⟨⟨Z679,Z5183,Z679,Z679⟩,⟨Z1770,Z6596,Z1770,Z1770⟩,⟨(R u112 Z2477 112),Z7617,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3656⟩,⟨⟨(R Z988 u81 81),Z5603,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u55 Z1994 55),Z6862,(R u55 Z1994 55),(R u55 Z1994 55)⟩,(R (R Z2971 u50 50) u57 57),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3991,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5707,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u48 Z2041 48),(R Z6909 u74 74),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R (R Z3023 u51 51) u57 57)⟩,⟨⟨(R Z295 u69 69),Z4503,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1385 u11 11),Z5996,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u75 Z2228 75),Z7098,(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3234⟩,⟨⟨(R u75 Z554 75),Z4992,(R u75 Z554 75),(R u75 Z554 75)⟩,⟨(R u32 Z1582 32),Z6322,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2360 48),Z7420,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3460⟩,⟨⟨(R Z749 u11 11),Z5289,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R (R Z1844 u34 34) u52 52),Z6717,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u116 Z2660 116),Z7832,(R u116 Z2660 116),(R u116 Z2660 116)⟩,Z3724⟩⟩,⟨⟨⟨Z158,Z4127,Z158,Z158⟩,⟨(R u85 Z1175 85),Z5749,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2083,Z6952,Z2083,Z2083⟩,Z3049⟩,⟨⟨(R Z326 u3 3),Z4667,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u96 Z1444 96),Z6066,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2259 48),Z7156,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3318⟩,⟨⟨(R u75 Z601 75),Z5069,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u96 Z1643 96),Z6390,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2402 48),Z7487,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3506⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5414,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1894 u53 53),(R Z6757 u74 74),(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u54 Z2754 54),Z3774⟩⟩,⟨⟨⟨Z187,Z4211,Z187,Z187⟩,⟨(R u96 Z1236 96),Z5826,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2136,Z7014,Z2136,Z2136⟩,Z3108⟩,⟨⟨Z357,Z4779,Z357,Z357⟩,⟨Z1502,Z6120,Z1502,Z1502⟩,⟨Z2306,(R Z7212 u74 74),Z2306,Z2306⟩,Z3341⟩,⟨⟨Z656,Z5126,Z656,Z656⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6448,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2436 112),Z7545,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3613⟩,⟨⟨Z936,Z5563,Z936,Z936⟩,⟨(R u98 Z1957 98),Z6804,(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R u113 Z2927 113),Z3848⟩⟩,⟨⟨⟨Z262,Z4367,Z262,Z262⟩,⟨(R u25 Z1317 25),Z5865,(R u25 Z1317 25),(R u25 Z1317 25)⟩,⟨Z2189,(R Z7052 u74 74),Z2189,Z2189⟩,Z3158⟩,⟨⟨Z471,Z4903,Z471,Z471⟩,⟨(R u96 Z1547 96),(R Z6198 u74 74),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2335,(R Z7271 u74 74),Z2335,Z2335⟩,Z3415⟩,⟨⟨Z695,Z5189,Z695,Z695⟩,⟨(R (R Z1789 u3 3) u51 51),Z6604,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2481 112),Z7769,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3666⟩,⟨⟨(R Z1014 u52 52),Z5648,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z2007,Z6881,Z2007,Z2007⟩,Z2984,Z3869⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4007,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u54 Z1111 54),Z5727,(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨(R u48 Z2048 48),(R Z6916 u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3032⟩,⟨⟨Z299,Z4543,Z299,Z299⟩,⟨(R u75 Z1403 75),Z6020,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2232,Z7105,Z2232,Z2232⟩,(R Z3261 u119 119)⟩,⟨⟨(R u75 Z559 75),Z5024,(R u75 Z559 75),(R u75 Z559 75)⟩,⟨(R u96 Z1602 96),Z6344,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2364 48),Z7454,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3467⟩,⟨⟨Z765,Z5303,Z765,Z765⟩,⟨(R u98 Z1848 98),Z6730,(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R u116 Z2672 116),Z3758⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4143,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u85 Z1188 85),Z5788,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R Z2109 u9 9) u57 57),Z6962,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,Z3055⟩,⟨⟨Z335,Z4691,Z335,Z335⟩,⟨(R u96 Z1451 96),Z6074,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2273 112),(R Z7188 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3322⟩,⟨⟨Z622,Z5075,Z622,Z622⟩,⟨(R u96 Z1647 96),Z6400,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2407 48),Z7494,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3528⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5480,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1919 u69 69) u97 97),Z6780,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,(R u55 Z2796 55),Z3816⟩⟩,⟨⟨⟨Z191,Z4263,Z191,Z191⟩,⟨(R u96 Z1244 96),Z5832,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2146,Z7021,Z2146,Z2146⟩,(R (R Z3126 u53 53) u57 57)⟩,⟨⟨Z378,Z4820,Z378,Z378⟩,⟨(R u85 Z1512 85),Z6140,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2314,(R Z7220 u74 74),Z2314,Z2314⟩,Z3376⟩,⟨⟨(R Z666 u69 69),Z5141,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u98 Z1751 98),Z6572,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u48 Z2466 48),Z7564,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3618⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5576,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R Z1974 u118 118),Z6815,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R Z2942 u89 89),Z3855⟩⟩,⟨⟨⟨(R Z269 u2 2),Z4415,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨Z1351,Z5871,Z1351,Z1351⟩,⟨Z2210,Z7074,Z2210,Z2210⟩,(R u54 Z3176 54)⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4912,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1557 96),(R Z6222 u74 74),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2340,(R Z7290 u74 74),Z2340,Z2340⟩,Z3433⟩,⟨⟨(R Z718 u74 74),Z5217,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1798,Z6624,Z1798,Z1798⟩,⟨(R u112 Z2485 112),Z7779,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3699⟩,⟨⟨(R u116 Z1019 116),Z5661,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z2018,Z6887,Z2018,Z2018⟩,(R Z2993 u114 114),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4043,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1124 85),Z5737,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u112 Z2064 112),Z6938,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3041⟩,⟨⟨Z308,Z4607,Z308,Z308⟩,⟨(R u32 Z1419 32),Z6030,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2242,Z7142,Z2242,Z2242⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u75 Z563 75),Z5056,(R u75 Z563 75),(R u75 Z563 75)⟩,⟨(R u96 Z1606 96),Z6365,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2378 112),Z7461,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3493⟩,⟨⟨(R u75 Z769 75),Z5309,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨(R u116 (R u98 Z1856 98) 116),Z6740,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,(R u116 (R Z2676 u114 114) 116),Z3762⟩⟩,⟨⟨⟨Z179,Z4159,Z179,Z179⟩,⟨(R u32 Z1215 32),Z5810,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2121,Z6970,Z2121,Z2121⟩,(R u116 Z3080 116)⟩,⟨⟨Z346,Z4731,Z346,Z346⟩,⟨(R u96 Z1458 96),Z6096,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2280 112),(R Z7195 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3326⟩,⟨⟨Z634,Z5097,Z634,Z634⟩,⟨(R u96 Z1651 96),Z6420,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2428 112),Z7531,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3559⟩,⟨⟨Z920,Z5524,Z920,Z920⟩,⟨Z1924,Z6790,Z1924,Z1924⟩,(R u55 (R (R Z2810 u51 51) u53 53) 55),Z3821⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4319,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),Z5837,(R u25 (R (R Z1275 u9 9) u17 17) 25),(R u25 (R (R Z1275 u9 9) u17 17) 25)⟩,⟨(R u98 Z2164 98),(R Z7038 u74 74),(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z3141⟩,⟨⟨Z400,Z4854,Z400,Z400⟩,⟨(R u32 Z1522 32),Z6162,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2326,(R Z7257 u74 74),Z2326,Z2326⟩,Z3384⟩,⟨⟨Z671,Z5146,Z671,Z671⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u114 114),Z6576,(R (R u98 (R Z1761 u97 97) 98) u114 114),(R (R u98 (R Z1761 u97 97) 98) u114 114)⟩,⟨(R u112 Z2473 112),Z7602,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3647⟩,⟨⟨(R Z983 u81 81),Z5585,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u55 Z1989 55),Z6854,(R u55 Z1989 55),(R u55 Z1989 55)⟩,Z2962,Z3859⟩⟩,⟨⟨⟨Z286,Z4439,Z286,Z286⟩,⟨(R (R Z1357 u74 74) u89 89),Z5942,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R Z2215 u11 11),Z7081,(R Z2215 u11 11),(R Z2215 u11 11)⟩,(R Z3205 u118 118)⟩,⟨⟨(R u75 Z539 75),Z4932,(R u75 Z539 75),(R u75 Z539 75)⟩,⟨(R u96 Z1561 96),(R Z6230 u74 74),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2344,Z7403,Z2344,Z2344⟩,Z3441⟩,⟨⟨(R Z723 u74 74),Z5242,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R Z1813 u97 97),Z6646,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),Z7800,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117)⟩,Z3706⟩,⟨⟨(R u116 Z1028 116),Z5683,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R Z2026 u119 119),Z6894,(R Z2026 u119 119),(R Z2026 u119 119)⟩,(R Z2998 u114 114),Z3880⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29843 ok29843)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s29033 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7379454313390888255504) (lf 57349) (lf 57349)) (node (lf 86441664234464075638292494) (lf 9150512894450206359592) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 42336231399437) (lf 13288874092) (lf 42336231399437) (lf 42336231399437)) (node (lf 140204444672183) (lf 675621312529612820) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1155085) (lf 7379472332187444281368) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 9150485880549023481910) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 675614718144200712) (lf 1744981) (lf 1744981)) (node (lf 3227907) (lf 82471156924438) (lf 3227907) (lf 3227907))) (node (node (lf 82209907429036952849055752) (lf 8043492070646436053020) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16711622825) (lf 9372081028500401651824) (lf 16711622825) (lf 16711622825)) (node (lf 16711885013) (lf 7453151215494289850380) (lf 16711885013) (lf 16711885013)) (node (lf 3326251) (lf 16509337626) (lf 3326251) (lf 3326251))) (node (node (lf 118209782210711) (lf 8855247890182446678046) (lf 118209782210711) (lf 118209782210711)) (node (lf 1056831) (lf 945844442366623764) (lf 1056831) (lf 1056831)) (node (lf 14967070927) (lf 666610817961197582) (lf 14967070927) (lf 14967070927)) (node (lf 3490139) (lf 115462009143346) (lf 3490139) (lf 3490139)))) (node (node (node (lf 10000343173) (lf 8855274904083629555728) (lf 10000343173) (lf 10000343173)) (node (lf 1319069) (lf 9150422824656682041388) (lf 1319069) (lf 1319069)) (node (lf 1504253957957607498) (lf 137447141638177) (lf 1504253957957607498) (lf 1504253957957607498)) (node (lf 69827377979483) (lf 91269397626900) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 112711552835723) (lf 7379508360984463310872) (lf 112711552835723) (lf 112711552835723)) (node (lf 16174686377) (lf 8855337977568157040698) (lf 16174686377) (lf 16174686377)) (node (lf 990910679573217428) (lf 91268592861192) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3178765) (lf 108861718036502) (lf 3178765) (lf 3178765))) (node (node (lf 46731190542357) (lf 7379481341585722294300) (lf 46731190542357) (lf 46731190542357)) (node (lf 16778756283) (lf 909815644542287880) (lf 16778756283) (lf 16778756283)) (node (lf 104576584825608357357961290) (lf 108861046603788) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3473717) (lf 7785512986) (lf 3473717) (lf 3473717))) (node (node (lf 119307280507017) (lf 8855274911780210950174) (lf 119307280507017) (lf 119307280507017)) (node (lf 1515681) (lf 88520753315862) (lf 1515681) (lf 1515681)) (node (lf 106390194915959185433296928) (lf 945833992576516110) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3482023) (lf 16509730866) (lf 3482023) (lf 3482023)))) (node (node (node (lf 40133315338245) (lf 7822122132363240767512) (lf 40133315338245) (lf 40133315338245)) (node (lf 1384489) (lf 7896107279136445759534) (lf 1384489) (lf 1384489)) (node (lf 5436465229) (lf 1107962483273990152) (lf 5436465229) (lf 5436465229)) (node (lf 68727732084845) (lf 108861583818772) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 25840603766799) (lf 7822257240352062128152) (lf 25840603766799) (lf 25840603766799)) (node (lf 1499191) (lf 9298140900131284402234) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 909835985507401736) (lf 119311441649815) (lf 119311441649815)) (node (lf 3326229) (lf 1107996569074483222) (lf 3326229) (lf 3326229))) (node (node (lf 117110136316053) (lf 7822338307344378200092) (lf 117110136316053) (lf 117110136316053)) (node (lf 16980091067) (lf 909815644810723340) (lf 16980091067) (lf 16980091067)) (node (lf 6241869901) (lf 76970377756684) (lf 6241869901) (lf 6241869901)) (node (lf 3195205) (lf 11140956228) (lf 3195205) (lf 3195205))) (node (node (lf 10404369013426366930954) (lf 8855419026968287068190) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 14362935495) (lf 17247928346) (lf 14362935495) (lf 14362935495)) (node (lf 991345) (lf 78072573739022) (lf 991345) (lf 991345)) (node (lf 3277179) (lf 7785513028) (lf 3277179) (lf 3277179)))) (node (node (node (lf 900812294652559497) (lf 9297870665461944008728) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 7315267629) (lf 9298077846437966217268) (lf 7315267629) (lf 7315267629)) (node (lf 16174948497) (lf 747678911130927112) (lf 16174948497) (lf 16174948497)) (node (lf 17114816703) (lf 1107996568940265492) (lf 17114816703) (lf 17114816703))) (node (node (lf 113811198697611) (lf 9298086838244058185752) (lf 113811198697611) (lf 113811198697611)) (node (lf 3825655833) (lf 9372026965513663807564) (lf 3825655833) (lf 3825655833)) (node (lf 9076798001593970114710) (lf 135249057972232) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326235) (lf 11140956186) (lf 3326235) (lf 3326235))) (node (node (lf 30238650327047) (lf 7527028273677414498334) (lf 30238650327047) (lf 30238650327047)) (node (lf 4228243487) (lf 141300532887566) (lf 4228243487) (lf 4228243487)) (node (lf 16980353229) (lf 1126008767890014220) (lf 16980353229) (lf 16980353229)) (node (lf 3359055) (lf 115459861938258) (lf 3359055) (lf 3359055))) (node (node (lf 121508719730829) (lf 7822239234749645635624) (lf 121508719730829) (lf 121508719730829)) (node (lf 12175256455500821782538) (lf 115459526115378) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 17047617710) (lf 1126008768024231950) (lf 17047617710) (lf 17047617710)) (node (lf 7822104113566684741648) (lf 16510402668) (lf 7822104113566684741648) (lf 7822104113566684741648))))) (node (node (node (node (lf 1138821) (lf 9297933711458680799248) (lf 1138821) (lf 1138821)) (node (lf 122606218043535) (lf 9372026945722454507560) (lf 122606218043535) (lf 122606218043535)) (node (lf 100344237589254090412032012) (lf 17248993478) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139654621749430) (lf 675621315213967380) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 24740957921293) (lf 6862972505321892069400) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288702993) (lf 8855364996966898057270) (lf 3288702993) (lf 3288702993)) (node (lf 46734814781461) (lf 108860778168328) (lf 46734814781461) (lf 46734814781461)) (node (lf 3293443) (lf 945847191279910934) (lf 3293443) (lf 3293443))) (node (node (lf 97316510998665) (lf 9371657643955939688476) (lf 97316510998665) (lf 97316510998665)) (node (lf 67624059232283) (lf 141304022384673) (lf 67624059232283) (lf 67624059232283)) (node (lf 16711884953) (lf 1107966881589002252) (lf 16711884953) (lf 16711884953)) (node (lf 3506477) (lf 13288439834) (lf 3506477) (lf 3506477))) (node (node (lf 963870386419859607) (lf 7527091324072197799966) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 401441) (lf 135250735955988) (lf 401441) (lf 401441)) (node (lf 17114587351) (lf 891795199121080334) (lf 17114587351) (lf 17114587351)) (node (lf 3408225) (lf 137452242026546) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1220741) (lf 8855355968876922372112) (lf 1220741) (lf 1220741)) (node (lf 11611218053) (lf 9371864818334892130348) (lf 11611218053) (lf 11611218053)) (node (lf 14027448523) (lf 5239505895649074839560) (lf 14027448523) (lf 14027448523)) (node (lf 1702429936701104186) (lf 945847191145693204) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 112710479093893) (lf 6863008534118911098904) (lf 112710479093893) (lf 112710479093893)) (node (lf 168228903354419) (lf 9150503897146556252218) (lf 168228903354419) (lf 168228903354419)) (node (lf 120960776315028) (lf 108860778364936) (lf 120960776315028) (lf 120960776315028)) (node (lf 3211535) (lf 82471157268502) (lf 3211535) (lf 3211535))) (node (node (lf 46731190509573) (lf 9371756723147742019612) (lf 46731190509573) (lf 46731190509573)) (node (lf 4094124077) (lf 725157614727577612) (lf 4094124077) (lf 4094124077)) (node (lf 138003542139083) (lf 76973598785548) (lf 138003542139083) (lf 138003542139083)) (node (lf 3424567) (lf 137447141703706) (lf 3424567) (lf 3424567))) (node (node (lf 6789122479188201341064) (lf 7527172388865490616350) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 2105505) (lf 17247387674) (lf 2105505) (lf 2105505)) (node (lf 2105567) (lf 91268995121166) (lf 2105567) (lf 2105567)) (node (lf 3277173) (lf 13288439876) (lf 3277173) (lf 3277173)))) (node (node (node (lf 84122371432581) (lf 6420178589958019465240) (lf 84122371432581) (lf 84122371432581)) (node (lf 11342766217) (lf 7379517383576880857140) (lf 11342766217) (lf 11342766217)) (node (lf 5436448785) (lf 639585915622244360) (lf 5436448785) (lf 5436448785)) (node (lf 114852675792889672658288700) (lf 81371645640724) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 43433863536647) (lf 7600959361861928157208) (lf 43433863536647) (lf 43433863536647)) (node (lf 101717107859607) (lf 9372026955618059157562) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976631447) (lf 135253218885640) (lf 122609976631447) (lf 122609976631447)) (node (lf 3293463) (lf 1108000967121059862) (lf 3293463) (lf 3293463))) (node (node (lf 7822122132367603810436) (lf 9298113862040845713436) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12684992669) (lf 135250735890444) (lf 12684992669) (lf 12684992669)) (node (lf 8389369941) (lf 76973598982156) (lf 8389369941) (lf 8389369941)) (node (lf 3342661) (lf 111063963320394) (lf 3342661) (lf 3342661))) (node (node (lf 33537051025429) (lf 9298239963929923944478) (lf 33537051025429) (lf 33537051025429)) (node (lf 4899512329) (lf 141304022384666) (lf 4899512329) (lf 4899512329)) (node (lf 8121098281) (lf 108861181165582) (lf 8121098281) (lf 8121098281)) (node (lf 3391869) (lf 137447141703748) (lf 3391869) (lf 3391869)))) (node (node (node (lf 106507) (lf 6715371531134182948888) (lf 106507) (lf 106507)) (node (lf 11879686285) (lf 9150512901047276126260) (lf 11879686285) (lf 11879686285)) (node (lf 1522266157846528083) (lf 7453151213295266594824) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1056895) (lf 1108000966986842132) (lf 1056895) (lf 1056895))) (node (node (lf 927837190414786698) (lf 9150548914451132366872) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 8120639541) (lf 9150539936938691559502) (lf 8120639541) (lf 8120639541)) (node (lf 8120901719) (lf 639588116256112652) (lf 8120901719) (lf 8120901719)) (node (lf 3490077) (lf 4563812378) (lf 3490077) (lf 3490077))) (node (node (lf 10256632915856673923078) (lf 6641602572536254922782) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12819325103) (lf 88520216444942) (lf 12819325103) (lf 12819325103)) (node (lf 1826911) (lf 945832895347048460) (lf 1826911) (lf 1826911)) (node (lf 3227987) (lf 16510140524) (lf 3227987) (lf 3227987))) (node (node (lf 8117414157133615890572) (lf 7379535391378320605224) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 120410416455883) (lf 141304022384690) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584194609) (lf 1107996568537612302) (lf 7584194609) (lf 7584194609)) (node (lf 7822122127965194256400) (lf 945866979670638666) (lf 7822122127965194256400) (lf 7822122127965194256400))))) (node (node (node (node (lf 1089541) (lf 7600878292670588829712) (lf 1089541) (lf 1089541)) (node (lf 999903581619609742) (lf 9150395803058917769260) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 121509793849485) (lf 135253487525962) (lf 121509793849485) (lf 121509793849485)) (node (lf 2039929) (lf 81368424071188) (lf 2039929) (lf 2039929))) (node (node (lf 42334217805837) (lf 7822203197156533583896) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583703057) (lf 9298113876334496874550) (lf 7583703057) (lf 7583703057)) (node (lf 102762974726248130400632900) (lf 74774575529992) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3416479) (lf 1125991176375058454) (lf 3416479) (lf 3416479))) (node (node (lf 7674638256168252833928) (lf 7379454319987958022172) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8254873651) (lf 725162012505718792) (lf 8254873651) (lf 8254873651)) (node (lf 52232909905995) (lf 891795198986862604) (lf 52232909905995) (lf 52232909905995)) (node (lf 3195187) (lf 945866977925742618) (lf 3195187) (lf 3195187))) (node (node (lf 48932092846103) (lf 9297978755151535980574) (lf 48932092846103) (lf 48932092846103)) (node (lf 1564849) (lf 141298385469462) (lf 1564849) (lf 1564849)) (node (lf 17114587295) (lf 675618017215954958) (lf 17114587295) (lf 17114587295)) (node (lf 3514795) (lf 135253486813234) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122313) (lf 9150666003643397701648) (lf 1122313) (lf 1122313)) (node (lf 1384581) (lf 9298276000423524368428) (lf 1384581) (lf 1384581)) (node (lf 113813078204559) (lf 747674513084350472) (lf 113813078204559) (lf 113813078204559)) (node (lf 139105067032763) (lf 1125991176240840724) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 7526974222789667537028) (lf 7896026202248525037592) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 64324987412501) (lf 9298086856935755857978) (lf 64324987412501) (lf 64324987412501)) (node (lf 1540282755513507922) (lf 74774575726600) (lf 1540282755513507922) (lf 1540282755513507922)) (node (lf 3408145) (lf 945864783465955350) (lf 3408145) (lf 3408145))) (node (node (lf 10182981059645553156100) (lf 7600896313666168111132) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 4094074909) (lf 1157507577001721868) (lf 4094074909) (lf 4094074909)) (node (lf 138003407855819) (lf 91268860903436) (lf 138003407855819) (lf 138003407855819)) (node (lf 3375425) (lf 115459861659698) (lf 3375425) (lf 3375425))) (node (node (lf 7969822190145161560200) (lf 8043681222930297585694) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 46734412128261) (lf 111061479538714) (lf 46734412128261) (lf 46734412128261)) (node (lf 2105565) (lf 91268995448846) (lf 2105565) (lf 2105565)) (node (lf 3408249) (lf 945866977925742660) (lf 3408249) (lf 3408249)))) (node (node (node (lf 92919001391241) (lf 7379409281792660979736) (lf 92919001391241) (lf 92919001391241)) (node (lf 828759099802173576) (lf 8043618184630142189620) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14027448521) (lf 891790800671850504) (lf 14027448521) (lf 14027448521)) (node (lf 1153060609606779068) (lf 945864783331737620) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 81605370723237347941498886) (lf 9371846792941266337816) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 135802505322663) (lf 9150539933640156676168) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804653068487) (lf 909801899304763400) (lf 135804653068487) (lf 135804653068487)) (node (lf 3473689) (lf 135249997496342) (lf 3473689) (lf 3473689))) (node (node (lf 7822230220957885309060) (lf 9371927859933582409756) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564735) (lf 88520215707662) (lf 1564735) (lf 1564735)) (node (lf 8389369885) (lf 76973062258700) (lf 8389369885) (lf 8389369885)) (node (lf 3195211) (lf 16510402726) (lf 3195211) (lf 3195211))) (node (node (lf 85835946946058649289785356) (lf 6641611585233067819048) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 118761216090310) (lf 115459862306898) (lf 118761216090310) (lf 118761216090310)) (node (lf 62129722466349) (lf 78073110757390) (lf 62129722466349) (lf 62129722466349)) (node (lf 3506557) (lf 111063962910794) (lf 3506557) (lf 3506557)))) (node (node (node (lf 5033287691) (lf 7600815246673852039192) (lf 5033287691) (lf 5033287691)) (node (lf 3288719375) (lf 9150666023434607001652) (lf 3288719375) (lf 3288719375)) (node (lf 120410953392339) (lf 1107966881320566792) (lf 120410953392339) (lf 120410953392339)) (node (lf 2105599) (lf 135249863278612) (lf 2105599) (lf 2105599))) (node (node (lf 9346855575561) (lf 6198817663272125448220) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416639157) (lf 9298239993616737894484) (lf 12416639157) (lf 12416639157)) (node (lf 8120901705) (lf 7748272099076415275020) (lf 8120901705) (lf 8120901705)) (node (lf 3473695) (lf 7248166938) (lf 3473695) (lf 3473695))) (node (node (lf 87421443301523) (lf 8043555122140730982430) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819292319) (lf 141297176494100) (lf 12819292319) (lf 12819292319)) (node (lf 6376087583) (lf 135249326407692) (lf 6376087583) (lf 6376087583)) (node (lf 3391829) (lf 13288112178) (lf 3391829) (lf 3391829))) (node (node (lf 52228882915351) (lf 7527172394363048755240) (lf 52228882915351) (lf 52228882915351)) (node (lf 981897982156300426) (lf 115459526115396) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 68727597867093) (lf 1108000966584188942) (lf 68727597867093) (lf 68727597867093)) (node (lf 6715326490739862650896) (lf 135253487091786) (lf 6715326490739862650896) (lf 6715326490739862650896))))) (node (node (node (node (lf 1409392645) (lf 7527109330774125920272) (lf 1409392645) (lf 1409392645)) (node (lf 270365) (lf 7527109346167288709164) (lf 270365) (lf 270365)) (node (lf 990906280989769868) (lf 141303754670162) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 140754200477912) (lf 81371108425748) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 95117487743115) (lf 9297942723055982067736) (lf 95117487743115) (lf 95117487743115)) (node (lf 16174686383) (lf 9372062982216054931510) (lf 16174686383) (lf 16174686383)) (node (lf 102762974726248130400518164) (lf 108862792335368) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3547567) (lf 945838390623223830) (lf 3547567) (lf 3547567))) (node (node (lf 115458788458643) (lf 7822194192156302082076) (lf 115458788458643) (lf 115458788458643)) (node (lf 12752224443) (lf 108860778225672) (lf 12752224443) (lf 12752224443)) (node (lf 67626072694859) (lf 9224047653772882788364) (lf 67626072694859) (lf 67626072694859)) (node (lf 3326259) (lf 1126010965704917018) (lf 3326259) (lf 3326259))) (node (node (lf 84628054252200188107210760) (lf 7600896314765679738910) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1548465) (lf 108862456905750) (lf 1548465) (lf 1548465)) (node (lf 778273) (lf 78068681228302) (lf 778273) (lf 778273)) (node (lf 3309933) (lf 1126015363751493682) (lf 3309933) (lf 3309933)))) (node (node (node (lf 22541666164743) (lf 6198808653873847435288) (lf 22541666164743) (lf 22541666164743)) (node (lf 100617059377319) (lf 8855274920576303972398) (lf 100617059377319) (lf 100617059377319)) (node (lf 122609439662223) (lf 7453115184498247565320) (lf 122609439662223) (lf 122609439662223)) (node (lf 1144052860663316666) (lf 945837291111596052) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 7527046286980976582788) (lf 9371765728147973521432) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11363716799950966136852) (lf 8043744288718243676218) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 119311441748167) (lf 909801896486141960) (lf 119311441748167) (lf 119311441748167)) (node (lf 3522833) (lf 1126008768561102870) (lf 3522833) (lf 3522833))) (node (node (lf 99516339626131) (lf 8855274910680699322396) (lf 99516339626131) (lf 99516339626131)) (node (lf 8389107741) (lf 88520081686540) (lf 8389107741) (lf 8389107741)) (node (lf 1126020867820241098) (lf 91268861231116) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3506497) (lf 137450094542898) (lf 3506497) (lf 3506497))) (node (node (lf 50031738724379) (lf 9371864810638310735902) (lf 50031738724379) (lf 50031738724379)) (node (lf 1459212463857246212) (lf 7248027674) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1777825) (lf 78069889384462) (lf 1777825) (lf 1777825)) (node (lf 3539321) (lf 1126010965704917060) (lf 3539321) (lf 3539321)))) (node (node (node (lf 756688309946753156) (lf 7895918115857467949080) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 163831125213194) (lf 7896107282434980642868) (lf 163831125213194) (lf 163831125213194)) (node (lf 16174948557) (lf 639585921662042120) (lf 16174948557) (lf 16174948557)) (node (lf 14093889002893577273406) (lf 1126008768426885140) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 96217938927759) (lf 7822347312344609701912) (lf 96217938927759) (lf 96217938927759)) (node (lf 1107989974287310998) (lf 9371900864724097204300) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 8191327264458147414166) (lf 945830696323792904) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3195163) (lf 11140628506) (lf 3195163) (lf 3195163))) (node (node (lf 47830836387863) (lf 6641584558137745408030) (lf 47830836387863) (lf 47830836387863)) (node (lf 8523341883) (lf 88520215904270) (lf 8523341883) (lf 8523341883)) (node (lf 14832853149) (lf 909835985775837196) (lf 14832853149) (lf 14832853149)) (node (lf 3342667) (lf 111061815427146) (lf 3342667) (lf 3342667))) (node (node (lf 85837127663781805736230924) (lf 7600869298665473605672) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 972891882211819656) (lf 10805084210) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 17114734799) (lf 945864782929084430) (lf 17114734799) (lf 17114734799)) (node (lf 3506559) (lf 115462009421906) (lf 3506559) (lf 3506559)))) (node (node (node (lf 9597722763) (lf 9150341748868272947224) (lf 9597722763) (lf 9597722763)) (node (lf 105015105872015) (lf 7379535399074901999670) (lf 105015105872015) (lf 105015105872015)) (node (lf 981902380739747986) (lf 675614715459846152) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 3162371) (lf 108861717692438) (lf 3162371) (lf 3162371))) (node (node (lf 44531361898505) (lf 7379409283991684235292) (lf 44531361898505) (lf 44531361898505)) (node (lf 12416622761) (lf 9372026973210245202010) (lf 12416622761) (lf 12416622761)) (node (lf 14564384969) (lf 747678911399362572) (lf 14564384969) (lf 14564384969)) (node (lf 3195179) (lf 111055641018394) (lf 3195179) (lf 3195179))) (node (node (lf 118208171548823) (lf 7379508364282998194206) (lf 118208171548823) (lf 118208171548823)) (node (lf 17114325151) (lf 88520618704916) (lf 17114325151) (lf 17114325151)) (node (lf 8523604047) (lf 666610814739972110) (lf 8523604047) (lf 8523604047)) (node (lf 3424599) (lf 7785185330) (lf 3424599) (lf 3424599))) (node (node (lf 34636696838159) (lf 8043681228427855724584) (lf 34636696838159) (lf 34636696838159)) (node (lf 1679437) (lf 141304022384708) (lf 1679437) (lf 1679437)) (node (lf 1675407239156768852) (lf 1126035156303298574) (lf 1675407239156768852) (lf 1675407239156768852)) (node (lf 7600770206279531741200) (lf 135254023962706) (lf 7600770206279531741200) (lf 7600770206279531741200)))))) (node (node (node (node (node (lf 90117) (lf 6715389541134645952528) (lf 90117) (lf 90117)) (node (lf 86441664369572614550798358) (lf 7896161319033439420456) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 59928551710733) (lf 13288611948) (lf 59928551710733) (lf 59928551710733)) (node (lf 136905775308983) (lf 891795199523733524) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 24740152582155) (lf 7527046284777389129752) (lf 24740152582155) (lf 24740152582155)) (node (lf 3288719405) (lf 9371846809433940754486) (lf 3288719405) (lf 3288719405)) (node (lf 48933972369477) (lf 675614718681071624) (lf 48933972369477) (lf 48933972369477)) (node (lf 3252619) (lf 91269531992086) (lf 3252619) (lf 3252619))) (node (node (lf 79724190736521) (lf 8855148809891132719132) (lf 79724190736521) (lf 79724190736521)) (node (lf 16711622809) (lf 88520216551438) (lf 16711622809) (lf 16711622809)) (node (lf 14564368537) (lf 7748299120674179547148) (lf 14564368537) (lf 14564368537)) (node (lf 3391789) (lf 137447141310490) (lf 3391789) (lf 3391789))) (node (node (lf 819742003801809042) (lf 9150395795362336374814) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1056829) (lf 81371108483092) (lf 1056829) (lf 1056829)) (node (lf 17114587355) (lf 675618011176157198) (lf 17114587355) (lf 17114587355)) (node (lf 3539291) (lf 13288439858) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1122437) (lf 9150422809263519252496) (lf 1122437) (lf 1122437)) (node (lf 1319065) (lf 8043699245025388494892) (lf 1319065) (lf 1319065)) (node (lf 12322848423588720623630) (lf 137449758998636) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 69827377979451) (lf 91269397774356) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 112709673787525) (lf 7600869289869380583448) (lf 112709673787525) (lf 112709673787525)) (node (lf 16174686353) (lf 7600977394952135344186) (lf 16174686353) (lf 16174686353)) (node (lf 990910679573217428) (lf 135251071401992) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3244301) (lf 909809593067536406) (lf 3244301) (lf 3244301))) (node (node (lf 29138736029701) (lf 7822203199355556839452) (lf 29138736029701) (lf 29138736029701)) (node (lf 16778772667) (lf 945844441561317384) (lf 16778772667) (lf 16778772667)) (node (lf 104576584825608357357895706) (lf 909804095509053452) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3506485) (lf 16509665306) (lf 3506485) (lf 3506485))) (node (node (lf 101715094446217) (lf 9150422816960100646942) (lf 101715094446217) (lf 101715094446217)) (node (lf 2105529) (lf 1125988427595989014) (lf 2105529) (lf 2105529)) (node (lf 1827037) (lf 78072573542414) (lf 1827037) (lf 1827037)) (node (lf 3506545) (lf 137447141703730) (lf 3506545) (lf 3506545)))) (node (node (node (lf 22541666230281) (lf 8043483061248158040088) (lf 22541666230281) (lf 22541666230281)) (node (lf 1333096279248805896) (lf 8043681231726390607918) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 5436465225) (lf 9224002615577585745928) (lf 5436465225) (lf 5436465225)) (node (lf 68727732084797) (lf 909808493555908628) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 43432789811215) (lf 7896044216647034552344) (lf 43432789811215) (lf 43432789811215)) (node (lf 31339772796951) (lf 9371927876426256826426) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804250415255) (lf 945864782526431240) (lf 135804250415255) (lf 135804250415255)) (node (lf 3211543) (lf 9224281846451064619030) (lf 3211543) (lf 3211543))) (node (node (lf 117108525670533) (lf 9298077833243826683932) (lf 117108525670533) (lf 117108525670533)) (node (lf 12685058221) (lf 88520082161676) (lf 12685058221) (lf 12685058221)) (node (lf 8389369947) (lf 108861046800396) (lf 8389369947) (lf 8389369947)) (node (lf 3227973) (lf 11141021764) (lf 3227973) (lf 3227973))) (node (node (lf 10404369013426501148682) (lf 9150566932148176764958) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 14362984647) (lf 16510099482) (lf 14362984647) (lf 14362984647)) (node (lf 925769) (lf 78073110609934) (lf 925769) (lf 925769)) (node (lf 3309947) (lf 16509665348) (lf 3309947) (lf 3309947)))) (node (node (node (lf 1138699) (lf 9371657641756916432920) (lf 1138699) (lf 1138699)) (node (lf 7315365933) (lf 9371864822732938641460) (lf 7315365933) (lf 7315365933)) (node (lf 8855378520966094717072) (lf 666607514997129224) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 17114783935) (lf 9224281845351552991252) (lf 17114783935) (lf 17114783935))) (node (node (lf 113811198828687) (lf 9371873814539030609944) (lf 113811198828687) (lf 113811198828687)) (node (lf 8120639543) (lf 9298276018015710412876) (lf 8120639543) (lf 8120639543)) (node (lf 1777753) (lf 5460875833932270125068) (lf 1777753) (lf 1777753)) (node (lf 3375389) (lf 11141021722) (lf 3375389) (lf 3375389))) (node (node (lf 47830836371463) (lf 7822176178857304195102) (lf 47830836371463) (lf 47830836371463)) (node (lf 8523341871) (lf 909815644944941070) (lf 8523341871) (lf 8523341871)) (node (lf 14832738461) (lf 7748542315054057996300) (lf 14832738461) (lf 14832738461)) (node (lf 3457359) (lf 135254024437842) (lf 3457359) (lf 3457359))) (node (node (lf 990879889489035404) (lf 8043600163634562908200) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1486230763086635018) (lf 16510099506) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 16107815086) (lf 7748542316153569624078) (lf 16107815086) (lf 16107815086)) (node (lf 5829873768000938803216) (lf 137452242026604) (lf 5829873768000938803216) (lf 5829873768000938803216))))) (node (node (node (node (lf 1204357) (lf 7822230214356251344912) (lf 1204357) (lf 1204357)) (node (lf 855771900802154638) (lf 7527082324569524437036) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 100344827939109294114947084) (lf 1157540566511796298) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136356019486902) (lf 675621315750838292) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 42333143965709) (lf 7379481339386699038744) (lf 42333143965709) (lf 42333143965709)) (node (lf 7583703085) (lf 9150512902146787754038) (lf 7583703085) (lf 7583703085)) (node (lf 64327135158293) (lf 909801896485797896) (lf 64327135158293) (lf 64327135158293)) (node (lf 3318163) (lf 91269532319766) (lf 3318163) (lf 3318163))) (node (node (lf 6493974569610265067656) (lf 6346436651858344083484) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 8254906427) (lf 725156514947497992) (lf 8254906427) (lf 8254906427)) (node (lf 1794139) (lf 9224038646573628030988) (lf 1794139) (lf 1794139)) (node (lf 3457327) (lf 13288505370) (lf 3457327) (lf 3457327))) (node (node (lf 963870386419851410) (lf 7822239229252087496734) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 96718788214909369626001440) (lf 1125988427461771284) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967038111) (lf 7453160223793056235534) (lf 14967038111) (lf 14967038111)) (node (lf 3440993) (lf 945866977925742642) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1006706695) (lf 9371864802941729341456) (lf 1006706695) (lf 1006706695)) (node (lf 1417385) (lf 9150539918246993887276) (lf 1417385) (lf 1417385)) (node (lf 14027448519) (lf 5460866824533992112136) (lf 14027448519) (lf 14027448519)) (node (lf 1702428837122097210) (lf 91269398102036) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 112711552835717) (lf 7379517368183718068248) (lf 112711552835717) (lf 112711552835717)) (node (lf 168229171789875) (lf 9298077849736501100602) (lf 168229171789875) (lf 168229171789875)) (node (lf 1761367) (lf 909801896485994504) (lf 1761367) (lf 1761367)) (node (lf 3244303) (lf 135249997103126) (lf 3244303) (lf 3244303))) (node (node (lf 46732801187861) (lf 6863008536317934354460) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094124061) (lf 725160913262510092) (lf 4094124061) (lf 4094124061)) (node (lf 122610245066955) (lf 135249325670412) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522871) (lf 11140628530) (lf 3522871) (lf 3522871))) (node (node (lf 7969714099905612644488) (lf 7600959365160463040542) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 9445588753034933305504) (lf 10805084186) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1826977) (lf 108862792384526) (lf 1826977) (lf 1826977)) (node (lf 3309941) (lf 13288505412) (lf 3309941) (lf 3309941)))) (node (node (node (lf 92918464454789) (lf 6641539518842936737816) (lf 92918464454789) (lf 92918464454789)) (node (lf 97318121824393) (lf 9297978767246163886132) (lf 97318121824393) (lf 97318121824393)) (node (lf 5436416017) (lf 747675612595994632) (lf 5436416017) (lf 5436416017)) (node (lf 114852675792889672121417788) (lf 135249862885396) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 43433863667727) (lf 8043681219631762702360) (lf 43433863667727) (lf 43433863667727)) (node (lf 135802102669479) (lf 9298276008120105762874) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164807) (lf 1126008767621578760) (lf 135804116164807) (lf 135804116164807)) (node (lf 3375385) (lf 9224317875248083648534) (lf 3375385) (lf 3375385))) (node (node (lf 7822230220957885309074) (lf 8855419025868775440412) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16980091053) (lf 1125988426924900364) (lf 16980091053) (lf 16980091053)) (node (lf 6241820701) (lf 1125976880844259340) (lf 6241820701) (lf 6241820701)) (node (lf 3424585) (lf 115462009831506) (lf 3424585) (lf 3424585))) (node (node (lf 51129237069845) (lf 9372026940224896368670) (lf 51129237069845) (lf 51129237069845)) (node (lf 12101460473106039078920) (lf 11141390386) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 8120770601) (lf 909805195021025294) (lf 8120770601) (lf 8120770601)) (node (lf 3416479) (lf 137455463252036) (lf 3416479) (lf 3416479)))) (node (node (node (lf 5033271307) (lf 6862945483724127797272) (lf 5033271307) (lf 5033271307)) (node (lf 12684992653) (lf 9298086853637220974644) (lf 12684992653) (lf 12684992653)) (node (lf 185823237144659) (lf 7748299118475156291592) (lf 185823237144659) (lf 185823237144659)) (node (lf 1056893) (lf 9224317874148572020756) (lf 1056893) (lf 1056893))) (node (node (lf 927837191354318991) (lf 9371909843336049639448) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3825541145) (lf 9298113889528636407886) (lf 3825541145) (lf 3825541145)) (node (lf 5973401625) (lf 639588117464072204) (lf 5973401625) (lf 5973401625)) (node (lf 3522845) (lf 13287964698) (lf 3522845) (lf 3522845))) (node (node (lf 10256777031044749778950) (lf 6862963501421172195358) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12819325087) (lf 1125988427059118094) (lf 12819325087) (lf 12819325087)) (node (lf 6376087639) (lf 1108000966449971212) (lf 6376087639) (lf 6376087639)) (node (lf 3277139) (lf 16510140532) (lf 3277139) (lf 3277139))) (node (node (lf 1302559) (lf 7600896320263237877800) (lf 1302559) (lf 1302559)) (node (lf 120410282221707) (lf 13288874052) (lf 120410282221707) (lf 120410282221707)) (node (lf 13577380161132188794928) (lf 9224281842053018107918) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 8043483056850111528976) (lf 945866980207509578) (lf 8043483056850111528976) (lf 8043483056850111528976))))) (node (node (node (node (lf 872488965) (lf 9150404794865009737744) (lf 872488965) (lf 872488965)) (node (lf 8191210140627843072142) (lf 9297969755648862617644) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 120960239378634) (lf 141303754604618) (lf 120960239378634) (lf 120960239378634)) (node (lf 8121131097) (lf 108861583474708) (lf 8121131097) (lf 8121131097))) (node (node (lf 81000834017446539126980612) (lf 7895990173451506008088) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702701) (lf 9150666024534118629430) (lf 11879702701) (lf 11879702701)) (node (lf 102762089264516544363790356) (lf 135249057234952) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3449251) (lf 82467935895574) (lf 3449251) (lf 3449251))) (node (node (lf 10134659219) (lf 6715389547731715719196) (lf 10134659219) (lf 10134659219)) (node (lf 67623924949019) (lf 88519813054472) (lf 67623924949019) (lf 67623924949019)) (node (lf 67626341195859) (lf 7748308127873434304524) (lf 67626341195859) (lf 67626341195859)) (node (lf 3227955) (lf 111057922768922) (lf 3227955) (lf 3227955))) (node (node (lf 48929945329673) (lf 9371765731446508404766) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564833) (lf 88520752775190) (lf 1564833) (lf 1564833)) (node (lf 778333) (lf 1107967981234864142) (lf 778333) (lf 778333)) (node (lf 3539297) (lf 115455969345586) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13745036271623) (lf 9372026932528314974224) (lf 13745036271623) (lf 13745036271623)) (node (lf 1482925) (lf 9372080991117006307372) (lf 1482925) (lf 1482925)) (node (lf 14966972619) (lf 630578717978099720) (lf 14966972619) (lf 14966972619)) (node (lf 140204578660539) (lf 81368424267796) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 7527046280383705464964) (lf 8043600154838469885976) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11363464596172608782356) (lf 8855392020763685584954) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 12617996333166656897046) (lf 135249057431560) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 3440913) (lf 108861718364182) (lf 3440913) (lf 3440913))) (node (node (lf 86321931657363) (lf 7822257242551085383708) (lf 86321931657363) (lf 86321931657363)) (node (lf 8389107765) (lf 88520081489932) (lf 8389107765) (lf 8389107765)) (node (lf 999920078253867210) (lf 108862792368140) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3408193) (lf 11140956210) (lf 3408193) (lf 3408193))) (node (node (lf 17044376608779) (lf 9150485867354883948574) (lf 17044376608779) (lf 17044376608779)) (node (lf 1459212463857270853) (lf 141300800765978) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1810593) (lf 91268995514382) (lf 1810593) (lf 1810593)) (node (lf 3424633) (lf 111057922768964) (lf 3424633) (lf 3424633)))) (node (node (node (lf 110511187435657) (lf 7526983234382605828120) (lf 110511187435657) (lf 110511187435657)) (node (lf 3959808045) (lf 8855274923874838855732) (lf 3959808045) (lf 3959808045)) (node (lf 16174948559) (lf 7453124191697502322696) (lf 16174948559) (lf 16174948559)) (node (lf 140754468700348) (lf 108861584146452) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 81605370723245044522893318) (lf 7600977376260437671960) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 135801968320663) (lf 9150548940839411433544) (lf 135801968320663) (lf 135801968320663)) (node (lf 122609976533143) (lf 1107996568134959112) (lf 122609976533143) (lf 122609976533143)) (node (lf 3490073) (lf 1125982378402938902) (lf 3490073) (lf 3490073))) (node (node (lf 1237015) (lf 9372026939125384740892) (lf 1237015) (lf 1237015)) (node (lf 4228341815) (lf 141296773840910) (lf 4228341815) (lf 4228341815)) (node (lf 14832853205) (lf 76973599129612) (lf 14832853205) (lf 14832853205)) (node (lf 3244363) (lf 137452242387066) (lf 3244363) (lf 3244363))) (node (node (lf 85837127537679366701088780) (lf 9150368779262130241576) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 972891882211819656) (lf 11141390444) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 68726792233005) (lf 135249460232206) (lf 68726792233005) (lf 68726792233005)) (node (lf 3539325) (lf 135253487829066) (lf 3539325) (lf 3539325)))) (node (node (node (lf 221195) (lf 7822176175558769311768) (lf 221195) (lf 221195)) (node (lf 4228243471) (lf 9298239976024551850036) (lf 4228243471) (lf 4228243471)) (node (lf 118211795902611) (lf 675614712641273864) (lf 118211795902611) (lf 118211795902611)) (node (lf 2105597) (lf 91269531648022) (lf 2105597) (lf 2105597))) (node (node (lf 26939175854093) (lf 6346391615862070296604) (lf 26939175854093) (lf 26939175854093)) (node (lf 12416639145) (lf 9372026969911710318676) (lf 12416639145) (lf 12416639145)) (node (lf 5973286937) (lf 639588120148426764) (lf 5973286937) (lf 5973286937)) (node (lf 3424553) (lf 7785037850) (lf 3424553) (lf 3424553))) (node (node (lf 100615582834835) (lf 7379481342685233922078) (lf 100615582834835) (lf 100615582834835)) (node (lf 17114325175) (lf 91270270844948) (lf 17114325175) (lf 17114325175)) (node (lf 6376054863) (lf 666610811921399822) (lf 6376054863) (lf 6376054863)) (node (lf 3424597) (lf 111055641018418) (lf 3424597) (lf 3424597))) (node (node (lf 34636696870927) (lf 7600959370658021179432) (lf 34636696870927) (lf 34636696870927)) (node (lf 113263389532298) (lf 10805411908) (lf 113263389532298) (lf 113263389532298)) (node (lf 68727597867061) (lf 78073111085070) (lf 68727597867061) (lf 68727597867061)) (node (lf 6862900443329807499280) (lf 1126010965705195594) (lf 6862900443329807499280) (lf 6862900443329807499280))))) (node (node (node (node (lf 4630618117) (lf 7600896307069098344464) (lf 4630618117) (lf 4630618117)) (node (lf 270361) (lf 7600896322462261133356) (lf 270361) (lf 270361)) (node (lf 120960038027404) (lf 7785512993) (lf 120960038027404) (lf 120960038027404)) (node (lf 1153058410315055288) (lf 81371645296660) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 112709673787531) (lf 9371729699350954491928) (lf 112709673787531) (lf 112709673787531)) (node (lf 11879686313) (lf 9372080996614564446262) (lf 11879686313) (lf 11879686313)) (node (lf 119311307530389) (lf 909818393321357320) (lf 119311307530389) (lf 119311307530389)) (node (lf 3383707) (lf 82470620250134) (lf 3383707) (lf 3383707))) (node (node (lf 1220629) (lf 8043555121041219354652) (lf 1220629) (lf 1220629)) (node (lf 137451705696443) (lf 108862456791048) (lf 137451705696443) (lf 137451705696443)) (node (lf 50033349713947) (lf 91268860559372) (lf 50033349713947) (lf 50033349713947)) (node (lf 3375413) (lf 115455969345562) (lf 3375413) (lf 3375413))) (node (node (lf 84628054252200188107194376) (lf 7822257243650597011486) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1548449) (lf 909815645481811990) (lf 1548449) (lf 1548449)) (node (lf 1056861) (lf 78069889187854) (lf 1056861) (lf 1056861)) (node (lf 3342701) (lf 7785513010) (lf 3342701) (lf 3342701)))) (node (node (node (lf 40133852209159) (lf 6862891440528599253016) (lf 40133852209159) (lf 40133852209159)) (node (lf 11678318759) (lf 7527172397661583638574) (lf 11678318759) (lf 11678318759)) (node (lf 13893165199) (lf 7748263089678137262088) (lf 13893165199) (lf 13893165199)) (node (lf 138555311210682) (lf 81371108622356) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 1171471) (lf 7379535382582227583000) (lf 1171471) (lf 1171471)) (node (lf 12416622741) (lf 8855401027962940342330) (lf 12416622741) (lf 12416622741)) (node (lf 135804250415315) (lf 945830694041976840) (lf 135804250415315) (lf 135804250415315)) (node (lf 3178773) (lf 7748542320551616135190) (lf 3178773) (lf 3178773))) (node (node (lf 117108525670547) (lf 9150422815860589019164) (lf 117108525670547) (lf 117108525670547)) (node (lf 12685107381) (lf 141296639819788) (lf 12685107381) (lf 12685107381)) (node (lf 1126021967331868874) (lf 91268861296652) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3522881) (lf 13288915012) (lf 3522881) (lf 3522881))) (node (node (lf 50031738740763) (lf 8043708244528061857822) (lf 50031738740763) (lf 50031738740763)) (node (lf 118211393167559) (lf 10805411866) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105553) (lf 108861181018126) (lf 2105553) (lf 2105553)) (node (lf 3187075) (lf 115455969345604) (lf 3187075) (lf 3187075)))) (node (node (node (lf 900803498022609028) (lf 8043492068447412797464) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 163831125229578) (lf 9298059832039456702516) (lf 163831125229578) (lf 163831125229578)) (node (lf 14027432081) (lf 1107963582785634312) (lf 14027432081) (lf 14027432081)) (node (lf 1720445434923302974) (lf 7748542319452104507412) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 113810124972175) (lf 7896134288639582126104) (lf 113810124972175) (lf 113810124972175)) (node (lf 1515577) (lf 8855419052257054507084) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571222) (lf 1108000966181535752) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3244315) (lf 13288914970) (lf 3244315) (lf 3244315))) (node (node (lf 30238247673863) (lf 6715371534432717832222) (lf 30238247673863) (lf 30238247673863)) (node (lf 4228309039) (lf 141296774037518) (lf 4228309039) (lf 4228309039)) (node (lf 14832804045) (lf 945864782794866700) (lf 14832804045) (lf 14832804045)) (node (lf 3391821) (lf 135253487566922) (lf 3391821) (lf 3391821))) (node (node (lf 103914386137229) (lf 7896017203845363302440) (lf 103914386137229) (lf 103914386137229)) (node (lf 118761216090248) (lf 13288874034) (lf 118761216090248) (lf 118761216090248)) (node (lf 17114734767) (lf 108861181493262) (lf 17114734767) (lf 17114734767)) (node (lf 3539327) (lf 135254024699986) (lf 3539327) (lf 3539327)))) (node (node (node (lf 13624254603) (lf 9297915701458217795608) (lf 13624254603) (lf 13624254603)) (node (lf 12819226791) (lf 8043618185729653817398) (lf 12819226791) (lf 12819226791)) (node (lf 117661972979858) (lf 891795198718427144) (lf 117661972979858) (lf 117661972979858)) (node (lf 3187075) (lf 909809593067192342) (lf 3187075) (lf 3187075))) (node (node (lf 44533509398537) (lf 7526983236581629083676) (lf 44533509398537) (lf 44533509398537)) (node (lf 12416622745) (lf 9298276025712291807322) (lf 12416622745) (lf 12416622745)) (node (lf 16711885015) (lf 666609714020384780) (lf 16711885015) (lf 16711885015)) (node (lf 3244331) (lf 115454224400410) (lf 3244331) (lf 3244331))) (node (node (lf 118209782161559) (lf 7527082316872943042590) (lf 118209782161559) (lf 118209782161559)) (node (lf 9371806279240076607646) (lf 141297176838164) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6375989279) (lf 891794099609436174) (lf 6375989279) (lf 6375989279)) (node (lf 3539287) (lf 16509337650) (lf 3539287) (lf 3539287))) (node (node (lf 52228882882575) (lf 9150485872852442087464) (lf 52228882882575) (lf 52228882882575)) (node (lf 44535388921925) (lf 141300801781834) (lf 44535388921925) (lf 44535388921925)) (node (lf 1675405039931916340) (lf 675621309711040532) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 8043492064049366286352) (lf 135254024028242) (lf 8043492064049366286352) (lf 8043492064049366286352)))))) (node (node (node (node (node (lf 90119) (lf 6862963493724590800912) (lf 90119) (lf 90119)) (node (lf 86441664369572614550798350) (lf 8043744278822639026216) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 59928551661581) (lf 13288874100) (lf 59928551661581) (lf 59928551661581)) (node (lf 140204310192311) (lf 7453160227091591118868) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 15944059559941) (lf 6641611576436974796824) (lf 15944059559941) (lf 15944059559941)) (node (lf 3288719377) (lf 9150503894947532996662) (lf 3288719377) (lf 3288719377)) (node (lf 51132995625029) (lf 1107967980832210952) (lf 51132995625029) (lf 51132995625029)) (node (lf 3260675) (lf 108862792450070) (lf 3260675) (lf 3260675))) (node (node (lf 114908697059469) (lf 9150296715071022415900) (lf 114908697059469) (lf 114908697059469)) (node (lf 9150418326558640242840) (lf 10805583898) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 16711885001) (lf 666609717912698892) (lf 16711885001) (lf 16711885001)) (node (lf 3440941) (lf 111063962566682) (lf 3440941) (lf 3440941))) (node (node (lf 963857191877664914) (lf 9297969747952281223198) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 466993) (lf 88520619098132) (lf 466993) (lf 466993)) (node (lf 14967070879) (lf 675618012786769934) (lf 14967070879) (lf 14967070879)) (node (lf 3318163) (lf 13288505394) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000375941) (lf 9297996761853464100880) (lf 10000375941) (lf 10000375941)) (node (lf 1319057) (lf 9150503889449974857772) (lf 1319057) (lf 1319057)) (node (lf 1504253957957607438) (lf 141304022384748) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 68727731871803) (lf 108862792433684) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 95118293082253) (lf 7822230218754297856024) (lf 95118293082253) (lf 95118293082253)) (node (lf 32439284441139) (lf 8043699252721969889338) (lf 32439284441139) (lf 32439284441139)) (node (lf 118761551708308) (lf 1125991175435534344) (lf 118761551708308) (lf 118761551708308)) (node (lf 3293453) (lf 945838390623371286) (lf 3293453) (lf 3293453))) (node (node (lf 46732801155093) (lf 6862999529118679597084) (lf 46732801155093) (lf 46732801155093)) (node (lf 1548349) (lf 88519813726216) (lf 1548349) (lf 1548349)) (node (lf 121510733439179) (lf 945832893064888332) (lf 121510733439179) (lf 121510733439179)) (node (lf 3359031) (lf 137447141638170) (lf 3359031) (lf 3359031))) (node (node (lf 119307280490633) (lf 9297996769550045495326) (lf 119307280490633) (lf 119307280490633)) (node (lf 1450145) (lf 11141390362) (lf 1450145) (lf 1450145)) (node (lf 1827033) (lf 78073110413326) (lf 1827033) (lf 1827033)) (node (lf 3539313) (lf 111063962566724) (lf 3539313) (lf 3539313)))) (node (node (node (lf 40133852274697) (lf 6198817661073102192664) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879653543) (lf 9150485876150976970798) (lf 11879653543) (lf 11879653543)) (node (lf 5436465169) (lf 5460875831733246869512) (lf 5436465169) (lf 5436465169)) (node (lf 68727732019261) (lf 945837291111743508) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 43433863553039) (lf 8043618169236979400728) (lf 43433863553039) (lf 43433863553039)) (node (lf 11437260579666835947542) (lf 9150666026733141884986) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 122609976631495) (lf 108860778840072) (lf 122609976631495) (lf 122609976631495)) (node (lf 3227927) (lf 945838392368316438) (lf 3227927) (lf 3227927))) (node (node (lf 117110136348821) (lf 9371864809538799108124) (lf 117110136348821) (lf 117110136348821)) (node (lf 12685058205) (lf 141296640294924) (lf 12685058205) (lf 12685058205)) (node (lf 6241869853) (lf 909804095509250060) (lf 6241869853) (lf 6241869853)) (node (lf 3260741) (lf 16510140484) (lf 3260741) (lf 3260741))) (node (node (lf 1286173) (lf 9298140884738121613342) (lf 1286173) (lf 1286173)) (node (lf 1646665) (lf 17248993306) (lf 1646665) (lf 1646665)) (node (lf 991305) (lf 135249460084750) (lf 991305) (lf 991305)) (node (lf 3342715) (lf 137447141638212) (lf 3342715) (lf 3342715)))) (node (node (node (lf 1006739467) (lf 6420223625954293252120) (lf 1006739467) (lf 1006739467)) (node (lf 7315234829) (lf 7822347327737772490804) (lf 7315234829) (lf 7315234829)) (node (lf 1728595) (lf 666607516205088776) (lf 1728595) (lf 1728595)) (node (lf 9445881521099733975230) (lf 945837292856688660) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 783713206245908618) (lf 7896161310237346398232) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 3825639465) (lf 9372062994310682837068) (lf 3825639465) (lf 3825639465)) (node (lf 5973401685) (lf 5534662810227242549260) (lf 5973401685) (lf 5973401685)) (node (lf 3391773) (lf 16510140442) (lf 3391773) (lf 3391773))) (node (node (lf 47832447049751) (lf 8043537107742221467678) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341855) (lf 1157536164438687758) (lf 8523341855) (lf 8523341855)) (node (lf 16980353181) (lf 909804097791148044) (lf 16980353181) (lf 16980353181)) (node (lf 3162451) (lf 1126015366704611410) (lf 3162451) (lf 3162451))) (node (node (lf 990895282853224596) (lf 9150404808059149271080) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1486237360156401674) (lf 17248993330) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 17047339182) (lf 909805197302775822) (lf 17047339182) (lf 17047339182)) (node (lf 6862891436130552741904) (lf 16510402676) (lf 6862891436130552741904) (lf 6862891436130552741904))))) (node (node (node (node (lf 1204363) (lf 9150395787665754980368) (lf 1204363) (lf 1204363)) (node (lf 999887088878010510) (lf 7600869300864496861228) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 100344827939109294114897932) (lf 111061479817290) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1144050661371592886) (lf 91269397430292) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 42334217707533) (lf 7527055291976643887128) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288670225) (lf 9298086854736732602422) (lf 3288670225) (lf 3288670225)) (node (lf 48933972254741) (lf 945830694041632776) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326211) (lf 91269532385302) (lf 3326211) (lf 3326211))) (node (node (lf 7674638256168252850316) (lf 6420223628153316507676) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 67624193450011) (lf 725157614459142152) (lf 67624193450011) (lf 67624193450011)) (node (lf 51133398278171) (lf 675616911664529420) (lf 51133398278171) (lf 51133398278171)) (node (lf 3506479) (lf 16510402586) (lf 3506479) (lf 3506479))) (node (node (lf 1253401) (lf 8043600158137004769310) (lf 1253401) (lf 1253401)) (node (lf 1564861) (lf 88520752578582) (lf 1564861) (lf 1564861)) (node (lf 17114587343) (lf 7748308128972945932302) (lf 17114587343) (lf 17114587343)) (node (lf 3473761) (lf 111057922768946) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1543577607) (lf 9150539902853831098384) (lf 1543577607) (lf 1543577607)) (node (lf 12148088965) (lf 9298113870836938735660) (lf 12148088965) (lf 12148088965)) (node (lf 122609439695047) (lf 5534653800828964536328) (lf 122609439695047) (lf 122609439695047)) (node (lf 1702429936633724986) (lf 91269398167572) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 112711552966797) (lf 7600878297068635340824) (lf 112711552966797) (lf 112711552966797)) (node (lf 168229171806259) (lf 8855364999165921312826) (lf 168229171806259) (lf 168229171806259)) (node (lf 48934106587159) (lf 945830694041829384) (lf 48934106587159) (lf 48934106587159)) (node (lf 3293455) (lf 1125982378402545686) (lf 3293455) (lf 3293455))) (node (node (lf 10182981046451145187332) (lf 7379517370382741323804) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 8389107771) (lf 1157506477490077708) (lf 8389107771) (lf 8389107771)) (node (lf 138003676356819) (lf 1125976880844062732) (lf 138003676356819) (lf 138003676356819)) (node (lf 3359035) (lf 13288914994) (lf 3359035) (lf 3359035))) (node (node (lf 7969822190145161576596) (lf 7822320294045380313118) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 46734412161093) (lf 17247535130) (lf 46734412161093) (lf 46734412161093)) (node (lf 1810649) (lf 909818393724010510) (lf 1810649) (lf 1810649)) (node (lf 3342709) (lf 16510402628) (lf 3342709) (lf 3342709)))) (node (node (node (lf 110510650499205) (lf 6715326495137909162008) (lf 110510650499205) (lf 110510650499205)) (node (lf 101716168335497) (lf 7822257255745224917044) (lf 101716168335497) (lf 101716168335497)) (node (lf 7583965201) (lf 639585917232857096) (lf 7583965201) (lf 7583965201)) (node (lf 114852675792886373586534460) (lf 1125981278890917908) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 81604190059559036492267526) (lf 9150485864056349065240) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 135802102669463) (lf 9372080998813587701818) (lf 135802102669463) (lf 135802102669463)) (node (lf 118211661586583) (lf 7748542312855034740744) (lf 118211661586583) (lf 118211661586583)) (node (lf 3408153) (lf 82471157596182) (lf 3408153) (lf 3408153))) (node (node (lf 7822230218758660702340) (lf 9150566931048665137180) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16980091037) (lf 725160913396727822) (lf 16980091037) (lf 16980091037)) (node (lf 8389369933) (lf 108861046947852) (lf 8389369933) (lf 8389369933)) (node (lf 3457353) (lf 13288915052) (lf 3457353) (lf 3457353))) (node (node (lf 33537051025421) (lf 9298275992726942973982) (lf 33537051025421) (lf 33537051025421)) (node (lf 114912455614601) (lf 11141390404) (lf 114912455614601) (lf 114912455614601)) (node (lf 68727060930637) (lf 945833992576860174) (lf 68727060930637) (lf 68727060930637)) (node (lf 3441021) (lf 945866985710436426) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1812062219) (lf 7379454317788934766616) (lf 1812062219) (lf 1812062219)) (node (lf 103365905588364) (lf 8855392017465150701620) (lf 103365905588364) (lf 103365905588364)) (node (lf 185823505580115) (lf 666607518889443336) (lf 185823505580115) (lf 185823505580115)) (node (lf 1056889) (lf 81371645968404) (lf 1056889) (lf 1056889))) (node (node (lf 927837191354310794) (lf 9372026936926361485336) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 8120639529) (lf 9298276019115222040654) (lf 8120639529) (lf 8120639529)) (node (lf 5973385289) (lf 891790800940285964) (lf 5973385289) (lf 5973385289)) (node (lf 3359007) (lf 111055640870938) (lf 3359007) (lf 3359007))) (node (node (lf 10256777044238889312262) (lf 7379472335485979164702) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 17114325179) (lf 725162013311025172) (lf 17114325179) (lf 17114325179)) (node (lf 6376087631) (lf 76973599457292) (lf 6376087631) (lf 6376087631)) (node (lf 3293523) (lf 137450094542964) (lf 3293523) (lf 3293523))) (node (node (lf 17044242358287) (lf 8043618178033072422952) (lf 17044242358287) (lf 17044242358287)) (node (lf 120410416439435) (lf 17248600132) (lf 120410416439435) (lf 120410416439435)) (node (lf 16174948529) (lf 945833994321805326) (lf 16174948529) (lf 16174948529)) (node (lf 6346391609265000529936) (lf 1108000970610720842) (lf 6346391609265000529936) (lf 6346391609265000529936))))) (node (node (node (node (lf 1409359877) (lf 9371765723749927010320) (lf 1409359877) (lf 1409359877)) (node (lf 1318945) (lf 7600878308063751618604) (lf 1318945) (lf 1318945)) (node (lf 990906280989769868) (lf 1157562556744679498) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8121131065) (lf 909808493555564564) (lf 8121131065) (lf 8121131065))) (node (node (lf 81000834017453136196747268) (lf 8043564126041450856472) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11879702697) (lf 9372026953419035902006) (lf 11879702697) (lf 11879702697)) (node (lf 102762974726248130400632852) (lf 91268592320520) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3482023) (lf 108861717889046) (lf 3482023) (lf 3482023))) (node (node (lf 14161191059) (lf 6862963500321660567580) (lf 14161191059) (lf 14161191059)) (node (lf 8254873627) (lf 88519813251080) (lf 8254873627) (lf 8254873627)) (node (lf 52232909840411) (lf 675616917167456268) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277107) (lf 111058459639834) (lf 3277107) (lf 3277107))) (node (node (lf 48932092846101) (lf 7379535385880762466334) (lf 48932092846101) (lf 48932092846101)) (node (lf 2105535) (lf 141297310908438) (lf 2105535) (lf 2105535)) (node (lf 778329) (lf 9224047654872394416142) (lf 778329) (lf 778329)) (node (lf 3178861) (lf 115456506216498) (lf 3178861) (lf 3178861)))) (node (node (node (lf 22541129293831) (lf 9298275985030361579536) (lf 22541129293831) (lf 22541129293831)) (node (lf 1482885) (lf 7379508373079091216430) (lf 1482885) (lf 1482885)) (node (lf 13893197967) (lf 630578719186059272) (lf 13893197967) (lf 13893197967)) (node (lf 139654890217690) (lf 108861583671316) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 7527046286980976582794) (lf 9150404799263056248856) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 93091568025198314593337364) (lf 9150539925943575281722) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12617996333166656897046) (lf 1125974681821003784) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 3457297) (lf 108861718429718) (lf 3457297) (lf 3457297))) (node (node (lf 99516071190675) (lf 7896044218846057807900) (lf 99516071190675) (lf 99516071190675)) (node (lf 4094009373) (lf 141296639623180) (lf 4094009373) (lf 4094009373)) (node (lf 1126021967399051474) (lf 909818393589792780) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3440961) (lf 11141021746) (lf 3440961) (lf 3440961))) (node (node (lf 32437673631771) (lf 9298059819944828796958) (lf 32437673631771) (lf 32437673631771)) (node (lf 1459208065542299652) (lf 115459526115354) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1777873) (lf 135251071451150) (lf 1777873) (lf 1777873)) (node (lf 3449251) (lf 111058459639876) (lf 3449251) (lf 3449251)))) (node (node (node (lf 110512261177481) (lf 7600770210677578252312) (lf 110512261177481) (lf 110512261177481)) (node (lf 1342104577880981514) (lf 9297996781644673400884) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 14027448465) (lf 7748272096877392019464) (lf 14027448465) (lf 14027448465)) (node (lf 2089087) (lf 108861584211988) (lf 2089087) (lf 2089087))) (node (node (lf 87420906365067) (lf 7822338305145354944536) (lf 87420906365067) (lf 87420906365067)) (node (lf 855785096552431766) (lf 9372026963314640552008) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 135804116066455) (lf 9224281838754483224584) (lf 135804116066455) (lf 135804116066455)) (node (lf 3522841) (lf 1126035156840169494) (lf 3522841) (lf 3522841))) (node (node (lf 17044108140551) (lf 6346436652957855711262) (lf 17044108140551) (lf 17044108140551)) (node (lf 4228341807) (lf 91270270795790) (lf 4228341807) (lf 4228341807)) (node (lf 14832853197) (lf 135249326014476) (lf 14832853197) (lf 14832853197)) (node (lf 3260747) (lf 945866983562952778) (lf 3260747) (lf 3260747))) (node (node (lf 85837127663781805736280084) (lf 6715425583125804515368) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 114362699792520) (lf 17248338028) (lf 114362699792520) (lf 114362699792520)) (node (lf 1639371844329504812) (lf 1125977980356034574) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3359103) (lf 1126010970805583946) (lf 3359103) (lf 3359103)))) (node (node (node (lf 5033385995) (lf 7895963151853741735960) (lf 5033385995) (lf 5033385995)) (node (lf 1360121175547961358) (lf 9372026952319524274228) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 120410953375891) (lf 747680010642571272) (lf 120410953375891) (lf 120410953375891)) (node (lf 2105593) (lf 82466727739414) (lf 2105593) (lf 2105593))) (node (node (lf 44531361898509) (lf 6641539521041959993372) (lf 44531361898509) (lf 44531361898509)) (node (lf 12416639129) (lf 9372026971011221946454) (lf 12416639129) (lf 12416639129)) (node (lf 8120901657) (lf 639588120685297676) (lf 8120901657) (lf 8120901657)) (node (lf 3457321) (lf 16509190170) (lf 3457321) (lf 3457321))) (node (node (lf 118207768879251) (lf 8043564129339985739806) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819226783) (lf 88520618557460) (lf 12819226783) (lf 12819226783)) (node (lf 8523604055) (lf 747678911533580302) (lf 8523604055) (lf 8523604055)) (node (lf 3490133) (lf 115454224400434) (lf 3490133) (lf 3490133))) (node (node (lf 52228882915343) (lf 7822320299542938452008) (lf 52228882915343) (lf 52228882915343)) (node (lf 119860459298954) (lf 10805477444) (lf 119860459298954) (lf 119860459298954)) (node (lf 66528305913909) (lf 135249460559886) (lf 66528305913909) (lf 66528305913909)) (node (lf 7379409277394614468624) (lf 135253487157322) (lf 7379409277394614468624) (lf 7379409277394614468624))))) (node (node (node (node (lf 4630683653) (lf 7822257235954015617040) (lf 4630683653) (lf 4630683653)) (node (lf 270353) (lf 8043618180232095678508) (lf 270353) (lf 270353)) (node (lf 120960239378572) (lf 8657993836) (lf 120960239378572) (lf 120960239378572)) (node (lf 140754200232120) (lf 135249862541332) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 95118293049483) (lf 6715425574329711493144) (lf 95118293049483) (lf 95118293049483)) (node (lf 11879686289) (lf 7600959380553625829434) (lf 11879686289) (lf 11879686289)) (node (lf 121510330785941) (lf 945847190340386824) (lf 121510330785941) (lf 121510330785941)) (node (lf 3211529) (lf 82471157121046) (lf 3211529) (lf 3211529))) (node (node (lf 15944596496389) (lf 9297933718055750565916) (lf 15944596496389) (lf 15944596496389)) (node (lf 137451705696443) (lf 108860779012104) (lf 137451705696443) (lf 137451705696443)) (node (lf 67626072694811) (lf 76969169600524) (lf 67626072694811) (lf 67626072694811)) (node (lf 3391797) (lf 115456506216474) (lf 3391797) (lf 3391797))) (node (node (lf 84122774184073) (lf 7896044219945569435678) (lf 84122774184073) (lf 84122774184073)) (node (lf 2105533) (lf 88520753250326) (lf 2105533) (lf 2105533)) (node (lf 729169) (lf 108861180821518) (lf 729169) (lf 729169)) (node (lf 3285391) (lf 16509665330) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13745036271621) (lf 7379400274593406222360) (lf 13745036271621) (lf 13745036271621)) (node (lf 12215189671) (lf 7600959373956556062766) (lf 12215189671) (lf 12215189671)) (node (lf 8191291231262545068174) (lf 630578721870413832) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139654822838458) (lf 81371645493268) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 17043571204107) (lf 7527109335172172431384) (lf 17043571204107) (lf 17043571204107)) (node (lf 12685058197) (lf 8855419042361449857082) (lf 12685058197) (lf 12685058197)) (node (lf 119311441748119) (lf 74774039003144) (lf 119311441748119) (lf 119311441748119)) (node (lf 3277077) (lf 909809595349286934) (lf 3277077) (lf 3277077))) (node (node (lf 99516339658901) (lf 9297996768450533867548) (lf 99516339658901) (lf 99516339658901)) (node (lf 12685107373) (lf 88520081833996) (lf 12685107373) (lf 12685107373)) (node (lf 1810525) (lf 135251071434764) (lf 1810525) (lf 1810525)) (node (lf 3547567) (lf 111061815083076) (lf 3547567) (lf 3547567))) (node (node (lf 10404224882845128286218) (lf 8043735266125826129950) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 117661570236615) (lf 17247862810) (lf 117661570236615) (lf 117661570236615)) (node (lf 1712289) (lf 909805195020877838) (lf 1712289) (lf 1712289)) (node (lf 3219847) (lf 135254023749700) (lf 3219847) (lf 3219847)))) (node (node (node (lf 900812294115631236) (lf 8855148807692109463576) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1417261) (lf 7822338320538517733428) (lf 1417261) (lf 1417261)) (node (lf 16174948553) (lf 5534689829625983565832) (lf 16174948553) (lf 16174948553)) (node (lf 17114816759) (lf 909808495837659156) (lf 17114816759) (lf 17114816759))) (node (node (lf 113811198713999) (lf 8043708241229526974488) (lf 113811198713999) (lf 113811198713999)) (node (lf 3825655861) (lf 9298140910026889052236) (lf 3825655861) (lf 3825655861)) (node (lf 9076770979996205891734) (lf 74774576201736) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3277083) (lf 111061815083034) (lf 3277083) (lf 3277083))) (node (node (lf 47830433718279) (lf 6862945487022662680606) (lf 47830433718279) (lf 47830433718279)) (node (lf 4228309023) (lf 88520216051726) (lf 4228309023) (lf 4228309023)) (node (lf 16980353237) (lf 108861047275532) (lf 16980353237) (lf 16980353237)) (node (lf 3457357) (lf 1126010968658100298) (lf 3457357) (lf 3457357))) (node (node (lf 121506572181645) (lf 7379517376979811090472) (lf 121506572181645) (lf 121506572181645)) (node (lf 1663051) (lf 111061479538738) (lf 1663051) (lf 1663051)) (node (lf 17114456239) (lf 108861181558798) (lf 17114456239) (lf 17114456239)) (node (lf 7379382255796850196496) (lf 1126015368852095058) (lf 7379382255796850196496) (lf 7379382255796850196496)))) (node (node (node (lf 13624270987) (lf 9371702677753190219800) (lf 13624270987) (lf 13624270987)) (node (lf 11745419407) (lf 8855274924974350483510) (lf 11745419407) (lf 11745419407)) (node (lf 119860996235410) (lf 7453160220494521352200) (lf 119860996235410) (lf 119860996235410)) (node (lf 3195139) (lf 945838390623027222) (lf 3195139) (lf 3195139))) (node (node (lf 82209907429036952849072140) (lf 7822131141761518780444) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16711622837) (lf 9298276037806919712880) (lf 16711622837) (lf 16711622837)) (node (lf 14564384921) (lf 666609715228344332) (lf 14564384921) (lf 14564384921)) (node (lf 3260715) (lf 7248314394) (lf 3260715) (lf 3260715))) (node (node (lf 100615985488019) (lf 7822230222052832739358) (lf 100615985488019) (lf 100615985488019)) (node (lf 516153) (lf 108862456889364) (lf 516153) (lf 516153)) (node (lf 8523603999) (lf 7453151216593801478158) (lf 8523603999) (lf 8523603999)) (node (lf 3359067) (lf 137447141310514) (lf 3359067) (lf 3359067))) (node (node (lf 52231030431767) (lf 9298059825442386935848) (lf 52231030431767) (lf 52231030431767)) (node (lf 51132458688581) (lf 115462009790546) (lf 51132458688581) (lf 51132458688581)) (node (lf 1675407238955171892) (lf 747680011447877652) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 9150296708473952649232) (lf 16509730924) (lf 9150296708473952649232) (lf 9150296708473952649232)))))) (node (node (node (node (node (lf 141837671120900) (lf 9150359758868735950864) (lf 141837671120900) (lf 141837671120900)) (node (lf 86441664369572614550765582) (lf 9150548923247225389096) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 100344827939109294114947140) (lf 16510402721) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139654621749462) (lf 7748308132271480815636) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 24740152582149) (lf 6715398552731947221016) (lf 24740152582149) (lf 24740152582149)) (node (lf 3288703017) (lf 9371864823832450269238) (lf 3288703017) (lf 3288703017)) (node (lf 64327135158341) (lf 74771354304520) (lf 64327135158341) (lf 64327135158341)) (node (lf 3285391) (lf 909818394260881430) (lf 3285391) (lf 3285391))) (node (node (lf 114908697059465) (lf 9297870667660967264284) (lf 114908697059465) (lf 114908697059465)) (node (lf 1531963) (lf 17247928353) (lf 1531963) (lf 1531963)) (node (lf 14564270233) (lf 666609718449569804) (lf 14564270233) (lf 14564270233)) (node (lf 3457325) (lf 115462009143322) (lf 3457325) (lf 3457325))) (node (node (lf 963870386017198226) (lf 6863008537417445982238) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 466977) (lf 141297177231380) (lf 466977) (lf 466977)) (node (lf 14967038159) (lf 675618013994729486) (lf 14967038159) (lf 14967038159)) (node (lf 3375457) (lf 16510402610) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1155205) (lf 9371783738148436525072) (lf 1155205) (lf 1155205)) (node (lf 12148121769) (lf 9298077842039919706156) (lf 12148121769) (lf 12148121769)) (node (lf 114912858300615) (lf 141304022384756) (lf 114912858300615) (lf 114912858300615)) (node (lf 69827243499579) (lf 909818394126663700) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 112710479126669) (lf 7896017195049270280216) (lf 112710479126669) (lf 112710479126669)) (node (lf 1378133375436881971) (lf 8855355991966666555450) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 120960574963860) (lf 74771354501128) (lf 120960574963860) (lf 120960574963860)) (node (lf 3326221) (lf 82470620397590) (lf 3326221) (lf 3326221))) (node (node (lf 29139004465157) (lf 7822230220953321111580) (lf 29139004465157) (lf 29139004465157)) (node (lf 4094124085) (lf 88519813791752) (lf 4094124085) (lf 4094124085)) (node (lf 138003542139091) (lf 76973061914636) (lf 138003542139091) (lf 138003542139091)) (node (lf 3408183) (lf 16509730842) (lf 3408183) (lf 3408183))) (node (node (lf 119309428007061) (lf 9371783745845017919518) (lf 119309428007061) (lf 119309428007061)) (node (lf 2105521) (lf 10804936730) (lf 2105521) (lf 2105521)) (node (lf 1827025) (lf 135249459888142) (lf 1827025) (lf 1827025)) (node (lf 3178869) (lf 115462009143364) (lf 3178869) (lf 3178869)))) (node (node (node (lf 79791760605869319544422404) (lf 6346391613663047041048) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12416524455) (lf 9372026949020989390894) (lf 12416524455) (lf 12416524455)) (node (lf 5436448841) (lf 5534662808028219293704) (lf 5436448841) (lf 5436448841)) (node (lf 114852675792889672658419772) (lf 81371108769812) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 43433863536651) (lf 8855274908481676066840) (lf 43433863536651) (lf 43433863536651)) (node (lf 1396149973103861782) (lf 9298239979323086733370) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 135804653068499) (lf 108860778905608) (lf 135804653068499) (lf 135804653068499)) (node (lf 3277079) (lf 945838392905187350) (lf 3277079) (lf 3277079))) (node (node (lf 6641530511650192507012) (lf 8043735265026314502172) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16980091061) (lf 88520082227212) (lf 16980091061) (lf 16980091061)) (node (lf 6241820749) (lf 76973062111244) (lf 6241820749) (lf 6241820749)) (node (lf 3293509) (lf 137450094542916) (lf 3293509) (lf 3293509))) (node (node (lf 15944730714125) (lf 9371927861033094037534) (lf 15944730714125) (lf 15944730714125)) (node (lf 5973286981) (lf 137449758998554) (lf 5973286981) (lf 5973286981)) (node (lf 8121098313) (lf 1125977980355887118) (lf 8121098313) (lf 8121098313)) (node (lf 3375485) (lf 16509730884) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1812045835) (lf 6641584554839210524696) (lf 1812045835) (lf 1812045835)) (node (lf 11068532865974057410572) (lf 8855364995867386429492) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 50033618231379) (lf 891794099206782984) (lf 50033618231379) (lf 50033618231379)) (node (lf 2105473) (lf 945837293393559572) (lf 2105473) (lf 2105473))) (node (node (lf 927828394321764490) (lf 8043744270026546003992) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3825639449) (lf 9372081008709192351820) (lf 3825639449) (lf 3825639449)) (node (lf 5973401673) (lf 747675612864430092) (lf 5973401673) (lf 5973401673)) (node (lf 3440925) (lf 137450094542874) (lf 3440925) (lf 3440925))) (node (node (lf 47832446984199) (lf 9150341752166807830558) (lf 47832446984199) (lf 47832446984199)) (node (lf 12819325111) (lf 945844441963970574) (lf 12819325111) (lf 12819325111)) (node (lf 9298154428528259072156) (lf 945832894810177548) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3195219) (lf 11141021804) (lf 3195219) (lf 3195219))) (node (node (lf 990895282853224588) (lf 9371765736944066543656) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1486237360290619402) (lf 137449758998578) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1974385) (lf 909805197839646734) (lf 1974385) (lf 1974385)) (node (lf 7379400270195359711248) (lf 137455463874682) (lf 7379400270195359711248) (lf 7379400270195359711248))))) (node (node (node (node (lf 9799024772) (lf 9297969740255699828752) (lf 9799024772) (lf 9799024772)) (node (lf 999903581619609750) (lf 7822230229749414133804) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 114912724082829) (lf 111061479882826) (lf 114912724082829) (lf 114912724082829)) (node (lf 139654554370230) (lf 81367216111636) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 24740957888517) (lf 7600842268271616311320) (lf 24740957888517) (lf 24740957888517)) (node (lf 7583703081) (lf 9150539923744552026166) (lf 7583703081) (lf 7583703081)) (node (lf 64327135043605) (lf 74774038659080) (lf 64327135043605) (lf 64327135043605)) (node (lf 3350935) (lf 135251071516694) (lf 3350935) (lf 3350935))) (node (node (lf 7674638256168252850312) (lf 6862945485923151052828) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3959840795) (lf 725160912994074632) (lf 3959840795) (lf 3959840795)) (node (lf 67626206978075) (lf 747680010911006732) (lf 67626206978075) (lf 67626206978075)) (node (lf 3162419) (lf 137452242026522) (lf 3162419) (lf 3162419))) (node (node (lf 13745439023113) (lf 9150404802561591132190) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564857) (lf 91270270861334) (lf 1564857) (lf 1564857)) (node (lf 14966972575) (lf 675618016679084046) (lf 14966972575) (lf 14966972575)) (node (lf 3490145) (lf 111058459639858) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1543626759) (lf 9298113855443775946768) (lf 1543626759) (lf 1543626759)) (node (lf 1482921) (lf 9372026947921477763116) (lf 1482921) (lf 1482921)) (node (lf 13893198023) (lf 630578716367486984) (lf 13893198023) (lf 13893198023)) (node (lf 140204713140443) (lf 135251071500308) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 6346382602072256233604) (lf 7822239225953552613400) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1482805) (lf 9150512904345811009594) (lf 1482805) (lf 1482805)) (node (lf 52232641470487) (lf 74774038855688) (lf 52232641470487) (lf 52232641470487)) (node (lf 3375377) (lf 909835986446925846) (lf 3375377) (lf 3375377))) (node (node (lf 10182981059645284720644) (lf 9371765730346996776988) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 4094074925) (lf 725162012774154252) (lf 4094074925) (lf 4094074925)) (node (lf 138003676356811) (lf 91268860755980) (lf 138003676356811) (lf 138003676356811)) (node (lf 3350935) (lf 111061815083058) (lf 3350935) (lf 3350935))) (node (node (lf 7969822190145161576584) (lf 7896107270340352737310) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 42336097181701) (lf 13288874010) (lf 42336097181701) (lf 42336097181701)) (node (lf 1810641) (lf 945847190743040014) (lf 1810641) (lf 1810641)) (node (lf 3252619) (lf 137452242026564) (lf 3252619) (lf 3252619)))) (node (node (node (lf 110512261111941) (lf 6862900447727854010392) (lf 110512261111941) (lf 110512261111941)) (node (lf 12416524425) (lf 7896044232040197341236) (lf 12416524425) (lf 12416524425)) (node (lf 14027448525) (lf 639585918440816648) (lf 14027448525) (lf 14027448525)) (node (lf 140754468946140) (lf 909835986312708116) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 81605370651179753903570950) (lf 9298059816646293913624) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 105015642742935) (lf 9371864833728054919240) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116164759) (lf 909801898767892488) (lf 135804116164759) (lf 135804116164759)) (node (lf 3424537) (lf 135249997430806) (lf 3424537) (lf 3424537))) (node (node (lf 7822230220957683957892) (lf 9298140883638609985564) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9298010295745849426076) (lf 725162012908371982) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6241755165) (lf 945832893065232396) (lf 6241755165) (lf 6241755165)) (node (lf 3162443) (lf 13288915060) (lf 3162443) (lf 3162443))) (node (node (lf 51129237069837) (lf 9372080983420424912926) (lf 51129237069837) (lf 51129237069837)) (node (lf 119310502125705) (lf 111061815795786) (lf 119310502125705) (lf 119310502125705)) (node (lf 68727060930605) (lf 78072573886478) (lf 68727060930605) (lf 68727060930605)) (node (lf 3473789) (lf 111063962845258) (lf 3473789) (lf 3473789)))) (node (node (node (lf 122891) (lf 7527028270378879615000) (lf 122891) (lf 122891)) (node (lf 1433647) (lf 9298113875234985246772) (lf 1433647) (lf 1433647)) (node (lf 185823505596499) (lf 666607519426314248) (lf 185823505596499) (lf 185823505596499)) (node (lf 1056881) (lf 135249863213076) (lf 1056881) (lf 1056881))) (node (node (lf 1187857) (lf 9372062965723380514840) (lf 1187857) (lf 1187857)) (node (lf 8120639513) (lf 9150666041026793046100) (lf 8120639513) (lf 8120639513)) (node (lf 8120901717) (lf 7453124193896525578252) (lf 8120901717) (lf 8120901717)) (node (lf 3408159) (lf 115454224252954) (lf 3408159) (lf 3408159))) (node (node (lf 10256777044239291965446) (lf 7527046288075924013086) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12819292335) (lf 88520618360852) (lf 12819292335) (lf 12819292335)) (node (lf 8523604059) (lf 1125976880844734476) (lf 8523604059) (lf 8523604059)) (node (lf 3342675) (lf 137455463612538) (lf 3342675) (lf 3342675))) (node (node (lf 34636696870935) (lf 8855274917277769089064) (lf 34636696870935) (lf 34636696870935)) (node (lf 119860593524939) (lf 111061479538756) (lf 119860593524939) (lf 119860593524939)) (node (lf 140753663295664) (lf 945833994858676238) (lf 140753663295664) (lf 140753663295664)) (node (lf 6641539514444890226704) (lf 111058459918410) (lf 6641539514444890226704) (lf 6641539514444890226704))))) (node (node (node (node (lf 4630585349) (lf 7379535378184181071888) (lf 4630585349) (lf 4630585349)) (node (lf 270367) (lf 9150404810258172526636) (lf 270367) (lf 270367)) (node (lf 114362968260748) (lf 135254024396882) (lf 114362968260748) (lf 114362968260748)) (node (lf 13872528070710125068344) (lf 945837291111399444) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 86321394720907) (lf 9150368770466037219352) (lf 86321394720907) (lf 86321394720907)) (node (lf 11879702673) (lf 9298276005921082507318) (lf 11879702673) (lf 11879702673)) (node (lf 102762974726246480931749908) (lf 91268592467976) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3514795) (lf 909809593067388950) (lf 3514795) (lf 3514795))) (node (node (lf 14161207443) (lf 7527046286976412385308) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550665754) (lf 88519813398536) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 67626341195803) (lf 675616917704327180) (lf 67626341195803) (lf 67626341195803)) (node (lf 3309875) (lf 135253486813210) (lf 3309875) (lf 3309875))) (node (node (lf 84628054252200188107210772) (lf 7527109338470707314718) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1548473) (lf 88520752922646) (lf 1548473) (lf 1548473)) (node (lf 778321) (lf 91268994777102) (lf 778321) (lf 778321)) (node (lf 3244397) (lf 135254023749682) (lf 3244397) (lf 3244397)))) (node (node (node (lf 40133315338247) (lf 5829873772398985314328) (lf 40133315338247) (lf 40133315338247)) (node (lf 98967590600836) (lf 8043618181331607306286) (lf 98967590600836) (lf 98967590600836)) (node (lf 14966972615) (lf 891789701160206344) (lf 14966972615) (lf 14966972615)) (node (lf 139654890217658) (lf 909808493555761172) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 7527046286980775231620) (lf 9297978751853001097240) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11363716799950764785684) (lf 9298113878533520130106) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1540282755513507862) (lf 108860778512392) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 3490065) (lf 135253219000342) (lf 3490065) (lf 3490065))) (node (node (lf 117108257235091) (lf 8043618171436002656284) (lf 117108257235091) (lf 117108257235091)) (node (lf 8389107757) (lf 91270270779404) (lf 8389107757) (lf 8389107757)) (node (lf 1126021967399051466) (lf 945847190608822284) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3473729) (lf 16510140466) (lf 3473729) (lf 3473729))) (node (node (lf 50029859676187) (lf 8855355976573503766558) (lf 50029859676187) (lf 50029859676187)) (node (lf 1459212463588810756) (lf 141301337702426) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 2105561) (lf 1125991175838187534) (lf 2105561) (lf 2105561)) (node (lf 3506553) (lf 135253486813252) (lf 3506553) (lf 3506553)))) (node (node (node (lf 110512261243017) (lf 7822131139562495524888) (lf 110512261243017) (lf 110512261243017)) (node (lf 163830319906826) (lf 7822320306140008218676) (lf 163830319906826) (lf 163830319906826)) (node (lf 14027432137) (lf 639585921125171208) (lf 14027432137) (lf 14027432137)) (node (lf 14093889002893577273406) (lf 135253218983956) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 96216999387275) (lf 9371864807339775852568) (lf 96216999387275) (lf 96216999387275)) (node (lf 1107989974287311014) (lf 9298113888429124780108) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 9076798002144061571270) (lf 945830695786921992) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3162395) (lf 11140481050) (lf 3162395) (lf 3162395))) (node (node (lf 30238650343447) (lf 6420223629252828135454) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228341791) (lf 141298385403918) (lf 4228341791) (lf 4228341791)) (node (lf 16980353243) (lf 1125976880844406796) (lf 16980353243) (lf 16980353243)) (node (lf 3293515) (lf 111061815361610) (lf 3293515) (lf 3293515))) (node (node (lf 85837127663781805736280076) (lf 7379508369780556333096) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 118760746303624) (lf 137450094862458) (lf 118760746303624) (lf 118760746303624)) (node (lf 1639378441399271468) (lf 909835985910054926) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3383707) (lf 115462009356370) (lf 3383707) (lf 3383707)))) (node (node (node (lf 614411) (lf 8043537104443686584344) (lf 614411) (lf 614411)) (node (lf 11879702695) (lf 9298276004821570879540) (lf 11879702695) (lf 11879702695)) (node (lf 119861130461395) (lf 675614714251886600) (lf 119861130461395) (lf 119861130461395)) (node (lf 2105585) (lf 82467935698966) (lf 2105585) (lf 2105585))) (node (node (lf 26939175854089) (lf 6862900449926877265948) (lf 26939175854089) (lf 26939175854089)) (node (lf 16711622839) (lf 9298239996915272777818) (lf 16711622839) (lf 16711622839)) (node (lf 14564384981) (lf 666609712409772044) (lf 14564384981) (lf 14564384981)) (node (lf 3162411) (lf 13288112154) (lf 3162411) (lf 3162411))) (node (node (lf 100615985504407) (lf 6862999530218191224862) (lf 100615985504407) (lf 100615985504407)) (node (lf 17114325167) (lf 141297176690708) (lf 17114325167) (lf 17114325167)) (node (lf 6376054815) (lf 666610813532012558) (lf 6376054815) (lf 6376054815)) (node (lf 3359063) (lf 7248314418) (lf 3359063) (lf 3359063))) (node (node (lf 52231030431771) (lf 7896107275837910876200) (lf 52231030431771) (lf 52231030431771)) (node (lf 119860593516682) (lf 137449758998596) (lf 119860593516682) (lf 119860593516682)) (node (lf 68727329169461) (lf 135249460625422) (lf 68727329169461) (lf 68727329169461)) (node (lf 7526983229984559317008) (lf 115456506429522) (lf 7526983229984559317008) (lf 7526983229984559317008))))) (node (node (node (node (lf 9463472261) (lf 8043618164838932889616) (lf 9463472261) (lf 9463472261)) (node (lf 1319071) (lf 8855274919476792344620) (lf 1319071) (lf 1319071)) (node (lf 1695823) (lf 17247928428) (lf 1695823) (lf 1695823)) (node (lf 2056315) (lf 1125981278890573844) (lf 2056315) (lf 2056315))) (node (node (lf 112710479093899) (lf 6862999526919656341528) (lf 112710479093899) (lf 112710479093899)) (node (lf 11879653521) (lf 7896107285733515526202) (lf 11879653521) (lf 11879653521)) (node (lf 120960776315090) (lf 91268592795656) (lf 120960776315090) (lf 120960776315090)) (node (lf 3326217) (lf 135249996955670) (lf 3326217) (lf 3326217))) (node (node (lf 29139004497941) (lf 6862972507520915324956) (lf 29139004497941) (lf 29139004497941)) (node (lf 137451705696443) (lf 141300532838408) (lf 137451705696443) (lf 137451705696443)) (node (lf 67626072629275) (lf 76970377560076) (lf 67626072629275) (lf 67626072629275)) (node (lf 3424565) (lf 135254023749658) (lf 3424565) (lf 3424565))) (node (node (lf 119307280507029) (lf 8043618172535514284062) (lf 119307280507029) (lf 119307280507029)) (node (lf 1515697) (lf 141297311383574) (lf 1515697) (lf 1515697)) (node (lf 1056857) (lf 909805195020681230) (lf 1056857) (lf 1056857)) (node (lf 3457393) (lf 137447141638194) (lf 3457393) (lf 3457393)))) (node (node (node (lf 22541129293829) (lf 7526974227183351070744) (lf 22541129293829) (lf 22541129293829)) (node (lf 12215238823) (lf 7822320302841473335342) (lf 12215238823) (lf 12215238823)) (node (lf 1712209) (lf 630578722407284744) (lf 1712209) (lf 1712209)) (node (lf 2072701) (lf 1125981278890770452) (lf 2072701) (lf 2072701))) (node (node (lf 17043571204103) (lf 7600896311467144855576) (lf 17043571204103) (lf 17043571204103)) (node (lf 103366442524820) (lf 9150566947541339553850) (lf 103366442524820) (lf 103366442524820)) (node (lf 135804250415303) (lf 135249057579016) (lf 135804250415303) (lf 135804250415303)) (node (lf 3293461) (lf 909809595886157846) (lf 3293461) (lf 3293461))) (node (node (lf 117108525703317) (lf 9371783744745506291740) (lf 117108525703317) (lf 117108525703317)) (node (lf 12685107357) (lf 108862456823820) (lf 12685107357) (lf 12685107357)) (node (lf 6241869909) (lf 1125991175703969804) (lf 6241869909) (lf 6241869909)) (node (lf 3178821) (lf 115459861659716) (lf 3178821) (lf 3178821))) (node (node (lf 10404368998033204142090) (lf 8043744273325080887326) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 13826064583) (lf 10805477402) (lf 13826064583) (lf 13826064583)) (node (lf 9445732885817342951584) (lf 945833992576712718) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3244411) (lf 1126015363751493700) (lf 3244411) (lf 3244411)))) (node (node (node (lf 900812294652502148) (lf 9150296712871999160344) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 3288702989) (lf 9150503893848021368884) (lf 3288702989) (lf 3288702989)) (node (lf 14027399313) (lf 666607513386516488) (lf 14027399313) (lf 14027399313)) (node (lf 17114816735) (lf 909808496374530068) (lf 17114816735) (lf 17114816735))) (node (node (lf 113810124955787) (lf 9150512885654113337368) (lf 113810124955787) (lf 113810124955787)) (node (lf 3825655849) (lf 9150666036628746534988) (lf 3825655849) (lf 3825655849)) (node (lf 9076798002144061472918) (lf 135249057906696) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3293467) (lf 115459861659674) (lf 3293467) (lf 3293467))) (node (node (lf 47832447000599) (lf 7379454321087469649950) (lf 47832447000599) (lf 47832447000599)) (node (lf 8523341879) (lf 108862456840206) (lf 8523341879) (lf 8523341879)) (node (lf 14832803997) (lf 135253218918412) (lf 14832803997) (lf 14832803997)) (node (lf 3490125) (lf 115459861872722) (lf 3490125) (lf 3490125))) (node (node (lf 121508719730837) (lf 7600878305864728363048) (lf 121508719730837) (lf 121508719730837)) (node (lf 50033081294923) (lf 141300800766002) (lf 50033081294923) (lf 50033081294923)) (node (lf 17047617742) (lf 135253218934798) (lf 17047617742) (lf 17047617742)) (node (lf 7526956208386795044880) (lf 13288505452) (lf 7526956208386795044880) (lf 7526956208386795044880)))) (node (node (node (lf 111060205011083) (lf 6420241640352802766872) (lf 111060205011083) (lf 111060205011083)) (node (lf 855780697969049742) (lf 7822320307239519846454) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 119861130453138) (lf 7748308125674411048968) (lf 119861130453138) (lf 119861130453138)) (node (lf 3219847) (lf 82470620053526) (lf 3219847) (lf 3219847))) (node (node (lf 82209907429036952849072136) (lf 7895918118056491204636) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416524441) (lf 9372063014101892137072) (lf 12416524441) (lf 12416524441)) (node (lf 14564368585) (lf 891794099475218444) (lf 14564368585) (lf 14564368585)) (node (lf 3309867) (lf 7785185306) (lf 3309867) (lf 3309867))) (node (node (lf 118209782145171) (lf 8043591150937750011934) (lf 118209782145171) (lf 118209782145171)) (node (lf 516145) (lf 909815645347594260) (lf 516145) (lf 516145)) (node (lf 14967070935) (lf 7748299121773691174926) (lf 14967070935) (lf 14967070935)) (node (lf 3391835) (lf 111063962566706) (lf 3391835) (lf 3391835))) (node (node (lf 52231030431759) (lf 9371864816135868874792) (lf 52231030431759) (lf 52231030431759)) (node (lf 59928551710789) (lf 13288439841) (lf 59928551710789) (lf 59928551710789)) (node (lf 140204444672215) (lf 675621311321653268) (lf 140204444672215) (lf 140204444672215)) (node (lf 9297870661063897497616) (lf 137455463252076) (lf 9297870661063897497616) (lf 9297870661063897497616)))))))
set_option maxRecDepth 524288 in
private def p29033 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19b424c877121231a443d88616a0fb0a6c14a896d20de0cbc15c871d0d221ccc139838aa0ef0da411f506188da2dde0e187690db71ebc36d4b3ba12e02c22cdc0b9015e115c03d84130b5a0f6a256c1ed02a600f401f80bb002e004c008859b095a0e3c84a8b3b108a091c6984b3b873e0e5c17d82ff165b09b411b44ad8b3607140f68153008200f401f821d002a005c0098031002241f42568b2d108a214411790769363119408c49af88ba17ba256c0110062004c00b8015043a03e401f803d0082166c0a9907d13620e340e281ed095a21445bb82bf038a052427f83d707b616bc228849f0786132c6aa44ad872607140a981a920be138c28185070a1213f40a7895f135e26b44d9854b0cda089c4b68335095926c60e281ed02a602ec4d88b2d108a214459d90770676213c187906119f541de67e811502a213fc1ed85af093d2cb61119090936307140a989b1108a2ddc8308b2d19f62cac67c824507560cec187884ea0c30af459dd071167641dc8309081861e2ce283bc30f1a5d2cee1878b3a96ef051c67e49b1838a054c82f907709c6140c283850909fa25b44d789ad13660cd42a5866d095b076437286e70d221a4c3c48773095a124a2cdc1ed02a6010401e803f01ee087405d8015002e004c01880111362166c07781c5001a02c4057821d017641f45bb8393212221144288395071a426408c8465044e212c198908d10ae152c0ec86e70d261dcc24b85f72102218284cc1c5213142460d4905f212204d4283833112f1416e111905f0b6e0eaa5bbc1c520b60cac848884510a22ddc84cc227212f115c0a884ff07b5424611181a920be04d409b85070a1225e44d689b305d2152c2fa908983b20ae4373871f8f6a1c7a83bc22320ee06a283ec0bb043e4224105459b85b60e3c1cb909506322574195907d108a0be4179884b0b362132847c0a1001d42261b581b921212dde82d829b04d62dda841c4ff044e41fc05c507d86560b6c17d82ff05ea25644ad859b854a0d4c2cd82b2a0ef088c82f85b70a06141c0a7895f06860a6c1d5505ba12a41c419e907c936307140f68153008200f401f80ef0176005400b80310022416c05c80af00f626c41c78397212a0c644ae90832112091c11b82fb108926c60e280ef015e01ec05c81ed02a602ec4d8908520ee425c0dc9091211d425e1c88153210a07b41b58845109e0d9c1b49093847e094283bd085212a41dc0dc908f90a2216c22b85550825421611181a8a0ef4254842839907360e740d48847109e21441a0845710c217bc72385cf10b926c60e281ed02a602ec8339093037241dc848908f0282417c27e847b0b4a16b42838533136142461c980bb041a0dd42d285850b1e417c44a80c511b941de84a909120ed425610f820aa127054c83382bd03da02ec838836b20ee054c848c22f20cd423e0a48851211b13fc83fc45707b50dae1c980bb041a0dac1ba85a50b1e417c45f80c5111141c618c9071041641f642781af1329416e0f68153008200f401f80bb002a00c4135905b20fa0e3c1d08319041625748448247108a257c28381aa92bb257417f884ea0fb416c134826b03da054c01e803f0176005400b8031045641f483f81a91c662114187836b10d5422e1b88375047d42261878e2096ef0c3c5ba8b770755421e374838b0d2e1ce2842c31920e2082c0d4884ea0e3087c111884ea0b709ac0e281ed02a6010401e803f0176005c018801120b6421415d814705fe0bd411e9070a10b054c0e2823320cd420e1c783a10576082c0a3901f05fe156c4af8457082542062b0865293fb21ec0d789fca0ff41f410583ab108a16dc82f507d843e088c422507b8cc2178283cc1c320da0962838c30f1e55416e82d9071071e0e8415d820b028e0bfc4ae505b8632416c1c79067044e41de4af81af108941d61b38318a0e700547215071a0ce089c43581af13d1419e0a39067203d41be4b981af109140ce81986c2a0db1b74835c79d0df941a612e8256a0cf140c82f506587c6403e8078258a0c7156c2545061848a0eaa0d7c2230a0e06ba82fc223035d417637c825aa0b7087c1b5820aa0b30044007505787ca41563a98768a0a7000c0e1862b0dbe1e143e150518f5e1aaa256c4af095a1682827c115001d413632e860ea09719742ef465b8cd215e432d50498cd2196a823c7cb0dc91a1e00181c30dba1a1c3aa83e6a08b1da43dfc7af0f7d1dde3eb87768ec31f5c3b050438dee1e563dd8794a0831be412b503f84ae19ee37b867b0f2a175a2cdc71d0e3e1a4434987330dce0e2c2cd81d88d8f1e7436346818d02001a81ec07720770f9c807825a8e03405436d468f8d1e1c02345c6ff0d13001c3458688a0730f9c8079000a06f07b40e180d30db21aa63de86a8a06b00a400750338f7a1d9a3a9c7af0ea51cfe39f87bb0e1d40c680487648d771eec35d502f80ce071c0e0502d8be617c4815c2ab204611b23b6c7850ed940a63ce876aa04f044c007502588de0ab4811c76d0f0a1c5a810c1c7003204c280fc029029d40762db85b1005212a2350c7bb0d41406e3ce8714a0330f9480bc0070ea640563d78680a02701dc1f25011a0160ed2807c6ff0eaf1e143ab500d87fe0f92805c74f20131eec39f50078cea19c42658606a00b01e408180e8a00701e4007500180e6096a37dc7af0df5) (q (ReplayFast.packedGroup 6 0x217611c82d48eb722ac4508383117515960a980bb00621594383c38f21291b0e11e827e8cff1a4c3d941d383a618c62d086e50f961e222b2c21f02a6417c2d2820c895b2b4452b8a7f0cda41f21b6c53f06d9125e84381d089271f2c38144098a7a15642af885b10ae0db62b584928417087407b803f007a01040f684ad041602ec0a9838f212a0db4422830110be005417c884b05e62134336838312ba0e5c18c438386a641f21b6c3a1072e0b6c0a98015002e00c417d82ff060623c44af895912ce141c0d5813f12c617d42778253065e25541bd89610a8e425a129c66d0572424438e420b895a07b4020803d007e03dc07c821d002a005c009803112da082c41b884510a20884383838d07220e54129836d03ca157c2b1856510ae214c4308227108e0cdc1c1436d84a61c1c1ca8391071a07b401e80310026005c00a821d01f203dc01f8041095a25b4105883704422144422814510ae089c423840910a60e0c19b836d10c215940f34383a14a26bc42e436d81de10240088031002e00f40208015043a03e407b803f03da12b44b6820b106e21143838253044e02cc03d81dd028a215c4298547108e054c001800107060ca419b884f037a21841b683690db2218c837867f018a1b0c42a816b0aea124c42d85810c6214da204c1ed007a00c400b8015043a03dc01f8041095a25b41058011106e1c1c1c682530272088484c437b8442158c05681e684a71c1c1c681ed007a00c40098017002a087407c80f7007e0104256896d041620dc110884b04a6079429e85590abe158c2b2885b0812215a129c0310026005c00a821d01f203dc01f803d008207b4256896d041621440a987071096429c83780c510aa11441ca8391071a20dc11080ef00220dec423832f0bde2174129909d03ce157c2b18857214a214a1bdc707071a07b401e80310026005c00a821d01f203dc01f8041095a25b41058837044242ac42b837b03ce14f42ac85630aca216c204c85310c21d6c33585f7215a189432487cd0f9e1a4c34a87730eba125c28d840886f707b401e820b0062005c00a821d01f203dc01f8041095a25b4855885710a2054c38390a720de031442a8451072a20dc11080030002077405688530a8e1d6c8568307215e218c1bd8669058205a4361867f0db206fc2b7849310b213e42c385be8927139423385a1092642c63c487718f961dc2857c451072a0d441b9858d109a16fc83e85050cda217a856c3510006000442781bd06ce0db436c884d10c619fc16e86690d860e2c0b5873909ca15d43c7c6970f1e1682853c369214e213a3adc5470e0e0d4410580310026005c00a821d01f203dc01f803d008207b4256896d02a6000c0008383064e213c0de836d06d21b64431906f0cfe0314361816b09ca15d42d087870f121a6c34887d50eb6195c204851f0d0d42ae383838d03da00f40188017002a087407b803f008212b44b6820b106e0884008855f0276079c04e800ea14f0d441b78377109a218c724c66920f91c1e0f6803d0062004c00b8015043a03e407b803f008212b44b6820b106e08844228707068a39240f285630aca089c4298861108e0cdc8534e4983da00f40188013002e005410e80f901ee00fc02084ad12da082c41b8707068a088442280bb002204e40a28857044e211c38283ab0542217472490a510a642662b1909903cd42962a385d12149426604f800ea0e3169421e4e49806200f40208153007e211441b8345044e211c19490708e0b19cc33a867710c2217c42e8549066e17c427785cf0932099c3b987b50e091c1e0188013002e005410e80f901ee00fc01e804103da12b44b6820b10a2211441b884b21321c1c855832506920d344238861214e42a442985630952215c2fb8e48a15708840f283ab0ac6159414d885310c2211c19990a68e0f07b401e80310026005c00a821d01f203dc01f8041095a25b4105884b10a220dc383832506920d344238861214e214c22b83db2153138c28284ff10be215c17485f50a92425a853c54d0ba64296133840d0e121d7e3c8875e8e0f087407b803d03da12b40188013002e005401f804112da082c4259099106e0884428884502a603bc00883ab05360a8414a884710ba41bc197866f018a2154129909d03ce14f42af85630aca215c42988610bee174c133864d0e0e1e843e7509d8442077484e42538cde0cbc00180010ad216344318363214a05a4361867f0db2094c0de50a585ba428e1c5904921431cc484fc7d70fa94276228884b0b7e138c28284ff10be053442b82e9001a04542fa9097016614fc42d83e90a65426600a80030002199c33886730cea218c430885f066617cc17482b90e3a1a44399838b06b20d7c0de81690db226ce3de86c2935b199c33886730cea218c430885f06c626a619982e906d717cc84d420b8062005c00a821d01ee00fc01e804103da12b44b681530176087c105820d06e20dd41bc836b06a2163c4d689b30cd241f44d4822f10ca0314438507d864e0b74152838b21320aca4dac7cb0e3926ce44d80c511c526b644380c5115926a644280c5114525b60a980bb044606a482f84e30b4a16b42db85030a0e1424106895f135a26cc47c866d027a25e42fa82e920fa425c2a38549135226d41a683ab03ce0d44056896d065e426e15c838b21331c743e58732a12f) (ReplayFast.packedGroup 6 0x1b1429e88df0cda0e0c45f833f075619cc1b588e08d8b0ddc1b488e31c9222fa341c8a307b2159645381650cb6227214dc0c102a60874464888508a20a6c27185ad09f2141427f8893112e224433682e90bea0db484b88950a8e22341f484128537114406081fb03f2087429e88970cda0ba41ec889302ca221c2b2829b0ce622641b5c33306d50a6e110829b0b7d15962ac855f112a0db4448429b85d219b42c0858d112a226c193888912da0a6c42e887e864f0ba43368326881300440188017002a03e407b803f007a010410681d1062e082c10e884b081209bc14a90a70cb621342b288bb10bd15960e88221041a00f407b821d002a000c000866d05d20e0c2b2884f01a60cfc35583ab0d0619cc362886102d60ccc2f984e904a5196e14a823904a11596174866d04420e0c427833f075619c4339886310c20d7c19985650cb514f633a861c8813212c1108153043a03bc464906f0a7a10242d690a910c20d340f24409909626b4228822107b22164204861d10be19b4396440987b22164425884d0c3a217c3368383109e102419f87078442079229ec84b135a0884383885f05d214f427185a50b5a13fc854885710c217d41a681e7212e42741bdc54706f6214a29ec221109626b4383885f0cda11441ec88590a7a1cb639684090b7d1cb6174866d0ad216042c6885b10c60d8c486896d109e0c9e19386270e5925b6110833f06ce0eaa486c36305d219b414d884710bb0cbc85143d988a20f6229ec84b044226b4383885f0cda0ba4228885909d2217442b85f5212e0db429e89af10b5217622882210abe16fc41cc58d095b183478043178442054c10e81a920be06bc09e813f0266138c2d285ad0a1213f418b80c103f220e414a897310ba243425682dd05d22a0242ec36f10b912b6486896d095a19b45698165150125ce19f836920b512b683e84ad064e2a042fa909a92db29e40b28a9e921b29240b28a58907308744b98a3f148228d452285f505d219b484b836d0a8e290c51d86c387d2125e23d8532862f07144b641d1841a082c020803d007e03dc10e80150026074416d8317092e21b44af891105f60c0c0fc89d71a5627ea24bc2db05f20bfc18088a110a220f484188cc862f07441cf838f05b60834105803d007e03dc10e80bb002a004c18b890d108a20e406081f90186219443889d1092e0cc443382f10d85274633485dd10f9243616d80bb05f60bd4181890d073e0e3c3614957872e0e3c18c490d843a255c06081f913a2243469589d292af23c44ac896712b6255c198866d06b6125a18bc1d10416005418b8cf6a10707e4695c3310cda125a424c0c50186212267bc2471c190c5e0e882ff05e60be41cf838f041603bc05d8013006200440a38151001a42340588cf703a7091c13f41d1841a082c0a98041007a00fc07c821d002a004c01881d1062e21b44af891120be07ec27185030a1227d44fd854b0cda074a18bc1d1041a082c0a9803d007e03bc00a8017002600c400881af108a0304061886510e20c5c7084a3d86d20eaa18bc153035e211468f8153035e0c5c228836f10d2059443a84f907b30eec1ec4317947a003418b80ae947b054c0d784510292003c03d83170172156c209431785260c5a4d7c5810b7d2326464888e935715fc2df48cb8cee26ba2f7c6770bdd232606280c320dd22ee33a87078a0a18720e8c8bb041a082c020803d01ee08740778015002e004c00881d1001a232442880c1111628f40068707119625561bb836906de2552465c295062d232646588c907220744006820b01de004c0188011135634ac4408cf7847e346a447c8550182223a465c20b002a005c4658e1096771ccc1c548cb8416005c0098d1f002222ec0e880ef001a00c459d48c98026005c105801101de0744006870705360c5e5d68d1f1756232a0e8c8bb041a082c020803d01ee087400a801303a20d441c6839511922144060888b06ee0da41b783169193082c00a80171c2223240e888bb041603bc00b80130062004467b90831a3d34ae69582d11a35420e228814909fe0e541c983d3044e02e42ad84370b7d33de45d8011119207441058017002600c468f814909fe0e541c980ef044e02e422b855b0b7e0f4c24f88d1898a0f0a464c8bb0416005400b801119ed220613d82508b37059445641d1917608341058041007a087400a8017002600442cd8851107a03040fc81fb0186222c4648cf711020cd40e886e30d361f542ee904911a133de0a38e108b3722ec10580ef002a005c00980310022166c70880ef0292420c5998b35057a0eac1228d1a910f213406088868b37051c5b78b7119ee166c14d88cb84d60eaa45dc20b02a6005c00980310022088c0d4905f0a06232c00688ba919703bc4654a7f87d2106251ecd1f1357089c0574973935603140618972935726ac0608a3c919708ac38348bb845e053a383c0af1a3d08360a980bb0e0e0832396c6570acb42841c5420d8aca087c0a9803d007e02ec53f83750e5a2194062820d10e1220611388808e5b29fc1ba837100620e44849420d8b1e083218bc83d11a222ec45586690656074437186e50d361a44396873307160b0c18b861f0c4e188c46588cf0aae19424aac95511a12b4610f820c94ff054c05d909491df19a433688ee92c70c4415649618d321e4a4aac6690eb5))) (q (q (ReplayFast.packedGroup 6 0x24a21b6c01f001d0dae011800e83fb19dc33a8671152a2a640fe85c715050d7e19b8266865f17c460f428f802e0ed2106c07b001d07f60fe80310b7616dc1ed41fd8b7616dc1ed86710cee2a5433a8a990b92279c3398a9b0cce0a3c02b80551172205410d844d03fa2a1c2e6820d0102040435b86970f4617aa106c6710cee2a543398a9b0b9a16c41d4839d168a022c10641fd8ce219dc54a8675153217244f38055102a015c45c832f051e16ec2d8841d0ce219dc54a844d0cea2a6427a821b0b620ea41ce808102021acc35a86930d2a1b3c39b878d0336066408d81fd03ca24ba0fec1530ce619c454d86670b520ea41ca8551067216841c581fd041e264a197c2ed05de279c02b88b8851f0a3c14889e700aa2052193c3330c990c5e3e587c885b71e143a3429b8d321b52106c1e7125d082e03883e283f711bc0e9c0070ed61e7434241d183da267a0d5c4cd078506a628c846c827319c42c685be81f315640f340f78c620762020c6710bc100fe1ca85a9042100f6020803d007e03dc07c821d002a005c0188011041608340e8813905b60e8c0d481ab108a21b406081f903f6030c432887113a211440e9887306be138c2d684f90a0a21d443c816506da21a443b82f110ce17d484b854710de0fa420a80ad046d074e22883a30442157c27f85bf06d616342c3887710fa21d40b2886905ee0bc443c8867064e21ac1cb9074835702ec0d5839f071e074a0d5c2f303522124443888f035603040b2888b1126094e27c83d8835706a418082f9072e0b6c428884b10be06ac42b84ef0bea094c197884706f6425a0d5c849111e11441798301074608842af84ff0b7e0f6441c41a9843a0bec17f82f5060606a40fd80c30356275c4ee89fb0cda0e0c4ab89e883570c0c17a82ff05f60e8c16d822102a6141c0d5813f053611441b5831707b2276c5038a03140a19b427785f50a7e12b218bc16513c627544f089e50a7e13bc2fa9096853728044ec89df0cda0e0c4ab89ea83530c0c17a82ff05f625644ad89670cda0e0c4ab895c827307441068153008200f401f80f701f208740778015002e00c4008829b0352211443680c103f207ec061886510e20c5c09c86670ce619d44fe88790aca1b144394565828a2dea09cc345044227442b2887306be16942d684f910ea05941b6886910ee0dbc09c83ab0526088424b81e707da0fa4059431782a6219c18b86670ce619d44fe89a910f10c5e433886d0442054c4e8831710e60d7c27184f90a0a21d443c816505d217d4434909706de152443d834d075609dc16a435f90e611441b583d910ee0db443a431790da13fc43684510442157c2df858710ea0594434836f062e0eac1498236862f0d2411b41a98442054c10e81a920be06bc09e813f0266138c2d285ad0a1213f44af89d713ea27ec4fb80c30bea19b4174836d13e6425c4fc85470d8627c214dc1d1041a010401e803f01ee03e410e80bb002a005c01883170536214406081f9111608bc14a8221114225541af83ab0cce19cc33a88cf135223321afc955052a0cfc1a688cf0cd61d6c1a8c23904fd0a6e00880310026005c00a80f901ee00fc01e8041041a074418b82210416054c14d834506a20d7c2d285ad0b6e13e428284ff0b360a54341459b8182054c10e88c91126225c448866d06da217444a435f818607ec0fc821d06be166c33386730cea187432b83d911be238446c86c589de1b1232bc65b0cea21fa30ec14516e1166e14a834504420eac1bb83690c3a23bc2cd83d911c622fc46f856511b213bc32b88dd0ab215fc2df8457110a234a2cdc34504420a541d5837706d20dbc30e88ef0b3611441b585650e0a23a447588c311ca239c27786568e0b0594457836d11650d7e0fd80c102a6087446483d91126159444884e506be199c33986751132225c362c5f10a9212b62d090b109310d7e228836b112a0db4336861d112d0d461a28221043a1c1414a865b06a216dc27c850507560ddc25643518cb60d4442a83d90d890d4632d884d06a2199c33886730cea218c430885f0af20d7c17190490faa1a6c398838b066e1cb21a8c295068a08841d5835106ee0da4431884f0af2222430e885f0aca215c27788530cae216c2ac89aa8caf19a429f86270b42216432b4889868a088414a83ab06ee196c30e84ac90a715e4334845710a622162a388818b42412442cd09f0f0d1c1610e88c90e0a16942d684f90a0a13fc42c885f10ae19b41b6885b10bb04e400783ed092d04e61a2822102720792382c45107b2216429e885f0cda159442b836d10b60dac382872d844e211a2b2c34504421592362c53d10fe0f6442c853d10be19b4228834504420dac42d836d10ae15962af8409828a07921b5c2210e590a6e0188017002a03e407b803f007a010410681d1062e082c10e840903f207ec061829b06d6138c2db84f90a0a13fc2b2865b052a088436288b111d2239416e866d0bea0e0c12988c3064a28f2362c2950442059445a86c50d0722041d5459b91b6196c2cd436b852a1a0c1b584510a7a0f6432d822110ba22c4474866d0706230c19f836910fe0eaa42ec165116a1b1442e887f8ce218345e2485d84420eac1bb8369117222a419388b30e5b15644d746c585d219b4192834d071622dc39985f30d221c7415c436b852a088432d88ad05ba) (ReplayFast.packedGroup 6 0x2bfc01f8a750be6027404f8a2f05da02920fec78b040500fe01f84090b7616dc1ed80310ce219dc01f8a090cea2bfc09a88ed05de13d410d83a3073a0afc08d819b0da208cc34a8a2f0dea0a1c121403f8ce219dc01f89cb05aa19d457f813511da0bbc27a821b0ce62c0433386c50236089c517833703fa054c089819703061b3c11c8693148e1cd41b08283071507f611382d5049219c433b8a2f0ce62c0433a8aff0b7616dc2d883a3072a0f6c1bd8ad50be212b457983c1077e127c0fe84cb05b11b161d1839d057d0dee33986710cee2c045178337007e272c16a867515fe04d447682ef09ea086c33385bb0b6e0f6c56a84ad077e07f411c8a4706c20a0c1c587350d261ecc30b41fd8ce619c433b8b01066e00fc4e582d50cea2bfc09a88ed05de13d410d866703fa08fc0ab835d06f620cc14480450d370e2c0cc87350d331ed4367437b8b760ea41d380dd021d00fe01f837b004e003a34bc735071500fe1d48079007d0dee2d483a9072a083c338867706f50b56338867705aa009c34b800f06f704d41bd88ec8d2f19dc33883a9074e0e5403c869704fe00fc52389cb018220cc04d8099014a0d7c5ea437b8ce619c433b8b010cea2bfc2db85b107520e8c1ce8113022e0afc25181e514ea2bcc1bd85f3170d0b5609a8b910ce219dc47686770ce216a41d483a3072a083c16a89cb02ae07f234bc07916ad0cbe38187cb0d61080e2a685a083ff086c0cd810102e31b3c3da86b2826f1a5c3ba4135826a05c419786770ce2003c1018079026e254c36a86730ce219dc580867515fe17c42f98af3028229d20b8c1530cee19c43398b010cea2bfc333817103fe05d40b981171396254c57a81fd0c1a13a4171835d178a30645f281b7036a40b430b87b9058e1a643954203865e04d40a980810cee19c41d4839d072a003c03c807b026e00fc4a989cb0d8a1c940fe817b15ea15dc36986730ce219dc58083390aa20864333839d072a075c37186e90d361a5c37687d1040619241ab861f0e5b0c7c56447258ce619c433b8b010672154410c86670b6216a41ae872503ae1b8c374869b0d2e1bb43e882030c9215c430f853715f11c963388677073a0e5436947058fae1c9236ac6710cee0ea401f89cb073a0e545e086d3836a0c6456446c58ce219dc3398b010cea2bfc1d1839d0be60afc53a432f8b6e0ea41d18025003e06c209ac3a707460e741ca813520b507fe2d883a9073a04cc0f241378ce619c433b8b010cea2bfc2d883a9073a027c04e81e5014a28bc09f85d3065e2bca09ac01f010207fc00783a9074616dc0d6811b0ce619c433b8b010cea2bfc33385b10b520e5408a8137026a04cc1078af314ea254c4e585490be20ccc583865717821ba40db869715f21f4429a861f0c9107fe1d483a30b6e06b408d86730ce219dc580867515fe16a41ca80790426272c0ff8953027e027c04e8af3014a28bc2f882ed8ba6307a0ffc217010219cc3388677160219d457f8667073a154419c86570dca1a4439986c5145e07fc50482ed050e0e2c1ae835703fa41d456441ff8ce219d433b8aff00ae014456a8833051207fa362c6730ce219dc5808551042e020432b86e50d221ac403c8031074e0e5404c80a1106602942248101050a0a345238a09049209fa0ffc6770ce219cc58085510896199c27882190f1216842bb8af50e661ac419c85b70746040407e8031008a07fc476838b20be0b8c0bd81fc8d8701ec20946b98f221b4a35ac07d001d1a0e0bd905e8caf0ce40ec43278be60c9a256c4ad17d918c62d080fd0b961e3230ec59b0f0d172e34a86b48b371f5c376458d88d6408c15444ad87922c7a1afc6770ce619c41af84ad1601159626c8606895b1744519435f8cee19c41af44098cee19d43388aff1412172c56a435f8b9a174c51741f98d321ae2052c6710cea2b9433b8ae1014a17244ff41458ce219dc2f040a58ce219d4572867715c202942e38ace814b051404086710ce62b9c33b8ae1014a00c402a882b043a0a4422681010d621a4438181f914c6089c51485cf06bd07e633880a500ae235c02a882b0cea2b943398ae70be607e2052c145004e19c433a8ae50ce62b9c2d883a9073a02942f985f114c62b6411384090b760ea41d380b9016e01e408740a5828a009c04086750ce22b943398ae70b7616dc1d483a7074612b4415810f00f202944a280b70aa20ce41138a6305d207a408d811f0b1907a610c9088814b0514338867315ce19dc57080a503d112b6338867315ce19dc57084ad044e07a2256c6770ce22b842268291043a0514040867515ca19cc57386670b6e0ea41d18a6306660ba40fc88d70362046c15c871d0d221ac439980fd071602ec33883a9007e26e40f98bc083f319c42d883a9073a07e408d811f0ac907e633a867115ca13d4174867315ce0ccc33b8ae1089a0a4410e81450102199c2d483a9072a0ae438e86910d621b3439980fd032e0e2c05d815303f2084c4dc4145874e0e7413681450ce219dc570867315ce07a651485cf183d0516338867515ca19dc57085c7159e17244ff859b105619cc57385b107520e742f985f114c62b64113822d145212b44a2814503d1166e2dd83a9074e0154088458d8362235a2b2c1e5128914fe34a879e895b071412e85cf011202e45a243d98f421d321bdc1250242)) (q (ReplayFast.packedGroup 6 0x402446d49519d06121c746494589fa135a49fc453077d24be1e4828e92531d4c1f2490d803a223c3d749098a1611b2476c43b11d923be013900291db0efc46585e291d70ecc1e283c1115f12ac45748e984ca024a473c46b11cb0f14471c4ab0781224e44987588eeb1dd411f48e1861e1f5246fc3b9090211f246ec017005a1a0246dc3ff07711f5e34088ad0ea61f5a46cc73f0555235e15680b9a0361a1205ac0b9001202d2469c47d08f612e429648cf8c7a18d41a08652919b0d1c329471584b21c5415548c98a1611f445fc4811173223c1dc48b7822a127423e48b58dfe0b6c3ab88b3876a1f5e3eb83e28a5b149c29685be916340241da48af88d61da43b2875320120f8c3eb83b2915b223c1da48a9805a005434248a787ce228e82a846c913b11ac01581d2913700ac6c34899891611aa356c6ad0dfd225e3538748912b0f0c1e0841f078a40441f148938d1e095a3b1d02908d5109621287630f112246010805e911f4024003488d80321a22444c2410479221e1e48c88910b092411b487f80561a3243ec16d0d8e1a1243dc02b0d1121e63448717055121de17982d890eb0ac4154487388b6043a438c509029921be13b8245047521ae3c5870e90d309243dd4867802a1a22147c3ff051d2196078809290c7114c15085ee8f5f0ffc24487ae90bf0b0411f485d8956216620f83c290ab146c1df83c1083e12ac1f390550f01214e1ff884d8a361e0482a9012909709f403f4849883e1d4c1f34847805a1a22422c27d047520e621d83be90670d2c329458d89160ac42c6482b80ee146c3c0830f0ed2409437d82c104b609bc11f47d7878a107c1df47a789121e9a3e5c02b01e2004c34086a301251e1603b87848f7b0c3c40a47bb84de08ea3dac48708d517a62f482610ba91c2e13a870b0cf11ebe00e83b88f53099420185d68f4f00743d0c46b20620ee23cec5f705551e5e20183e28f23178c2f385d48f0b146c18783e7055a1c643ac47818a3611ba39ec025029d0cce2aa853481ef086407b41e9866207a20d1c02103450276199809c8d8b151c36246d38cd61b4a193c66d064d195e10c865683af08640eb41d5843207520ecc21903b1196633486588c2f19b430b46478cd6191a080c21d020103f610e80fc8337086c0cd41978436065a0ccc21b0331192633586488c9719ac32545eb8cde17aa375c73d0dd51cbe3c887808d1b1cbc34647198e5e1c62370c72f0dc11b0639786c08d4f1cbc353469f8e5e1a7a36fc7850dbd1b263c286c88d7f1e1435f46a58f0a1a923b1c7a10ec51d763d0875c8e171e8438547798f6a1de23b9c7b50ee51d2e3da874a8e531ed4394477f8f961dfa3bec7d70ef91e4e3ce87a88dbb1e7436e46bd8f3a1af23c6c7af0f2d1a8e3d786a28d3b1ef434e478b8f761e9a2d0c7930b411e263c685a08f0f1e2c2d047398f12168239bc7870b410e2e39c838a8cf31cdc1c540078cf2001a346c68d000d19f633e80068403085c1004205842e081207fc21d01fd081e10b82068dcb088437243d7844a0f5a36ac2250da91a4e11186928c9b0ccc32643a9843a0ea207cc22101f10446112811082170894085410f844a043a086c2250219078e11081e283cf08840f34213843e084a107c21f041d06c611181b0835b088c0d646538ce6194a30dc6750c35186633a86188423087c10846658ce21992328c6730ca1193e339864e8547089415146cf84461b3a379c7b50de52056156871504b11cee1c585a112c21cea398c731071520161c5873d0e751f5615687c984b61c5683587148f8310ec1e147b380f2040c059479f8206039a230c06d08c11dd616082ac8acb182416985648d0b1a1400346ad8f0a1ab23b5c98f0186204a3adc6730ce214c431a474d8f3a1f023a3c5b10b5214da39ac0750a3e0f9a399c07720711cb6316904508dd1cae311862120751c9631386250d211c7633980a515561884552470387fe2eb2380c07720c91bd650c86ed922a022c40246e9818603144ba46ab95ba2b6c2e78a2288c307b401780d3000e405435543d7853a04320d1c1a302990a8e23082a3021d0f561ea85b507ad1b9600f802103c51b8e22b85550b7d1b5622f810c8da70ce432541518b361b2a0a5c1510016052a367c17b05ea1a4a362c3ad088e103230ec5a10c3a081a35bc39b0732116c05381108c9b19ac2a485f70c991a56003870103790fc603d83f08d2713f40d646918ce619c41ce839506322b3431b82ec895b1e8c204c7910d6d0ea6148844d01f90dee266818486bf1f4419bc7910dd10b5616a8951127e06ec48442d585aa269c0db8ac285db0bb418a830f17d10bb65e4831117510b560dc81b5138d0ad6189902484070c5412c41358cee19c42ef403f8cee19c42d883a9073a00fc09a81e712a50796010800e826b00fc2dd85b1083a029401f83a7073a079409a8b4483cb00fc33b8671074e0e74048826d145d04d6136835e813b17cc17482b8807f19cc3388677160219d457f803f14ea17cc09a88ed05de13d404086670c2e1ec434886e503ca02744a941e58436154408f8656813b19c433a867715fe04d447682ef09ea199c3398b01007e29d42f983950c2e1ec434887c90e3a0ccc01385b107520e740f2811b056a0274007813b17822bcc2a486490c3e0c4c396409d8ce619c433b8b010cea) (ReplayFast.packedGroup 6 0x2cd636087489663008c5848b1f85ea08f2584c0590daa28ea583c3db07812c061bc859104212bfe44282f10e49037614b80dd02192bee08a814895f3177c57bc5e515eb0a642f74af3877e0f0c371c57f0dc52b9e20083b495cb162c4f04ae38a32229a570c51b11460e723a0c741076d2b7e360813095bb1a9c3cd4adb87920ed256cc6e10eb1280613e823e88370af45004417883616bc20b48858046221256ac6090c1e2b4e27d853c8d3f1a7c3a447298e521a5a567c2ff03052b3628c8acc8dc713e43714acd87ce2b0e82a846e95571d0c3a9820a83030dc40c0858b04252a962c785910bc92a7e24783b695370eec21e4a9996222a5611282230046092402c4a8395060ee2543c06f0d192a0e818846c9503162c5684a7989ee29d62c383aa94db197430348638bc21794431823a94c714c41fa49f787fe27da52cc3490e0d292603e83f485ef0bdc29e4a338b9e28ca523c4fb0c35291608b84cf08f52906180853c83af06e43128551062e411c325826503ad28d617485f30c2d28ce14585ea941716245054a2f81d628962c5818106e2083a505c3730c0a1992504c509060606c2502c509035928060ed8025028d27ae26a83c29353142429e49718a620fd4006847c8aab15542ad847c853b02dc058829d021d25b62d681dd093a053c0a482fb20bd234e03d841107e51ece01786a91366034c42e816e8eeb0b2c11e403f807e26a23adc03f11a514b601f852c8dc700fc37145bf807e25b21d5c03f0b7d0c8e01f83aa86430c841c6832282eb05d43494747911e0eda020c04113891cae0db893c8e4b092411e471d84ca27c2381c4870f411aae2be83650e7519de50c8917036a25ba33ac8f312e206e44b5467388e214ca338c0c30182224a333c10300b517362e685cf141518563ad8a6c8bd309bc3ba45bb87ce107c51983c28b6f1efc37d82590ba618aa2d8c31504b50e9e16d83b68653135416b4041958206d44a7403f807e01043388673065218dc60a8c13074e19dc2ef843b16ca19d430482c10bc209bc0378bdf0b530c443ea43a7808200fc5fd4329807e19dc33885df00820ca4020803f141219c433b85df0b7616a405d843d074e304a194cb6508762fea052c4cd08fd00fe02085bb0b62104c33886770bbe107c2f0826f145e01043a380a5065200fc2db903d0a3e2ef22dbc315177900fe02086710cee177c20f85e104de28bc19487470cea19cc01f872b0b6e2bec2e08af68b6f010428f8702865328d461240a580ee19c433b85df083e17841378a2f0cea199c44989f7014a09743a787590f2a1a3c12d832906b21c746128b09184e17a4355856f0cb21f6c40286150b6e2b7a38ec3070e4a1c723a3c0410e8d1d6e2e78a0e8e3b19cc0528add0c461c72355c6770ce61aaa348c01f0f6516de33a867315c6173c51245658a3611b21d3c6710ce618dc18386350a16010433a86070c12401c25582c1181640945ef43a38ea60e7603a83e6872b121c1db42eda01e404a020ca01008219dc33885e1140a302433a86710b6e16a42b240d180de034215ac51d056905163c685d4807f00fc2e68690826b01f4076404185da04d452283ed008229040138145140a0e7411586750ce20e8c1ca800f047a11d44f5439d8b620e7405b904f0e0d0bb609a8a450a16010420f8a410eb60e741ca8a47063e051413782ed074e0e7413685bb017604342d881e714c629245de8a591669298e1d3839d04da2e7c5988a5984ca1bd2524c06d005e40da523c135086a10bc5b04a45808204d420f8a410eb619d433885b70b520fd4006847f085e051426f826f0c120bb41608a59148d010609a841f14821d6c33b86750ce2291430482c105da2924020826f14b11ab635680d294b301bc52c87d517292966037825b0df21aa401780d303da1f545d44a49948a291e33a86710c120b0409a8435028a2d4c13780730faa2d6a522ca01148216a409a83e90b6e16c426f847f08ee04542544987933a261c0af884e948701b44564a41826a290426684cf1811290608b847f07da003c80e847a947f01140ff4a3d84fa27ca42ac07510a928ee011824900bd28d660a83ff17f11c0e3818bb2946712ac2374a2f8ce619c431a86370a160c1c81e4a29876a402437b489380ee224c1f14a09873a0e5418f4a07876a402c4fb4a058cee19c41d3839504fe10d42ef4a038d16096a500c6770ce210bc2ef474d8e9a1bf24ffc48708d127f6472846893f705f4107472b80ee1caa4fcc75707c927de03b83e290cb019443247cb80ca1f2a4fac069102927ce124823a93e301a412b49eb8c0e0b624f4c1e303ce0d140a644978b5a169428184fd092d279e2a9853693cb083c10881130d69278e1a4826c93c30dd410849df80ae0bfc0d849dd89fe13dc1de49db84de217a4ecc36f05b10cb61968649062e2cea4ebc6fb11b927561ff83b907ca1204285847c93a71a2c12c49d1847a272e13782c10fa9271e016886693733e141878f0a935b043c05948cd868e26b446649af805e1f5a4d6c8b7057d26ae34286dd037d26a61a182930755264e681848f1ad1263e01587d692e718f431b85571199259e5db8bb50755258613d907a92bb1a2c12b495b890e17f24acc4590bdd255e2438e2c92ab100c1ff8d3091d70ffc24388af91d61d0c3a983e3083e22bc1e14953800e)))) (q (q (q (ReplayFast.packedGroup 6 0x19160fc81b5043e16e43228a41138519160fc81b5043e0854287832b1792270440287d3073616cc32981f9065606d4020821f04422f544e286d30c9217cc2e7897f044e19d228bc1c70201143e10f866f096b2f244e043098102107205ec043051a02f40cd41f9844203ec4a68221074a16f42f785c1129503ee2dc83a10a7901062d583930c3e010433281f90c0217fc07d8315043e088c2d9839b0c3e19441128215044216f41d2899f103e2b0449b88c5157229ec3358551067213ac2bb82e106ba17bc55e8291089a1cea07dc61f0b660e6c328821f042a088c287851d0a2e0c241c0872b0cd603ec0db87a3130e267427587870ef212d207dc66b043e088c0c48225042a088447b87e5125624d40ab82e106ba13ac25a8b9d0ef61ddc322829b0e621cdc07d81988613087c11087a483f301042d9839b0c3e194410f822103f20c243d2c1bb037218944834309844a08843f583090f4a1e8c0db87e5089a111449c85d912611e961c084f505de16cc1cd861f0ca21cac33585170a1e089410a82210b7a0e943c787b70bde185c321873b0f4a06dc3f2829112711e96112821f0fe60a444d043098b660e6c30f86510e560e043d283088fd7087c11089a3036e24ea395c21f04421caa3d2c22504421e8c0db83610fca247c22685db12711e8e112821f0fe6113422289a10bb226621c0c21f0442088c41d81b7109d0c261bf837d0702145c287821f042a08842de83a509ea1e3c3db87a30bde185c32085eb134206dc49c41f98c3e16cc1cd8651044a087c10a85bd074a088c2f787eb0612267c40f8ac1118a2afc55e866b06720bbc27a8291089a1e940fc829b100a07cc0f7830d8752071c0cb4309844a087c10a8309061a2f140da89c3138a1fec5f289c08fd7089410a8221044624dc4a7894d0fd6210c4a58309061a2f9633582ef09ea0a4422688050f4b1ee43d286170c8217aa5eac1b50aa227125e2c21f0442088c42d81b5108501062d9839b0c3e1944112821f044216f41d282d500822f1440f8bd505222f7a5eac221126e16cc1cd861f0ca22b0419c821f133e15f41b28669042a2f548514bdf8bde2af25eac223118a16e417782e7157e2ef45284bc98b7a0e942f7467981fe172c33c46238e0a0b1a020c21f0442189c3118040978b087c11086210e571cac4d24ad38cba1824569904c9783142c1fb4b71877e0f0c1e284ab16e10e8e1d18768960f2d245834bbd85fa14f25d9c06d0d192dde039868c96c70b4c5004b49878211441e14b3f800207b40b446ad8d5a096a53ccba90a3a2dda4ffc3f5089e0fda4a9c07712a50bb6034826508060bb24bcc6850d7a406c09881b90555257e3898769055611b4157892d8902053a490c5910cc92446227855508fe29e423e48f9891211b2455c4cb0785228600f9002911711b4822862a911316f42d9841310fb0894110802701610ca61d0821f0726088c0c18329030921b62438b6513fd2146112821f01cd20f621a80ea9003089410f87f58862039a3f3c225043e088400587e68e830c7c112821f0442018c037874100e601a459980270fcf02c43eec3e901cd1d060398b508d3b1a7403a807116a11a765b1806d17611a5e01280b0874f17bc2f1437b843e088c08b837a863f01dc0398bb0806b009c01a40bd8d321a5a030c39b07260c7a01cc3390c9100d6112821f044200d401c87f511f202f44af8bbd023e08b44bc4039806a002c0048225043e088c1d38155165e060c0308b370d3a2cac0108b0b005600e459488010472039234ec00b006a0e9c0aa8b2f0442089403087e71672088c10f818305821a74156871705b62cf40088121076d01860058223043e00d41d38155165e060c0048225017e00cc5948b0b01ca2ecc03043a7874e1a763a0883c874f2ef401a8b3d0022089411087dd0fce1a740908b39054e0e9c38b47dd8fba2cda41ec91112411f763ee8a9516151f765de80350022244434e87dd178a1c5a3eecb39054f047c15340bd844a088c120804300c22c2a01ac225043e088411187dd107a214459b869d125a22ac445823900c221b4585803516920b4c59780bd09560f0459f40bd802202f443e4741836a2cca34ecb370016087c11182c103062cbc3a088890d391d0610f822302c2056c428469d8016088c10f82c103062cbc5e08b37167a00441248029045a2c2c595818f008e228434e812b0e812f1634480bd817a2ca40048225043e039c03b8b3f08622d025e0c21f0446257c0ab886c977b00a4595492d8012089410f892c976f133c16b492d84de03040728b289243008c5854911844a088411187e7107a010c4888921125a2ece11c8b36925b088c110883d043e23e40058183125a055c59749218442087c47c82250fce0024072892101822ca25d6c3c91635037622a80dc85f30be4178823c80771afc16d8689025e00ec1db46738aa615fc3394ba98a3a11ba5cfc05900be117c1eb4b2d873e0e5c1788b2c89c3017c02c84f908be0eaa0b8c2ef09ea06640b880fe89bb13842d284dc8cb70bcc32d4b9585de185a5c8c4ff09ee0f02468c5390a6e16044684b878c1e182425f853c96f709a4135832296e311ac5b2d031076d2d8603c827901ca0dc411f4b5b80fa10c41f9493f919624fc2f74b57877e0f0c27c83da96a710d41f9461989f618625a2c2cf047d) (ReplayFast.packedGroup 6 0x6b2142c4550219010622680fd095a010213ac53b0b4614e2102c277047d07fe169823e83f30a4c13f41f78a0214f20fac21b05ce2cea0f9c29506de0d420e6c4d5078106ee27a82ef0d35064e1d0839b057d05c603d83f481f7197431e40f5886a0fda020c2910bd500ce0b88041178e16cc1cd8651006601045dd8225177e19044128311174d010e30282d8806701045dd803300862ec405e807b166610145d540bd87f20fd2021cbbb07fe2eaa019c22100822eec11285bd0b6600cc12e82651666009c05a86c3015d00ce020821f017a08942de85b30066010c5d884190ce207345a84043808203ec58983a50736010c1368bab0066028405e80f516a220045d740f5802e03d207dc041152a2e92042c5b90b7a088c40083d10ccd010e1108041017a03ec59980690326010c12c89150dfe02140ca8b51017e1a220c9c0fb1666064c0cac07d086a21420c9c221123602140348b51018202fc34589f081f7089410f822100f602bc0088baf0fea2d4407ac0c100de02fc4ae40f387a600d2021c0bd0ae20d5c1ee804117762ccc034804316a20814377877f01e640fc03e8225043e03ea079c5430c4a148a021c041166601a405e8bbb0182095c37b87950086175a019c041044202f45dd8b05042a0e6c1d2822303e62ccc1368069122e220c5118a19010a15142b88357065600cc5d881930c3e29242918b510f061dfc07980f50dd6201439c819503a9064e1cd85b30ca22f1c3128a2680672c1410a8671040a1bbc378859b208e172c0ea8033088a06ec39b825703261bdc07f879505221752019c3e311261d3c3ac82850f2a1a342ea8033089a03fa0f9c87d00f201ec5a88671176107c61e48b1283df2b0c1f241cd80f2214420f80fb112502f60e680bd008219745e141cd8c7a02f60208bc7177602f43208bbe817b087c0208bc70b660e6c32881cd017a2c144e289a50a8a189c19589cf03de0c2c10f82250ffe0a4411188610b7208541c5833703aa047c4c28bbd0b8227320f7c223043e218417082ef13221e8c4e641bb84de089410f841f037507361d285bd043e16cc1cd81cd0ca201045e385ef1342270431289c8839b07342de83a50bde07ba0ddc0eb037507be2d9839b043e194c4e441cf80f221420e6c63f0c7503ee13780e4817b088410f80bd01f6241a0ddc0c516a103ee2d9839b0ca502f610f8221120223dc02080438c7e189431d8bc6808316e41d08225043e0854110839b0b66088c02080bd008606ec0dc88370fc62f24481866f089a03ec0e682d50c7a0d643288659120e427c2a1873709ea14f448241cd817a010c0dd81b9039a03ec1108225043e1f8c5e48903089a19bc02085b9074208541cd85b3039e19743288c23120e150c2e787870cea19fc29e89050b9228d4478822711e9073e110821f0b720e8430d85c112090736110821f044620dc27584f511fe0df448240fb808602f40dd81b9043e08842b782d50ad623fc1be89051792170448140438b7a0e942f7821f008602f407d87eb032f17044d04171873616cc329863a8087089411080bd036e1f945e48939089a087c0b882d50cd2010c2b88381008216e41d08215073616cc32c87d90c7a194439585430f1e13d429e87ea82e3088405e81b70b7a0e940b885ef127105c60218221017a06dc1c080410b720e8410f822302e2065c3f587a306fa24ac0c481571746197430d4197844a08840db87e5123e030422682910cde15c41c0821509ea065c3c7870d04e905c602180bd044a08840db87e5089a19bc2b88381042a177449880c3032e05c43f587a306fa24ac49a815709d618720b8c4f502e1065e110839b0b66150c329893c82e3089411087e5089a19bc10a84248087089411080bd036e1f941c08041043e0dfc1b281f303de0d841ae82d5123e24ac2ed87a312721fac22681710086243c11c8bd70cba1dea05ec0bd0b7a0e945ef8223017a231407d8abf09ea0bbc0fc8221126e089440f821f133e0854148844d039e065c1988335039207345288a1d03fe010c11389ec839f088c4628225103e087c4cf81f303de0d841ae8171146e29ec01880430cb627b20cbc1f1089a0a4439d838b0396073c20486b9075207b40cb41f1852207dc0fa81f10716102435c830c83f302f42de83a50cde2f7a05ec041044a087c10a8221178a07e40da832b0ff602f42ca859f09d613d44df89c3051a0df416a850f05d612d440242eb8b72087c1758a4112c9143e3ed865886fb16e41d083558bfe186a146c21f04420d4c1ac898d0f460b5205ec21f03f206d411287fb06562f14020821504420df44b28043051a0bac28782d506aa2704337844d017a0d4c4c687a30b92270a05ec2eb051a010c1c580bd0812145a1aac225043e1fec10a85d90bb626ec0758975088a1ba41aa8b030cf1143e5e282eb044a087c0da87fb051a010c19582150cd20d6405e88050716071c3ed84090202165c32c437d843e07e40da82250ff62f14020821504420e6c2d9850f0c8a0df417082ef131a270c5e489c1089a1e8c16a87a50c0626fc2ba86590fb21e3c3298bd48f4b16e41d0861a8f4716e41d087798c02186a322c1f9036a087c110864506aa0d4c1ac8975131a0b5411c85db13821de43bdc3a107260b5a3bcc21f0c0217044e1464583f206d4112821f0ff6191425ac2910969)) (q (ReplayFast.packedGroup 6 0x9940f44601801a1f0413e8a010876289407645d9805e2eca0cbc41f086614e4568826f10c608fc2ec865d0c020c840cb89a28a1b002c006827d086a218c41b80ed0b2227920f4c2c30a1a07a25adc02f150d12fe25f83c0913f22b447281fa8b3f12fc44f443196b610c42cf50238a1639fa80ecf75022a38ca80acaa5041d403e7c581151c6d403603a851b2019401e7c783ff1de61ba603a86e89fd73a4c08b8f749d373a6c08b8f929e3b007424788b89d9b0ffc5f24ec59d2e044c71b4dff9dde045c73a4ba39746045c08a8dfe9d7f085c3c74ebb85821c9205cc2b1017139fe32e863d0c6a0d04329831920ea16b41c7853d0dd539f682589870bda232a736c2b10ddd3926724811702263912724cea5022a380270ace15022e044c7144e159d1204546fe4e099df6045c73b4e059c1a045476f4dfb8ca618da6c1c6990335188e31187c69b033afc08b8fea9ad33b1c08a8e0a9a570b740f44d0b9e3a045c7404d078622096a67bcf1d022a386a613cf11022e39ea4f8c07313e130960b281c297d3349c64786911b452e565f481151729308e611811502263aea611ce5b022e381260fce15022a3c4260ccebf0226397a60ace15022639ea609c073061e274a605cc0b022a044c7624c0b9cca045c7044c099cba04547f44bfb9e36045470c4bf99fee045c7664bed9e36045c73f4be9972a045c6fd4be580ea146c82b8bdf890e15925ebc40517ab408459a83b8978b0ac41554bc384ca09625d1ce99022638e244bc89701292e5670b81131cf92cc6202806711712cb6033868c96130c3c524486990d21c72582c6bb0e1d2c0e1588a0e95ef01bc53d4af595ea006c00c8e4695eb354400e8d04959f2b3c00d80191c992b3e6ab801d1a152b0e13e8862957f101403388ac957312242438e6c8e5f1cbc3e84a838912121c6834a7b801a22e4346890987f21dbc48483f494f3019c3444a7580ca22b252cc1c30dbe1c5a528c30f017121961588864949f09bc4f98f30931b10d4006898d07ed29264f9824913a11df63be8520917f0fe445f4a4184de107c230424f849e221415e8322946f1bfc38b8a238bd2096a50ecf03061e3df250cc11b13610bce11f82f304752816332886293ff0c4c53c49c3938638f2127c24f057608da099c0b1026601621d3c27d10de10d433883a693e30c3c12c49ed823604624e5c23d139608ea0b6c2c1031a05b2170c16b02de0b840cd49df9c32044c73f49cf9c76044c74d49cd9d9a044c73649c9890e252a4e1c1131d3926661f485350b06266443149bf82c240924ddc2d3047902b6005800d016602c41a480ac93530ac4097428d92da169c2d283d10206002c146499d891e3fda1d4c51b00ea15d2146c3a9051a017249dc93b00b1266657a85de931b00344c64145828a1d0a4c6c10312da1614073469f852e0c8a023c02d031e0f2416a869f008d25b6006896c930f197457b904a92ff121c2448e5492ef0974348497585aa00b444746ad85b61ab24b6c103200a039c4b2c375041d253e244894a929b10d44a5c00d07ee0fcc28583f9150524a64948742815b1c1c056855902e124ee84281ad0a0e017249cc4f7094124de2c089e6926b043c05a493185b61db4473c8e7076d24ae26683c0884f01ec20783ab084e0fca490c3ff0fad21ce1fb83f30afe0cca216c42d081d02be0578873016d247e00685c892370bec27e905e922f088411280ae882307140e04343868a0d0c2088399068a0d0c08780ae922313dc254456f842e15ba487c6410c55241e32e8972920b077405b4903861e1c645bb8167055923fe285847510b321641ce40b981720aaa47bcddd090e376247ac1db064623c6168827b047d23a66df84871b8523161a09074882302dc22d80ae86cf0d9c191440f881e104243bc23f10ee08ea301ca590165173e2e78602913f0f3c1e0486b89722e4423d4865861e0aaa430c3f713fe29d2428c2c9159e08f2427d07520ee0c6241bc27b047e0dcc2f2481f8b5e16d425448018cba18d23fac24d04791fae3a483b68fcf293c4bb8159113d1f962c28ad08fb736141878d828f4b0bd40d6478388f61e0c23f47a3844608840a347838aa612a23bfc30f20011dee2ab864e8e570b54628470d83ba127a378c86b0bf91bbe28d830f20551bae32e86088dd3146c1f246d38c16182427e858909b11b0e169865d209a08f430484c314811ab605e83b88bd719742f546ab879a0efa34dc5530ab60fd233cc6750ede1e0233ac0750d1919c603d8429081e0fca333c4bd08f5196e2988a6312220fda253c5530755129625385ad0949195e6de83ff1b8117ae03d85eb07e919462ee860e8c8b09bc2f2441188220eaa313c53500651896189851d2055180e6bf848f1bdd17ae20888ce877b13f41de45cf890e12246c040bd8a1602f22e4c42f07e6167e57983f68b2b10bc5b8457583a611b22b7c6690d5514ee1248b088377086c0dd453980de1ab2042c0230109148e1248b3083af0cac0eb4517804a25b2287c06911d101061488040896b0bcc59644ad801a1f9a20cc11303c90f4e00988648753007c33340398aa200e21c0c4f51729029608b80a486fb154436943598aa2195a1a8c07d10010cde1bc8920866b14145204331860626a2186c30314090c2e28389de85d70fe41f942d5802e0f241db428d85fe) (ReplayFast.packedGroup 6 0x300c07b8483090a3d3441584af12061d641ce9013088210921d1c51b074623e22f5c43b1b45056e097815b055103de19983bb005e01c42f58d2302361a34340876f206e1b6c2438483090a3074790851b03da1e040e1889f037e12bc19580f69a4701c455c83fb8d1a40da07bc40107f603da484c4d1086e0f0a2f5c3bb066601c401786810db63e0c784851b03da0c3c0e143338776054c1998fcf1fde121c2f580030036005c6b28ccf1fe224242168de492133e347f88f1303da0c3c830850b0a3a39fc7f945eb87760ccc7f784871f9e2dc42f5843b1bc917ae1dd83331fde121c7e790651e250cce4658333002e006c00183bb02a63f7c6ae8cc5090e17ac4c68dda8bd73e0c7f08f0903da0c3c830850b0a3a17ac7f14333921211940a9833292130eec7ef89c91a460eec7ef8487005e24247845007855e0714233814b031a05aa691c4351bb524363d68833876e1ebe2e285fa877720cc244801d07760ffc3d787430ea61ba403b88af20aa3b6a1ddc90d0776348c6de88331efe122400e9044921b2434419802f003a3e862449038921b0eec4198d23005e3dfc038890c912f019c44b4d23919620cc7d0801d1392348c1dd84351b753e864658d231066122400e894d1bb9348e816883297bb099444bc01d080a071c44b83b89487101403288b893fb05141dc49b1869618da419c3bb20b6290c41989fd1362348c7668dbd0c023cba4d8c9b10776416c4198a4313fa252c7768f9120ca006c00b8d4519562f7479788e9801627cc4378249207520ce1dd905b148611942438f8f1de60ffc41988e90f8212ac426483387763bcc82d8f8f00ea401c3aa86dd0a360ffc521846503da1e7c0e1801b060e0c546a48fa310663e82832c5d9206d27f67c78ef307670ffc28d86e90e9e1d54804902913fa0eca4d8c1531361416e4658a42a0af00342184f2987fe22ba691ceed18a70ffc6294be58b9238da4a5c48707fe252a521c3bb1dd63e1476684871c6a3dfc1dd8a431b7614347964a43877600bc484801b002e350c6548f2d17b6002c12489f310de08f413d824f16f60b2c7c3490980da00342ec8909117110b63e0843b09a225b2213c42d0a5e14a421349ed805e290a1ddc46502a627b41dd83ff17ca348c5f283bb07fe119403b88af090e415c00d80171a523244771807707ba292418383111e5220cc793505787fe1e7c6d286011dc5241e1658b7b120d411621d8b709cb312ac3e04be587760ffc72c807517ca1ba43a9830f11ba3d3c5248cc69cb30eec03b8e591e16121c76d90550036005c8228d20a0ab0ffc45c8975005e322451e8d9c9cb30eec4bf8e571c4a2df403b90550036005c67f8c67049227cc524823d06de0c1c18882cb16f63964483c907110941561ff88b912ea00bc6338a3d1af5413e0b2899e945f1f0421d827d140221145178055077d348e03a851b0dd21d5436e90290f0212ac1e1841f184b0c3c612878498a701dc4574c398c02369257bc1c302ca0ab24d7c6dd0385253e13787b2929701c445748b18dd221543a783c511611e7e03889ae877711940a989ed077516fe16088e08777252c00b801b000616fc4a7848707761e7a419ce7f0cba18dc2ab88330a66169c209479f9e92003476e830f1a6a326c7ad8af720c207ac0f68dad08761e7a57bc50b0a3a39fc7ae49618f661c421ddc86f15ee24fc4378153001600341dd86011a460c3c4e58a49048e08ac6298b21187202bc0f681db20c20c8c28e896119a9348e437800b17623c5c691904f19150eee7308c690b3e0924524823d06220b2c3d28e630a7a28ec82583bb14d9413e12489f3207708f413d82cb16f6093a57bce4f1ab233045849044929716fc4a7848712962dc421d903715ee36b42ec8edc95ef2d6c6cf8073061e25d4512ca4918a5252e7828f4900e60c3c4ba8a49198110b61fb842d07e916fe2df88cb801a10bc2e4903f077e0e4c1d28351119609fc2f145bf8b7e253c243894b0006006c00b8a249067002c00688330ca60d3405b4a259db634cc0a9830f19323d444c689991b5607b483049998a1614742f58f52929716fc4a78487129610d481d8a248b7f11940a98af70002000c00d8017023216fc69088d3961230da2dfc94f090e411443786710bde1434232800d0b7e0fdc1f985df11a6266432e8b09199116fe8208153083e10cc56885bea0832c2462845bf90de002c00681ed20820c3c4e58539048e08ac13780af047e04ec2df899aa08321bc0058a9513e609bc13d80d3049e1aa412e9040a08b21bc0058baf191209244f9823d04f6093c5bd82cb1e192bde4a78487129610d45128af700e60c3c4ba8a4918a128965128d9c817b02f41dc503b95ee36aa4a7c94f1fa240ec00e848916e210ec6f3802f207140ee4a78fd11eb23c541878073149218046688de7002e07a24a7d03b003a253c217903b003a253c81684351bb940ee232815320760cce006842f0b920fdc1f983c3077e0e942d585b90666232c82584da88630d44218503f801a10bc2e485bd152a2d5a81dcf4f1caa3c2c03989b91492331c00b81e90a1a377281cca87206f1dbc3a488e6a063122400e893082bf04bc0af846aa05b122400e8a2495ef00bc0368a7a944b00bc57b40bd817a11b20f4c1ed005e0c3c03986890d021a5437f87170db627c415682ab0386))) (q (q (ReplayFast.packedGroup 6 0x740568077015e0ffc44a84cb074e1092216c4b505b110963008dc4874f02b403b801d11d224840cb815b187201dc1878601074d056e00e848f11b61d24360815a874f292462c41bf803a123c15888d911b5065e00e80ad00ee1e7c017840107fe1a14340867d0dba41440cb8ef11a8e07b40df4197803a24344a740ad815e04540568197074e23d471243a7822a054c1d3903f084a35ea1d3c1151c9e18046be4197803a02b40a98197074e36ac7a78f4d1e5a3d2476d848f056201cc4ba8bd71932263469943a7885a054c1d384251b750e9e0a983a7084a37721d3c153074e10946ce43a78562054c03983a7005a1094820442d9e0a3f4407b8f7e832f02b40578197119600740a98edd1e5e3d5c7ac8dad00e6123c158897517ae326c69a842d1eb5065e81f819689a301cc4ba42eb857e08da0cbc1971fde3c4c07b8f8c832f007408a8153032e3bb47c780731b7a123c4ba8cab049208f41e78bdd1a89065e0cb86011bcd065e07b86011b3d03de158848f003a0c3c068c2ab0e2e1c3c16d878b106502b6037802f017602bc08a8153001a03dc0568e251c26393c71a81ed061e292463383c9002e395c456819705d502b607b80af09a203440568f4f03223cb2068c02f00de007434286dd1fbe3c247c1848f03da0c3c1588979038502b6017806f003a1a048288a870e92045400689771f0a123c45c8a4305aa0fe46a18ca907e602b44f9841f01de09bc0684977803a06444868f0a89a33f440c88f7e81ef02bc08a800d09a203dc5b985c91c4d03de81f806f005e02ec08a80f70016003460f8c09201e07b41878a4918d239841e48017099622b455f869516920fe468081c50539134626888cb1e5e06447ac44d1a07e13424a7c1911e4113462688eed03223c52268c02f003a2a1c3a4806f0cfa07b42688249121a32ac7c7848f05a924360f6802f00de0a9e34286c70d121c5c37f830f04b61a54137823f05820a9c0b448f59aea415c713415b8e32056a1d3c48f003a1a1434687930e9220ca057c0f702a60e9c4868077015e3d847af83ff11d2327447a801d091e1dfc099841f07860efc27c83cd1dbe147c7b2890795f2261c2c484da91eb03dc1d3890d015e01dc7af88e9193a0ffc0a98f311c0a0c3c4838daf1ebe10ec3e083bf09f20f3457c858912da136c69b88f505d9241e0f682b311ea3d8a159c077056523d6285851f1cfe3d92057c0f7015e23d42868dec91eb01dc47480af01ee23d42868dbe91eb01dc2868c5514920c3c6d048e9802e00b4490424fa08617520dfc4d1045606fa057c02f00ee03dc4a780af1f2606445fd81ed061e29244e58cd70456005c46e879f20a21b6c20081bf1acd02be017807701ee054c00589210036007400b80af1dde2f8471c8cad03da09244f98a4f09a209ec13b86f920d2093a057c0bb00ee002c00688e9061e046452489cb1646336c61d8245048e08ac47a80ae91d3241c5da8d25191a23a478f490780ee340c5c08c6b049227cc524823d04f60c1c1888e6b120e39a24a7c02f00ee03dc7fb8f951242007400b8cf719b207b4187824913e61344137905c9253147c4cf490d874e03dc48688cb1ea924361d380f7121a01bc494490d81ee2434494d03f0a1a378a0c8c01d091e0ac45ad8190921b00bc05d80f700160034465886f1f163fa478881ed061e29244e58ccd0456005c1e48695157e07140578d6291db07b418785388a1b21bc13e88ec874f03dc7a58f8101ee0e9c7e680771fae0ffc4a7850d005e00b44868dd88a1b22b41e48928874f03dc286806f00d237641d38d5a8a1b03dc7c0850d129f005c494ccc31492227e1878f068a1b03dc7ec889f1bb21434728848f12ea243651e8cc2913f03dc01786810db63f6c01780bb1f02054c0068f0703da0c3c0e18197178106fe1fc806d001600340df485988022f523bfc9f72016236a0dfc0b3016e03bc0e280cf07be06fa21cc4cb0f810f3e005810316c210e411c805d00b20f3c3d244398206003480280e50872083a373c4c512d9195e265904c8bd709bc06644d1847a08ec160894e891b09bc3bf4425801a09f421a886307ee20dc0768583041d0ff621783c2878f134421c83c287770f1c24683b6873b0f1442a43338b16039a195c5570a650b8613785e28567404c56c81c283b3296415641918e922432099c929077103de2328153023217ac21280f7002e007400d800300020ccc1ee83bb115e0fe41fe81910266146c241846d0d1e1da43a9839d083e0f0c25581d91a8e32bc32b896d09a23e720ecc1d90c0234e464f897713e107664158db08267002c0068d27191e368c5f48103045604ca0c8c8590a3607b423690610ece1da43b289b30db61d4c3c581bf073a0cac0ec841f0dce0f0c34c871f09560b840b5819109ea0c3c7cd82b30bf52166232815302322eec6938c8f1e4623a477045eb884a03dc00183330776121c1d88f210a36404c426875509561b741e1841f1f36146c612442581ee005c00e801b077630046ae8e53198a3f844748f4c81ef21642128b71083e03dc19983bb15c217ac5b8415b8562056a42cc3330776121c7ef8f9b1e42120c481882b1ecd120e28d8482895f146c03a868d09071dbc3ac878109562162212c33307763e0c784851b084a11b43b78f4d120620aa212c33307763c2428d8f8317fe) (ReplayFast.packedGroup 6 0x409c7074197826202b40218e748263010c05680b71746270c005800d0262409c71d8b751d9a2f92098c0ad008602dc4e78043015a02dc5d189c31d9a010c05680b7001a2e4c2e48ec4816f010c05b8ef1016e007402180ad1d3612245b8841f0b2a0e8c7c640b7803a010c056800d016e37fc5d384891de62dc42e4843b1dda252c6cc40b78262122405b801d16e210bc244801d16e21b9c08d8043086e10ec6de806d07f600ac7978cab13e627840c88f90826302dc08b801d008604c47c5807507fe225426a8f968263010c5f0891e816f02dc02180ad1bfe122400e8b71083e04c43bf8e7a8263010c05685951bfd02de50c801d008602b474e848f11963a5c03a83ff11b6225409987430a3e1d4c05b8ecb07c6107c7648e7d077d02de2658e9e808704c4006800b204e02b402180b7172a277c70d84871196314c60a4131808602b405b89df172a3a0424381310006232c7948c14826302b402180b7172a3a042438b8d13be00345b8841f0efe172473d40d18cda06ea05bc0b701a20ac481887ab003a122407b871910ea0aac2fd80ad12b61b04098812f05de0d4c0cb83110c460df20cbc0b7091200745b8841f0efe02dc81887ab0912034415885fb0c2203dc38c8875058200745b88043032e075c2178f1683af1354305419781a202dc81887ab01ee1c6443a8489003a0b045b880ad0562256c32084890bf618442178ec30dd63b02068c0b7091200740218f2101a22dc420f877e81a3232c78a40b7803a010c0568bed1a16123c15888cb184e0ffc05781bf11b60d4c3a187490e8a1d4c3c686c10f2604c409785fb0bfa170417782c70baa1c9c0eb901280870ecc068819700ea02b4005800d0086006c146851b17be1da436d86fb0ea602dc81383e7083e0f0c4f584ab105638ba05bc51b00ea002c006830f084a404c4f881c107f209740e280b71a1d0a36021801701a202b4005800d051a065c06880ad00ea0c3c5248e1480870ecc0cb80750086146c5ef84870ed221245b8404381a2065c03a80ad18160ffc44a88b51c2a0c3c12d89cb04de091c11f886302fe0dcc0214425861e146c41584ab0786107c3c289db0e650ece0688197015a27341ff8425076622c4374848500361d5436e901b20521e0425583c3083e146c03a830f0f0a070469582aa884b002c006842481a30074187842d091e0ac4068442d8f3e02b42168bf88f3f065c00e848916e2107c1d147018562123c00e807507fe06fc46d81330e9206e456f442d803a065c03a83ff112a10b408b84d51ff61b9e24483b2885b065c00e807507fe225408d80ad0232132c7684197919610b40cb80ad0016003475e90271cb91b4616487f4885b065c056801d00e60c3c0e586e7091203dc8188b710d821c643d5842f0da1072e00e848f05620aac38b870f0d7e0b6c01d878b204204bc09883b7077217ec0e584f3088e10b2373c197015a2fe22cac01d09121652368c489003a3fbc158895b0bf61894097813105560bbc27a81b906fa23e43e687650d32402416a8198885b0bbc0cc840b0eba1b42212cd69204e045c7334197919602b42128003003a005c1878197149231a40898c7c884b02b42128c2300e60c3c60c8487206e1a3c38c825b055a09bc160823f032d10961e780f70e3221941e7848900e63d641fd830f14921434668802b1bcd0f3e0568d81091e0ac418782ab0e2e1c3c38982db0f161bec1dc85fd0ba627c21d3c30f14450a361469027022e31aa146cc7f022a31720c8c2d309aa06440e641979c4e044c7434191847a0c2c0c440f7803a122481b40b392c20ab2057c01d091e21d439f88da815b02bc08a80ad00ee03dc0598e251c2638d41878e5307fe2924633815b802e1092059c0f7015a01dc05781150166386471d8e2b061e29247378c6d0996237400b89750ea6120441940b381ee02b403b80af022a002c1ff80b31c1a3884187819107820f0c20f83e30e021d5412e901b1c5e0aac15682af0582056c11b4191899638ba059c19700360644056807711d203dc1ee80af022a02cc5b78c5f14920c4470f8e1d0996167c73f8b490a5902ce08a800b001a0c3c52489cb185608ac1228c710c02132c5a48b07021e16b420980b2832f0644056807711d20ffc07b80af022a1e7c03b8601188a2c246b94191815a01dc47483ff01ee02bc08a81531c1e318c12489f3047a09bc1608191003633ec1e78d7703da1ecc37c87512002095c2d888ff060e097471f863b110a2bfc466419193e6092411e836f01ee02b403b80af022a054c005879f112a35dc26583cf0859056e19a860a81ef03dc0ad8f4f051a3d320adc0f7003a02b403b80af02a6056c7b38ee11e66064424782b11b6225d442c8c9f1a7210ec37387c082b703dc00e80ad00ee02bc1ff8921112a132c7b5815b1e6d03de0cb83a71f063f7c07b8f08874f065c00e80ad00ee0ffc14689b91f0a0e9c6638425879200b445643a780ee2922146c01d015a01dc057811502a6123c4a9877f005e00b40ad841f1dd636ec654828d17ba350a0cbc197074e10943008df2906723fc23b43cf822a09241e7823c884b10941d38197003a02b403b848f01ee25d46478a2f1b4510961d38197003a02b403b80af022a054c0058f9b1b82123c4ba8caf049227cc11e8279079e351c25a840105b2132c44a43a7832e)) (q (ReplayFast.packedGroup 6 0xc84232827502a6058c6f5807302c22424568416382ce0c84232827502a60f1c13c820f02c601cc0b0416391620f3c01883bf16ae11740df41618a3a0c4c0b0899f02c6059446b416782ce3d6c12a830f00da00bc342901b055a0b04312850b0d5a3d742ec87ad0cba1bac31a8f590c2218fc24385f884ab09546d682b58cba10ec4c685de84ab3d746d680731cb205820f4c16703d205c47e941e982ce07a412a806d005e1a1480d86ad02e2054c2328fd5061e1894156850b0582197431e86350c1e18241a084fb0632136413d85870bc909560b381e902e2375c039830f04fa28044f982c1198222cc15641e982e23d240b3c30f0a3601d40b386790d021fd434241678a3601d40f481c30db61c4c3b482ad02ce1e020f4c163137d05c60f4817104aa176407b9037090e11847384255886201cc6fb84870d2905c612a80bb00da00bc187817112b625fa12ac1e90076377c35a80231fca121c2688cc883d30ad412a83f50bb203dc81b8487061e07a44ad8ab88d8700a45c243f580e610c41fa807b061e1a542438cf51be61014132815b102a3aec62c4695861e40dc3d086e10e321a341fc828d0a1610bc1f743f58076119400780290b9e40dc1fa868c891b1a3c4f84461861e256a12ac073129a1234232830f02e2122424388f712b639520b8c68520360c3c15682c10d021bec346876f056a22e4236846b07f2142c0b2817107de1a5420f823f04de118412a809119d9123601d8465005e123403d8ced1bb623dc20287a0808f122402343f5861e1e841fc83f50a1611b483086c3137d253615a827902a61d9603e827d086a4054076448d805a003c0118c50856b123415a84311b6a1764187876f129a12244ad8e2e891b0ad414c843112f2121c4a687690eca1dbc80485d9077236dc6d88073061e123215ac03b1e9a3d3c2438073061e1e844ba83f9080a326469988a1056a05c214cc4310531256e017806d0d0a406c363848103da256a14cc42f0cba412c2f2829904fe0e3c1b78b86931b179414c893e856b36ac285862482c3147415a816103f525e67b686ad1b6525de18782ab0e261bec4f84961884a33424adc6250d2a401c1554953884a2ddc3d78ff4929f09bc16088e0920701ec2e448e180ea238205ec76f0e9202f23d0c3b90f42240c3a4494d885e11ac25583c29297019c14688f4923f01ec81a443180fa10c23b1c4870ec524363b688a6825b086410d812c91ff13dc305427985a209e411f48f580362cb2101c07304051b0e3b4876f0db61b0c5bb48e98a3a3f52197c32f04cd239e14f810e91b740cc23548d984de16c2466c45f07b522d6017887b80e21a221d3c87b074d22ce423871682c305844ff48b199aa28bc6f548a780e60e9a39fc73f10e91ece0f687b290bb146c187878510ba4092451c06919dd225634680f691172c140974847802e211a42cc1ed0385212638c828c90671a241d346e98a36228c37443a78e2e1bfc1d347f58db6406c57b47af890e40da3cfc401115d1e3624388e68eff01dc18888d68e671464188903c896f1ddc25b4727862240aa1cec39d0c4f121c5b28bde863b0e4c2d9839b063a189a380c51b1eb90fee24483fb0a32107c45346e7822602ba2d8c0730b610b1e3a48759058d1b0e0b181c28b8301b401781ed0b821a12356c51d06261896036802f03da26bc3424623803629e22e0c6c702dd16562128cb0891b14742db4485802e25d2023c01d008d10b65ad80f68397121c0e543fb803a12245b843cf887637aa1d9c01b14850df600d8b3085fb147c1f242ef82560aaa163c3ff00ea22ca146c1c302c20ab201fc2f9007d06fe21d827d0bc5065e17e8a4683231764744413180562eca071c48d047d02be0c881ff01c627ac2c789e0815b0ffc03a88948087135426581188077010c01d81310226394c021803b0262044c71a8e1300e60c3c0568017032d02b601d81310226010c71a8e13061e01cc05680af1caa3b34727897f139229ec21a8d7b0056065e7128a4918cd04c605680431d6602b40218e951cf20c3c0398197002e04c20cbc0ad008600ec0578e791d6a3b3475784871d2a0c3c0398a7b139210d46c4802b026304c474240af815e044c08b8e50815f3ac408a8e028077010c01d8f09015a010c01d828d091200741638eeb1e160ac40578f05032e0c447878edb0d863c32057c3ff037e02bc3d38311058212ac787904d1e190b1e0568043007639e2146ce79022e3c1a01dc03b00863e0c01d8043015a3a5408b8f8109123e147968f870d863e240e5c51d0c820c544454197801a0aac81586ad0e2d00ee01d8197022e010c0568fd7051a0f747ef8073061e072a146c48900863f3c7368fde8077065c1468073022e00ec08d84a5003a122416382ef0562010c1878a4913960aac1ea822f0e1e295c3c587ae85df010c039830f149229ec4a68cc700563772163c489003a010c7a782b117ae34cc187902b13323d4201dc043003a01cc1878fd9091e0ac41558f4b0e2e292401d8cc2851b065c08b801d00860a3403a870107fe3f64244851b02650a36021801d079e3f44244830f056240ac312850b1fa639fc7ea41bb87fe04ca0cbc01d008602b475a848f056201cc18782ab0e2e3a1401d8131949231ea071c9eb0322038c0ff40b789aa1f02021c0430016003405b8131032e) (ReplayFast.packedGroup 6 0x2fc5cb8857080a2e721f1c0bf172e16e4112821f044216cc111814b093e04543d1800901ce107c1f18401086a2e6a1f1c01b017e0ee43a1875317320d445cd806b07c5219e05f8b970442088c240848f02962db242bc0bf172e2cbc03c87e0908322c448b47e1804e02823d6c2250442088c40587e9023e1f823cbca9911a51c062dc82210b66088c0a580250d3b127c08a87a28bdf02fc5a7807117350dee05f8bab16ba18945cb432980d61e5a119c067111903ce04085b90b7a03ca058c2250442007c05840a1844a088448b80a1016102fe11980bf17b508ce05f8bd900760ca41198be2836b0e6c1c985310e0102fe05f837b022e087c11181b503060b4c60341b5817e045c1d0821f0726088c0da81848aeb089c05a41b5976e060a05fc0bf02261a7205fc0bf16fa06d401d8b78836b0ca41198b88824700ac0fd40bf87360e8415f85b30b72128c2f78225043e08841118123175e2efc158848b124e202c452897d023a0e6c1c988d706320d44019885916a2142c05f8574824716cc2dc84a30bde087c1cd839304461eb41588c050246047c0958857036a0c644604123856216cc2dc84a304420e6c1c9822310ce2104091888911ef142c38048898442087c47e82250fd216ac2d9894708da1d04299876f06a21a3405f8b6890cf12245fa47ad87360e8415f85b30b72128c3d6848909162fd23d6c21f0442249c4be81b7036a40aa2f7c5ef17f91a762dc85b3093e08841118029029117be5e88233182d0c762d5831c8b1b303c5bf8f1d17dd089e1cd83930632089c1cd85b300c219746fd4233843e088c37384d50309089e113839b074a08cc2f787ad044d08ce03c826c844f22242f783a10726089c11982d9047d08ce46b837b180d089e608826f17c623dc006869d04ba087c1118257044e2d7c5a7837b030606145b382c1095608cc2c68b4c844f1bfc3ab82db072623dc00680090d3a17bc54a83a1044e0b641198867000200ac5928b1713aa235a119c00d001208ca433c5ef152a235c1bd86890fea2faa113c21f0446060c11e8a99044e00ac3d1886716d923de1d0839302a60b642f7822b047917be1cd83a504da09742de8393111201e40fc85ef0bc6107c5e7839b07260c64019850b063e0f9c3ac868f179627c45d2458d8b1a2da2444c39b074a222413648e996d2123c5a648d78b5616cc29987a080c316ac2d9853700c102ae055908e91a700bc5c748b3855e1e8a458c39b074a0284136488b93ae080a438cb39165e2ccc187862490c3089c02c423384661e8a030c0610065217601d885290b301cc0378b5090a716e411085b30446127c0a440a1814202ac01d800e8feb005c00e8b0e8f5b089410f827d01c91e861cd83930e030c6401945bb8eda1d5c2dd46e58052069c0a646d78a0221c235dc69b03591ab628181888d3f09dc11d82a10bc51a6e27e850308f51a5627d8bbc8d270a7c088468389ee15741d5467980f614da17dc371030e2b4209ec2fb027a06b231ec13f0d2518d631a8f0511d23f3231ac6351fba147c78346358a361464787461186de1a7a2fcc3710b0a156410786e50bf104b636b86bb025905ce0b9800e8bf305f400744d985ea13622ecc07b122e0eac207890486cf0bc41b3452389160ac444588748a2f09ec5a2424f849e095a26ec021033a2e7a26cc4fd0d05135e036885889a3134426b851b0a3a3ee226bcfbf0a3e3ec2268cf031df6146477c446188c23d9476f851f1ea91186230851d0a323b72230c7011dcd0a6634d829887eb0f3c79f8f430916388a1e7c3cf12ae38a21e7c48f09123d821dec03b20ae3cea1a5c4dd09b613e41df412f831e0054097432b898206c40c1429989ee218213cc55309ee15fc1d54255877e135a0e5c06b08020f92066c1ed0199021603d808482e30e7c2914167822a145a0b0c5070779038e16080e2816700ec0b080030022005c0b38171001e0c3c212825503d2400c51281ed0166333c6698961090e072c830902319a902ce12489f3047a09bc16080b284ab059c0b08011007605c400780170036000c0a984650d6a01ec5848c2903da10bc1fe83bf16ae12ac27c85a708ba27fc26d904b188507a6286807e82e305840f481ed02e20954001830f1eb63d647ab8487039641848118f5c83d3059c0b08255007600440f490031b5a05c442e816510a636c212ac1e902c2004401d820c83d3059c0b0801b03d234d40b8885d02ca214c69c41e982c2006c0b380110076003c001807d19ce07b41fe84ab13fe34fc14c8d3c8207040c03c87c10876039c802858b12c9059e0b08003002e059c0f4825504f2004401d832b02e207b48018c5086570584001801702ce07a412a8279007622840b881ed1bb63b346ee42799612330212ac1e902ce058400b801b1ab230dc0b881ed147a33b20b8c30f0a36000c0b841e982c2059c00b801b000600ec7a48d331932146c18788a11b5607b40b8c2b3076241820b3c161002e006c001816702e201ec4694171807641640b0416782c2005c00d8003007634cc64c88a11b5607b47a8830f1e9e121c4cc906082c305c40f48167084a05820dfc32b0c6d05860b081bf02ce37a40178952837f14340b3416182ce0584039830f0cba218c13787d5058208f43758301170d058e1a5826c82c305842ec86ad206e03dc2308e6282c3))))) (q (q (q (ReplayFast.packedGroup 6 0xe4c47b803517b2019c044c0130405019e01a806717560c3c1bd4067863a0186113803500c22cf45ec8225043e08841cd839300ce2eac18c830f0dda19da033c03504ca2fca02dc1ed175500d601a801b002e016c0308b0b152a2cda030c225044215d202dc061036a00d400e805b00ce2dba02dc0350022217201ac11f07360e9401a80810112016c0f6826d011d019e08f8b7501662e0202dc089006a0184033809114c625c4004848100ca047c017868d0e92089411183b7078a016c0f8409180ce047c044802f006a019405080910163142c3d040a189560ff45d7409187260e6c1d083a503f6259a044c06701122d441a88bae81130184033811f011201f40da8b6701662d62044c06707e610bc033831d16bd00d60338035076202fc3d0850b10e100d6033807b014202c41f985b90b7a0f6c01a842f1759019e112822100ce02242ba8b328113019c048811f07360e4c113808f029602240aa868d0eb22ec447b90128297019c2008bb0812301ac5d8408f811e0b0a044c221044620fc1128223110602243ef408f844a087c110808f11f602243fb408f844a087c1108091011a1f8a033c2270636023c18f837d0b7216cc2548067044a08845bf8c0f0b1a071c247814b0fd10df647a875907360e4c47b81ca863f0c7c110822300522bec46b431f811e0c6c033848106fa22e42008c0c8637023c112822108ea089c18f80b51682089411080b507360e4c2f78b2911ee0c6a2f7c11f07360e4c47b862488eb0894110830f044e02d459c408f844a088411380b508ea023c8408307043e08842008677023e00b41328bd3152a2c9223ac11f005a2c8454a8bce811f08941108227016a001423a8b370802023c1328bd288eb11d408f802d152a143458d4475823e00bc0168b55152a2c321f1c02d005e2c321d8cb29063b01f45a9431b844a087c3468a030eb209bc1f3841f01d50b0e112821f044225bc479808b0fd9023e08f821f04460964441896f011e1bfa12fc26f207908565d5831517ed055e01781ed135503ce5d680f2811f055434440618b720e841cd85b307260c6c18e862b011e0afc254806102ae088411183e3042a2efc5c281c7126620ec0928924842b0f8c10a83b116dd085611082151716071c247893282af08845fa8bab16f20ac41f181c712490186030819500c216e42d9808f09520e6c1d082bf0c560c741c9831b02ae0b0c03e87e104be2d1a0abc22504422dbc5958b8b016a0c4412e8156858701841cd8393063600cc285801d111202fc4388b2884bf1a745a54203962e059654a8bcc811f18ac23a839b07260c6c030808f04be2d1c5a58b33062200cc2858165200209bc10187c3121e2d0a12fc225044201ec34b408f823e18ac23a839b07260c6c01987410a16097c5fa8bab17ee0f8c047890f17e5097e030811b023e0e6c1c9831b0066142c00d825f177e0c3c3128b690d861ad212fc061063a0e6c1c9831b0036047c01987410a160f8c12f8625042a2dac01486b484bf2e9412f8a951625097e08f88470e2e0aac01488b2842b006c08f80330e82142c11185ef02ae023c312866b0c86097c31682150dbe188c0e081c302aa024445e4215823e085437f87172002258c1b182c30e1518ae1cd8393063600cc285811f17b22f9c0308ba70c560c5400d862516b20d445ed447580760e6c1d0831d022a0afc1c9831b006611d408f821f04462f645fa8b7907c60ac43f3469d86220ec624782b1149906560ca8b3c8407142c08f8225043e1b7c26b883d1651059608f80330e82142c37f86fd0dbe406c26b828d16521a2403e905882af047c01987410a16088c10188150dfe1bf436f901b03860a340ab81650d1222f446183b108e22302315c06107360e4c18d80330e82047c112822117b22f9c59c8ba700f602d40c9825d11162c52047c7c30f8a1b7c347871903820964146808f0d1117be31587c30f8a1b7c424862287c70c3c1888bc6823f02fc08f8ba0832b01ec43e4193803e2104058411f817e047c5978027032601ec1128221044e02d42de85b30825064e05f80a1172d047e05f81951736064c040811f055e0894110839b0b7a16cc1c9822300522e4c5c6831911ae0c3c4bb8115055605245cb84150e2e1204200881905b6021c1dc4195817e0f8c0ca8b4e87c70f8c032811f055e02fc5c985ef017e00ac3cb43e3817e0f8a2f7ca5117190f8e00d8b968327064c08f414b811a246208fc0bf0b72087c11085b3074a0e4c43383e3169e047c2f78b2f0e02052c25487ad011603c447e8a99018209fc491414b8b7208842d982230d3a052a3d6c0bf0b7216cc5b684a90f591c0605f85b90b6600a40118b6d09522c4407887ac8bdf047c2f780bf11122e5a2f7c0bf172e2e6c1ff8b9c823f02fc43385b90b7a16cc42b85ef16da12a4209811e8bdf0f8c42b85ef017e2d3c4338b970b7208842d9822302961c0424f8b2f022a006c43f4857817e0f8c5a78867172e16e411085b30446215c0a58701093e2cbc08a801b00ca21fe3d183b900421d2443f8b1090af219c05f8b9716da00741dc874910ae2cbc444c07b0fc1215e05f8b6d10ce16e42d984a90f5a2e5c00e83e3169e019407887970d190f8e43380bf0b7216f42d9885701020f8c5b684a91112047c20a83511731047e110822314ba250408f88d49113) (q (ReplayFast.packedGroup 6 0x427c18b8569143e174c28586390c42308439c8441155a163c4d083650cb1033e2d285690b4e168c0678591155a26842208ebe813b0cfc1a68ac70cd60d2450f834514a60c942b18457075602742b485a506f62af42a183e9074a2acc20a837d0d9a103c55d84670762188456480cf0b222ab44d082170e720cd422289ef10420b9435b803100a60b0c46343b188ae158c1d883dd0825103e1f4833f069a2b1c04e837b157a150c1d5866b0692287c1a28a53064a162c2c489a11592085c1b28621066a19244f7840f0fa5105619f834d158e02741bd8abd0a8615a41d5832507262aec2c5858913422b241b286210c921f1c84f8658881f0b94143880487d302742b1833f072e2b141f484ef09d213d45598abb118e18f4264813f12710fa619f8ac5067e0d1452982e9069a2b1c04e837b157a0eac22b8349143e0c941be87b10c2d0df62a185a50ad2158c33583170c92188456480cf0b222ab44d0837d083902761d584570ac60cfc1a68ac7068a294c05f85070a0a13fc4638ac5156604941f0809c87c714d455e43e1936a1ec41c0437b867e047c55d839307560d34563866b0692287c1a28a53064a15a42d285830b0a160456489a1155a085c1b2837b156615241f08ac5066a27bc17282870ade2cec22289b510420ae435b8053024a231a1f0c393067e0d34563866b0692287c1a28a53064a0ba451a87b70f721e3c4028445050e20844f780550d6d0e962b1845709fe02fc1cb837b07490ec62a186490e5e14821d2c4a9093e0e9430d43ab88ae158c19f834d158e0d1452983970be617dc5628ab30a02186c1bd80bf0952127c1d2c13b009b131c23f4035867e0d141928349143e2a9c1a68ac7006200d4410804d00aa08da01ac5d3051200d21d0c49304cd0e6e018805700a627bc4108287089200d21c9c33f072500d604680348727139455984eb118e04fc2af84e309510df610b8081014e208414480c3088a18c21bdc56308ae02fc254849f03b614ac20a436986760da4058436788aa1a4a1afc5890bbd0d66654835187923dc2197cea1079231ea191c75d0f9d0c7e2c385890bc90c6e27f847a863310ac05f43098892153407e864b062e1ac217dc2fb04210c0619b8379099e083a0eac35f03a90bd637f86df03810b0e092819a8533391c55c8e6484f309e47cf83151de109e6188830f1e49089e1138d4b061e34b2113c31506223472112c399073e0afa04cc09900b1088e03e807b19e5019e0c2818b0a06019a027c2d309aa0f0c1e0823f047a003c0278b070a0a17743064221822606740c2421f84960934058421588f624dc23f40a588a21174825403f814a13340504033806600fa101c0330c2107de019868283e300cc14c41cf806609e20dac03306cd06ce0198426832b00cc32d41938066103a0b2c0331205055601985c8829700cc579413980662dea090c03309c1047e01986e281eb00cc3ad40f3806614b2067c033027102fe01983aa816300cc19140a180660f0c2c08b4908f621ac253409185a608f4047c60b060207da044c07d01e902160c2806785ea06c2030c02d1405016e32e86eb0472178201ac32f020100ce02d8085006a00cc1fc811f0b7a16cc20e807b032601840ad8b1280c300cc02d85b30b7a00d420e807b032616e445885ab00ce1fd4044835100c202141fc88ad078a19f44d9868120a222e408f808f01422d340f683bf0122107c02280ce8143016c1a88033023e063c04881ed11d102461e2811f11c605aa047c03507f2021402d85b9006622c42d585bd0b661074033807b032602241a88061161e3c74593408980b600d401988b10b7a16cc20e807b032603cc48b408580e6016c5d7835110b1019e01285d880c30f8c08f405b8b6616f42098034806702c401a83f9023e019c59e808500662d7403c805b17de089c0e78917083e007c58b802d01121d040304089823e019c59e803316ba01e401a805b044e245c00f8b17005a00945bc818f039e107c5f7808507f2087c110822310b6210c5d581b30cea1d641f0405b80ce2cf40198b5d00f203d40198b5d00ce2cf403c8035044a087c3ee4033810a016c5f880bb0066047c0178085006a0fe45f78071203102160428b5d01122eaa042c01100ce2cf403c8917044e023c5bc8015010a2c5a047c01100ce2cf403c8917044e016c5f881150d69022601a83f9023e07b40478b7901122fbc04882b2811f0054101408997e602ec02d8bf1023e089410f839b0b662fd43298089162e00f404787ff0a6219045fb408980b62fc41118011022a1e8c0338b3d00f6245c112886080670dec18382150a6200ca033c5b30b7a0c2401a405b8b6616f401a805b01021054033805b01122eac1bd8091861e2f62030d01707c1016e02d846511ad016e59e809100c21194112821f04420e6c2d98bc900b61fec48089c1089a0a4408086b1208e028408d83590ca62712050c221043e2404111885b0b7216cc5bc84a1024226f202dc06716ba016c08f409180ce0184047cb5d00660c1c08f8225043e2eac1bd81ed007a1fea033c35117d5018623280610022019c5ae84ad11422c5c00a885316f1019e08f8225043e0e6c1c98165162e00f45d58bd9063207b418787f280c300d41f48061039e2d72030c03507d21d0408f802f03f612ac1e18bea806b00d403081950736) (ReplayFast.packedGroup 6 0x25c2a689a10b420a6c080810b01b228e41ad836314fa03fc56441018b4e00c4083819902a6084a04bc2170cd60c941cc82e707160d941ae8361159229f451c80dd155a110c07f81110062025a07fc3970b6a116c553854d026e1de456240978886085c240866b064a0e64086809701762aec0b981590d961a643b0859b0eee1e1c21182010966153437440a9842e01242af833f006e208401a8aa1069a2b1c1a28a53064a0e6435c809d022200c402288c705ce05cc04b8aba808b157c022409d8cd610fc22d83a10f1d025e27b80bf039e161c2c48abd155a2b242a184430add021e335843f08b60e8439d40838236078a024c55f067e00dc410803515420e5c27184e709e62aec463813f02ea06c4024800f012e078a01bc33f006a2a841a48a1f013a02040468aa70ac600dc27684f31566231c022c13f03c500de19f8349143e02740468aa70ac6020401b85a7083900de1cb833f006a2a8401b8ab3008a0e341a28a53069a2b1c04e80810692287c0468aa70202158c14480a901062ab45628393010d011602281430a06231a043c44b01fe1acc33f8a3481070e3419f8349069a0d145298035154202740408a1f0106021c0468aa70ac600dc5598ac7020202a45568289024a0e4c22583970a02050c07f86af0d661d843a5842302660f2a0a1c045074a0f7a092c44b043a19ac2a187890b420f6414d8125026e2b141cb853c826f19ac3c787b714690496559844b0a0613dc4638abb05ce01140cc815d11720f2a054c44b043a2b1c335844f017e140c28088c7158a17cc0548abd0a861e3c3db83808203158c2b480fd155a113c05f84f7157615ac0548abc81fb15a42b9857b0ada2aec4d08abd03c619cc0a189e4819f2aec2bb89a0806f0c9419f834d158e087401a8aa108960d2450f809d011a2a9c2b1834514a617dc092811b01fa0404043808301020a241c682b9056e0b742b1844b055a107438b80cf0d1200dc07f40fd8a9219ac391871f026e1e3c3e680fd0929049619f8349143e02740468aa70ac602040f140a9889e29fa04ec33f006a2a842258349143e0a2410e834d158e19ac1a28a53064a027435884090b960c5c1cd817901522acc2a485f70c9a1e2432485d30ad2187c553856306022ab422780bf024a231c28485c515890496092837a860315a42b9857b0af215b455d89a115922af4180853482f30e5c19284e309ce13cc55d88c7035a1b3c0bc8a7d13420b741ae838a82e705640cc40a98abe0e6c04e86b30d321ac424985cb067e00d4550844b0692287c144821d069a2b1c335834514a60c941c681e3061a1e242b482670ba62a9c04f80a902e60ec405f85690326113c55685730ada0f8655d867315790c362af839b03c6027435986990d5e1ddc19f803515420d34563834514a60e342c985430a9a2af4553809f015205cc1d8830d08ca11c42588aba87bf00c402281b1118d0ec62d2850309ee231c55d8045033205640a9820f13410c362af84a082e70b7417382e914fa231c562817306190e862a68aa686f7112c1bd439b813a0cfc01a8aa108960d2450f8289069a2b1c1a28a53064a046c0ef8101156604fc46384f306f70b9c51f41018d621dc418b85cb0896087433584ed0a9217dc24a878901fb192423285690c3e144c1f1409d867e00d4550844b0692287c144834d158e040402288c701fa076c09f83a11566027455340fd867e0d14529834d158e0e6c56282e9006a2a84278844b0692287c1448101008a231c01880fd01760e5c192838d036216942818ab30a920dec550844b018603042b78aad14720eae2ee8ac88743158c19f834514a60d34563839b158a17cc01a8aa109e2112c1a48a1f0512040402288c701fa0874335838d0236076c09f8ab30a92033c1d085690e721dc41e48498874334a405d80bf0422067c4d081ed1a2d033e05d80ce87370cfc01a8aa108960d2450f828902020114463803101fa02ec1a68ac7071a28240ed81df027e2acc04e8aa7083a033e2d3844f04222ab406189a0813b174c1d68d50806b0d2419f8a1f069a2b1c192838d013a2a9c2e980cf0b3a00d42d3845108be2ab44108289011a0e8435880fd072702ec061837b842226821aac39706a900d619f80cf07262aec04e859d006a138c1a68ac70692287c55385d307320df42c3857f0b122ab455e8ac90c720f7c3108ff307e204446b7808d1041033e19f834d158e0d2450f809d154e174c1a28a53064a033c1bd8aad08a20eac05f837d0abe00c41cd8ab3118e193417381251b061f321d5c3250a0e141427f88c7158a2acc17381250be60f8415c437d867e0d345638349143e2a9c2e9834514a60e5c1cc80bf03c2077c2af811103622acc41088c7011a0494682437b819e0cfc1a68ac70692287c04e8aa70ba61534335834514a60e5c220803506f60df4326832715662b1427f853c874b04fc463437d88821f3c3e885cb0f1e15cc2bd85790ada2aec4d08ac9157a13e42ac80bf1602117c05d88210512023407e437b867e0e5c1cc821d04362084463845f0222141c0ed81b0819f0cfc1a6809d154e0d2406785a5067e0d345638349143e027455385d30a9a0d145298397064e14f456242c38c422af2067c569158e15343358317019e2af42c2858113422ab410b84410e71033e563866b0a9a1f440678ac90f8e))) (q (q (ReplayFast.packedGroup 6 0x91c16882d3016208bc193430d884a3b34662413b802e099c04f807b00f20c0c0068ccd1956330464580b318fa0b4c0ff84d5121204ea181c0171992027c133801705ca0c0c03d8cdb19a610946494303802e0b9e00d8c4085cb005c659409f84ce003400b830d04ce003400b809f19120b94649409f86360c5c12282470606099c008800d0426005c187822f013e0b9c0588091064f076c83342e78cc60b4456a409f80f2003466f8c5b19920ffc17384cd1502321483381ed03b6027c42789968637099c181807b001a005c66982e519810c5e181826700f6005c18b831b1926334c191c23d129e08ea18dc303062e099c03d800d002e0b9411e823b058209bc66088e119110c5e133800d002e0c3665982e519510c0e00b801b04ce003418182e518810c0e00b801b186d0c061808267001a005c66382e519c10c061338017003630fc66c807b19a232442ca8cc685cf0034583849b08f50b9626583c106362c1a102c20501610b0e19886d2856f07b44d2429b84f6218c1b9823e850f0af4058428398aa311c62680b31891099e109803b2069084e00e801718c6007400b8c6705060f045a483db09fe084c01d847a8427099c00e801718ce094400882130076003c03d8c69084a317a142c86f01610a0e00e801718ce005c00e82670506004412884cb042600ec007807b18d2317c2128c628507005c00e8c7084cf007400b8c6084a3094400e801b002e30aa128c25118ca004c67e42518032005461a424385b20e3415f421b842632ec00a8e448427007400b8c6a841f16d483842078b0a2782100c4cb014106ce03d81b2836b0cec0da405388be014a0fec07b032907d628088fe83c70e341cc827e839f101413285d68337007454f419988fa11ec29284bb017d05e624d866682eb0a5413f838f04a105ce16582d10271057614f810a82b319748258af90bda25620a8c5630291050e16981ff027727840c541379e0a01ec69040e581ca0d9c0764133968a0b3c1ba8182825b00840ce812580be016422f83d0820f041c7838edf01fe3c7a083c03f1db6024478641058bc6029c2ef41018a16237a07fc4d505a6061c198860a81fb0f2466140dd9f4e3ef426a89eb01ba3cfa048c4cf0122291206ec2d30ca207fa06dc9e902910286050847e81b314c423e405186f2014206ac65d0bc1033e33583570659029e1bb8664813b0e443324053872e0e642838053035e04440d8810f0226025e0129002810f16141084083842e1114061857b0c3901462c8820e8093156c22b80be808b1424181861a806f17fc5234035869a0d141a4833f14a62b1c50f8035154200dc41080451566012402885d3154e158c22d841c80a30cfc1a28a53069a2b1c1a48a1f006a2a8401b8821008a2acc024854909da19ac1928399071a19343e687d10fa60c5c37980830ac6116c35b810d010e014455684430f1e15a42bd89a103c6035420c820e80a3037406d8a3913420d84141880503ea0b94463805113dd021e018821b070e0e244638051048627ba041cac7156619343e7875d0f9a1dcc3e88a1f154201242fb854909da19ac5538447075a101c24c84910236020c60d878e8107144455e855903c5012604080a7154e174c36283230c99011619f8037104200d45508349143e0d34563834514a6157c024808307120a0c51c8045014e076c55385d3088e021c4d080970af615f41d58aac812f1534335878f0fa20c9c56285010951021e19f8035154200dc4108045014e2a9c223834d158e0d2450f85d30a9a020c1418a39071201243358325071a025c06c878f04222c043e8858515920b0c3254045867e0d2450f8083050628e41c283890092157c01b8821006a2a841a68ac70cd60e641c6804501ba231c556844301fa021c4d080d9021a042c22d8101154e1a640fe4087871a0cfc2af803710420d2450f8083050628e406e8aad01fa0a1c4f7837f071201241a68ac7068a294c1cc8087157613dc04e810d0222035c025800f027611cc251409d88b6027455387d90fa215342e98327158a0d548248ac8810f0e3419f855f006e20841a48a1f01060a0c51c80dd155a03f401a8aa108860114463838506fe0e24024834d158e19ac1cc8159010e116c553854d015312dc39b408782b2043408880bb0062081c0a881728107157c19f803710420e641c680830ad2021c07e8aad08aa0a1405f80db09ee033a043c0830b2e164c19f803710420d2450f834d158e0c9404080a7154e174c043875f08160f7404b89a10aee15c41f04097867e00dc41080a70ad20d241c682110d22041406d837d155a13dc2b98aba81070124240833f006e208401a8aa1069a2b1c3358349143e071419280830102029c0ed8aa70a9a174c2238097010e1d7c3c7840b081a2e0c5dc8075075e04b40de4087954e174c04340978ba6153433582170f1e021e3848266810701242af833f006e208401a8aa1069a2b1c1a28a53008a231c04189a10152025a041c399067e00dc410834514a60d3456380351542157c0248045118e021c088810d05ce086c335832501b6035406c8aad1472110c04186b90d320e2c3c3835b0a8629f42fc8abc81070cfc01a8aa1006e20841cc834514a60d34563855f009201144638087022200c417380830335021e173821b0cd60c941cc838d087e116c04e8087154e) (ReplayFast.packedGroup 6 0xf1c1778ef90666096c7818307037e3c021e3c10309a10bd63b486db0076003417a8ef70a16146c1c7c3f71f490bd602181270076002c77b82ef861e135a0e8c8370086049c03781530076003417784ab07863eb40e883f70a16002c77b81ed061e135c0ec86dd05821bf482685b11f5d0746021812702a600ec7d282f51f5e14640058ef7212a09d4190831103a10bd601d904d0582002c4708ef685df00ec006846f0a160fdc268810307be3bda081c3bf078613e4081834b014a241a077c0890086049c01d800d00de03bc1c783c71d423e9408983f707c6002c285830f04b60bd437e890d20360bbc23643c78076003408f8ea3009e3eda1c7c03b01ce047c77c40ef811200ec00680ef01ce0e3c1dec04f1e010e3e04480ef007639da081c5a7120d03be005851b00760c3c21282f520023a8448686fd022611b480d82ef07c5022601d808901ba3a92044c03b1df6010c093803b1f4e00340aa83bf00163ec4470830f06460b048008fbd066a1bfc37586df09a2135a028c11307c5010e081803b1f56010c0448077147a32dc02883e71f4e045408b8ef707c60f1c75040518076040c044827d10c628041608043077a0f8c08980ef1dee01443c2841f071d0ef6005810300763eac245804305621bbc07341038a1a022601d8f3b1e863d0404483bd1e7e045408b80ef1db20f8c74182b1078e325c76c810312ee099469843c7938e1c5c432408980763b6401d80431e823cec7a287c108760f1c05b84ab0112255442643bd80ee010a15bce09061e0f4a073c03b1ded02261df83c301ce25b427c88cc8087010c82b803b07e1010e01d8fa5001600ec0218fa7022e0fa2021c03b1dee02240218113056e0ef2044cfab09160ac4187902b0a1602221f8c50d1e790fa615b8f3a8757045477d4127801600ec6cd8dc9001a05546e58da91ba6109419186e71b9a361c08a88ab09960f8c20f83c1024e0cd45368dd4801700ec0058ee881df00ec0778f2a82d305cc11e400b80763cac01d8f7101de002c74986e71ef5002e01d8db91ef200bc00540ef807618047b8400b80763dc4006800b02aa3dca005c03b1ee20f7400584650a36120c3708f7b0a1a36e426b8307062a06fc7be400b8076407408d8f7502a63dc400580ef002a329c0b4824913e608f413782c106c61be480083ab0b620c1c12e8f7d046e090c4b985dd115505a601d816881df01cc01d86890e2e219407781698c0236e2077c0730d0a1b1c077818f02d103be0f6867d0d521a14363803b194e05a40c6800b049201644f980ef0bd505a60f6816b02d212ac16083c3148208fa1f3c03b1ee10f8e01d8e33008700ec7258e41001a055472180770086392472284cb1c220f0c3e0830f083e35e401781ed0a72388c137823f05820764285851f08ee39345c8865d05ed010e01d8e41001a05547218e4b00860f0c20f83e31c9a413416087851c210f8e01d8e4100860f0c20f800d02aa390c03b85190e6616ec13787171c460f8642f8962808700ec72080431c950f7e28d8fa482bf00bc0378a870d0a21e43b786bd02bd0f6645486bd025d06fe484865d037e03ea1e9cfeb178a392208fc3bf001a0f0c1fb811f07e50cce03b8d0681cf00341e1833301cd0f2e29280be8777101453a437189aa27ac110819d0b1e0bea195c32b03150c261b889fa85130a2404683088763161c54d4375862219041ba43af80d610040ad40cf842e033a0abc06d02ad0b161a982c484870bc41214339804614ea01cc33900710bf603a82fc809f1b9c02743ad85761b920bcc11502f10eae03b8256874b00741dd43a1822e00fa024c4ff0091015622f805511cd0e6e03980771db90e4e037806919c50e3e006827d01d90e2e6588dc301e23522162c2a505890bd6039830f05ea40021c4c3990e0d0e1e1878a02870b030c020438188a617921bfc4f908be02fa1afc58706bd075618c848b091e3dd2020c08d0ba2010201cc0390aa207521bec65f017d0dee03b825886f309941e943758de20aaa1b9c57f09be16b429b436785a20b2c05843658a620fba1b1c06d0f650d8616d876d0f190d5e7418e8b1d0a0d5c743835b87fe0c6c73980ad095621341ad8e8886af01ec0aa8e8486373a2c00183611d120c6c1ab8e8707fe22bc7424357807600746fe801b1a1e005c1ab8c7486c300ec74280a106b7132c747435780f60792073c0e712ca03a21aac6a1201202541dc81c512590d261a48e0b1d52122476343498692381c2478ea48693122c2438e00831308440c443458a6a0fba19dc33b068a15242a58942868b0cec4a0855115ad0cee2a3854d0a9e2522196c66911010c9e2a384ed0f121d74362431b92a23a2218cce391c7a121c71942f78c0e0bdc307419580fa065215bc765086a20da146c641056d049e18980750a3e0f9c3aa87590dba406c14681c10556049c33a43178c7e40a480d865d100218dc28583070f3a11b2181c43706310c06004815484cf1a343d740ff8abe127a04fc303013e099c00b801b01fe30ec6198c2f016630b45b1807f186e04ee26a83fc81ff027c1808017000604ec07f8c8d1912121c45783ff191d0c3628c872681ff04ec00b8301013e03fc6568ecd195d03fe09d8303013e0c041338011001a084c00b830d19860c8c4378247062e08fc13d80b1045e076c07f9066862f)) (q (ReplayFast.packedGroup 6 0x9f42c1861f052a02c4192819f040e062c0e482550296014c115808f01e617c44c18a71101a0e1452f40f392fa18544058a5d01860a22055c3770bb609f4319862f00160a5405885dd047211ec25e80d9074205bc079818302da06741ea80ab08c605740ed873c815702ac03f90348157076c055834e810709f42ed862f02fe002c11c8a6f14e629dc100808303b20e840ce83d503ad020e11c829506ee02c4005862f04fa292c100863314aa0d4c27785db14e6160c0a985dd03b2067c103818b0392261412a814b00a62984407854701050806103818283b30c2c0ebc5c714b5074610381c8808b186c02284fb030d07260c18945031506260a781df0a6505fe337866b0cda2bf20bec4f70d5905e60bc8a6514d217c4535417982fa05e4574417d8bea17dc57641798be62baa0b7c59104fa27820b6c2490361049e7a385191e7d047e00580a080c3351c093811f00c1035e11d823d02da017a030c0d700c21c5c34480731a4d035e03080d719e634e42868d5c81af1c5c6b6802f1aba035c6b383611aa101866b68d511a720ab4160823d0492027c61e82ab05623414014800b001e018c0b7826f00c205e401582231aba035c6b28d67084a349a0bccd6d1aa234e415682c1047a092404f82ab05623414014800b001e018c0b7826f140505be11f8d38824f0c3c693411f9aa234e40058af5013e049c4f9824903ca08f402f836f00b60b6408f8d67023a357208fcd511a72049c08f8d148253002c1b541278016004457a809f001e06744f9824900bd03fe0a68147172203fa08fc0b31a4d035e68a83a11ab9017e004805f00b2035c14b86d4823b002c100411982f204b207ec01f041903be340868d0ea6039e3a489d481bb3d2c44f8fa710de3f5c00580dd140223bc1608d5b04ca27d206eccc3002e03f46ec806f005622b434480dd07f20ffc37f8d5b1f9a0964013867100f609744d640dd81fa0eea069c21f0475032e32e904d0d2a1822064c07300d23482063c433017d023e04780c7145617dc51840c78bea17cc516408f942628442f88a0e81132a04568858f0785016e17f8b1e80a3135448481d7016e183c19886630311010e03a851b0b7500360178da48017002c006803b1dfd002e01d800d1e86010c093806d00a2045400683e30016045c01d830f1d5200bc0f682a700b61b2436f82ef037a142c08e8b3f02d60b04255823d1f8e023c23b405b80160c3c021812700da28da006c05b0086049c0378051001604541f1803b001a3bdc063901b0111031e15882ab10ea0c441608f030cae3c02044c8a9190e3c0476c84cb1156167c4f982490bba08f430382cb0a790036021812700b600bc0378051001604541f182b108ca0c3c43287110e2e1c3c38989b30dbe1e2c37d82ef01120034344806f061e219438986fb04b609cc13881ed0e2e1b7c0de81c905de151410c870f0f161c444d9802f056204a408e83750bfa17ec0b58b3f0cd60b8c2b5877d0e61022603781ed0dbe06f40e48219005e1454344825b0252047413882730bfa17ec0b58b3f0cd60b8c30987310eee12c202dc0510016045c232803b1c120adc75080c90e2e1d5c7418eab0646132c45582450782107c49f83350e6a016c756400d807600347d981551f510146005808900763d0c76c803b01123cec00681551e7a031c02181270a36120c37087191e8a032c26b82ab1d060ac402840cb860e0c4c0df8f46819300ec0068ea102aa3a8a063c08900763cfa044c00b01ba054c08c803b0112032406980dd018e3ef401d80cb0755034e0648089086e10bc021812700de03740a980c700762b4407380cb1df2034c38b85bb0a16134440081bf0682213a069c043024e01bc01d80d31e060c84268827506222b34827896281a706fc183884f06820ab440082c10a16097c11f40cb885e010c093830f01a60ab4160823f04de032a069c043024e07b4037802f00761c4438b86a90dbe034c177826f0a16134411f81bf118a2002073c03b1f6e00ec2128f0080cb019400c868481bb032406e803b1cee00ec00683bc81bb0324044803b001a039c08d8119009e037401d8425085e3eda073c03b07c639240898425085e3a8a064c0c904de03bc073803b1d42002c187811307c6010c093806f1f561f2443240ef8076032413780c70086049c0058ef7019700bc47640c9801600ec064823f05820bcc0658fa91f56218c32a865d1f5e0c444b186410e261efc31440cb85360b62064c03b01dd022601d808904de03247d380cb01df07fc7d640cb8bca20dc11f82f30016195401d82c1001a0b6432e8faf0622258c38987bf0c5a142c28c838e81930224137823f078605fc2f2831f0c0a0d2a063c41f011209bc0218127018e032406280cb001608fc11d8043007603bc0e8816f023e3a842f1811302fa27cc11783e305460ac43f7411f80760f0c08f84ab02fe3a8c4158e7682df00ec0e8823b01de08fc160804302a60a840ec83bf0786015419a84ab03021ff40b785f511b5076601d823f05820bcc0068ef7106e17942f1886f061e0b6432e895903b20fcc31a42a182a608fc160823b008600ec1548711136605bc25583c31f5a0b442f189f3045e425415187ee83a33e9c2f1869f127d03be2f182a1127e3eaa044c08901de07443b486db0df60bd408f8043024e01bc0a9803b0016) (ReplayFast.packedGroup 6 0xc545d4872d0ed2195437d88d90bc901260598dc68073041421780f307de0fdc1df8457078a0ff403d8039009200cc07c82e1019d041621780f3077e0ff427c83ef08ae00cc1ed8249047a282c57c409d95f2027449f40f381e600cc0aa803900920ff42bf85350b5e10bc03d80f98bce0efc27c83c515f20f6c50587251ebe34dc02ac01b04ca0152079c03302aa00e402483fd0afe14d42d7842f077e13e41e2807b0bc6177c1378a0b07b61c94067cf5f1a6e00d600d8405006901562028054814f01bc2d44055828a0ed2020c033085e178c2ef8041014d0126024842f11960f0c1df84b9019e023c23e405384ca27c201cc03900a601242178055077e033e2d38033085e11742f185df0786132c053405580aa10bc0d58e7700663ab4465843108f20fbc26284b915020c840528ea9017e3a9c32085630ac2269449e81b71581023e29583ca80ab10bc2958525017e12e41e14053885e014c1f7803307e60ff42bf83450aa61564285807b00c6232c1808fbb1f7e353c77d8265062a096437f86df205e39140a782af12ee3dd2029c3fd00723a941fc8033085e0efc0aa813b09a6059422b80631f763efc6a78efb04ca0c5402a4049885e0efc1fe84c508e201241f7403980a600cc217808f07e60fbc03d852b0a4a0efc1fe84f9099600e422e8104811f023c1fe408381062be2047c42f011e0efa055c4590209023e26284b90326132c0a98431085e2a041fc803308ae055420e80630ac2023c052ca1d062a0c44774408f811e355c0528fc4811f3f0c04780a519d5023e190808f014b099402a408f9a3e0a346a9405584b21bdc3ca8af9014e1e42029c03311960c0421784311f76014c02a83f700c601ec1df83fd08ae12ac77d8dcd1f7e10746a781ed005e0c542b1855b04ca096437c86ff13661b7c0b581bd031a071c0a48e448107029c33285e30722256202ac42f0296014e7dd8033085e10c41f983ef00c601ec2858efb1b9a3efc6a781ed062a099483c4039817e10742bf83ee806710bc1df83fd09f2232c019803901b2418c1b24039885e0efc73e83fd0956055403183c502ca232c019803900a62bd47e183b50e8a3fe43b18ffc80a70efc1e280530106029402a808f1c963f1c00c889904ca0254353876e814b34243d38d54811f01540e38e4a810738743d38f0080ab006c1da874520521e9c3da8e7080a735ac7de8e691e3e3fec2478265112d00e621783bf07fa13e4255815500c60f140b288cb006610c41fc83ef0a1614bc29480bf08ba0f3405285e304a209bc01c8d6b1aaa21b46b840398072101465f84051ba6392c780871d005608cc37f40398072011402983b70e8a40a42348ff880a73eec44e8dce808b0a640228fbb09163f02022c489133900e665e8cd70106337201aca290e3900ce217804508620fcc1df83ef0a5214bc1fe84f9017e11742ef86610bc600d41b280a509b62b94319862f0066014c13f839f050201ec0f180f9079a05d40cb84ab06fe0f1428580630236187c16b818302820cec01c8d3d00aa3cfc7af8c9d1b5e022e00d802b077501560418da900aa325a041c01b10d900e66b8803904ca3d9a01cc0830dea023c04586770072289a047c8070fda200c40482e3019d020e48a891311e6247448582df019d014e13b8851050d00ce01981f8808b0c041068083008a00d4217830107fa014c48d815101b5020e022842f077e0f0c260907e808b10bc1808165077e0ff427c845700a6036402280bf0ac605640a4819d09b501162d1841c806b0c042178045071a0e641cb8083029a053c0b0833f069a077c01a83bf0296115c1be8638806b10bc0b0843107de14bc1df83fd017e11741e680a50bc6177c82f84d904fe00d411e404586020114041c42f13ba06cc029836507de154c24f40558026048a029c3bf08ae156c20e4045885e05340a781610366079c07c856307dd0106217835f078500de1228247016100d602980ab04fa081c02a8053008a0ddc2ed827d0c66160c31782390016187c0a9829501620c942ee81830316072401b83bf02960c2c02b811b0052407c1158b570312076c21f83dd006a0104047808314d5023e04786490c8e152430a408f8f8e1f3c3b0853f02ba28345198a66808326144c087ef12f625a42e6808d00c100d60bf832500820ba415c871b0e4226d438f87610e0a14fc3e6808f01e600d40b682c5132226244c585470c9105b64d289a1146625aa01ac32502ba05b4162835d006a0a4459d416d942a2a345198a8881e703cc0ae8811058a206a0aec57b084103ce3f982c50fe1023e10b821d0b3210843fc404180821ff410b808e80830e2c07982a51516285c542876b00822a4a079c9a3006a2abc55483851441023e4038813104620c4145838280a709f4005823900a5011613e800b04720114029c053040e154c0be849e80a711c40b7818a808b08e4005804506ee176c319862f02a60a5405883250156014c04780558472002c2c185dd04fa0154079408f82fe05740b685f7156a2a3c577808f105905b60bf8a9715fa2b2c41a808f85ba023a0aec5f50be60ba44178ab715222bc4047c2c5043a0a441a9872880a702ac2ee8239001609f42c18053011e0c2c079c3bf03a1023e13e823900160802029c27d001608e41008239001601142ee862f02f2020c05583770bb6)))) (q (q (q (ReplayFast.packedGroup 6 0x3d40018e2e837b0124008803f1e8a03d61d08098800700fc07a800282db2a043f2847e807f012401f8213197e0054725403f807e01240b681bc807f045401f416d83b204540b68f45014212e47808323048e417c14d841b006d05b60b6804883b3012404f80171945000e08e800283a7084c65380151c6502261098c97002a388a001c3a10006012400880891b6a05ae04c816a8113000c02480890092027c6e940899896005c6d440038006012400881d3011202641ab408983a6000c024816b0111074e00180490112027c755408986363a0a001c0490022000c04481d301323cda0e9c089000601240b58d2f00363caa044c0030092022465a80171ef906f61728f7a823f047c65380131a8105b60b682e7197d05b600980171aa9000e001816d1f960124008801b037a3dbc04cc24913e605f411e836f05b22bfc02d8098837b05ac69f416d80923f2c00b809f1949047e00b811e80070124044800300923b940f683130a3e414c7b586411ed1000e00181e482d709240b889f313b208f2044c049011232fc04f8ca2811301241ee8013002a005c7258d5502ce022478088d1064202940f68928823f006c04f8c308083147c0204107883e0f1450340f58016041a069c0b104ee034a071c27b006d012608e816b02da01246e280491bea0e846c98dd307fe01dc0ad8c5b04920c8c6d3404980923e7403883a11ef607c4077404980e20e84005811f03a613140ec80e31d5603bc0de8141149216bc2938307009203d2071c11f095601c401788b501de1bfc0718f00818b0ca4201871d018a143a0ecc11f07423b3c25588b50dfe3c8c071c0e30b8105b608e816b03b237146fc807702da0c445248c5b005a364c266811703c624aa0ecc1d903ce0e840f8c02f1d3d079e0ec816b005e079c1d08ed483cf00bc03883a1037a07964f98249062227420f1cb070b4a141c08d41d983b23dec0ec816b02da3f2a0ecc16b00e207644908f9c83b301c4490816d1ffd05ae0b581d9099636c46cb80ad1b5107666da816b823a05aa0d5c1090337002c23d416b82d63d1403880ef1ed105ae7a2802f1ed20ffc74781ab1256107c1e28aab0769041e0b5819a81bf002c08340598226037a006c2130019007e00f805883af005c56d41d588a20ec20e9c00b10d5074600d8354839301cc1c340ef807603ba0e3c26f20360f820decc850056364a0dbc89b18f106ce0d98c4d005e31da0d9c02b005a361206fc0df03c906a618c81d509123e520d0c68d0eb2100446481ca833319744d8819881ab19741c080d4833721ac05084c50281066632e80fb0c6e155c3294197888e0c9a0b7c68d02dd065600581948327002c0fe418980023baa02bc48108ce015a087c29d0712043a0c1c589119d05fe0d0811a813b027405a417d80160db20bac65d158505be3ac81ca81c3122416a404f85a6013c00480e082db0c4403b877f13b6280a0b5c527116d059612c874d121d05862c182f682bb01dc0e981a882b313540e6805114da0b3445d415580ee03ba0a8c01d031a148a0a1c18315ca061a070c23f0dce27ac26a8105001e03842c78142828b3c1477c81451e2a121c76e8f170076119428689091b3e054473d806f090a322c12489f31dda08f413782c10faa0c1c18881bf1e31054626a8142828b0514782414b8e7e066a0a4c88f05a905167888145023d04be59a812e828b3c442658f1681bf13544f5837101be08820a0c0bf06061aaa084c65d14da140417b40598212092c02c413b8b06183a093c1271e79048e1e8805c82370bec0c2411188fa07c423f410589aa062a07cc1990a5611f2079c3ef018f10a406340e786260aaa06bc1170992082403340a385620dd2042c0850315012e14f845b0146012c08840cf819e0c3c18a8f88819f3bac1888f0e813b115c1e84065804e083202bc411029d01260fb863a80830c542d8906d09ad00e666680f11bc500ce3ac80e6800310bc0198001077e04ec1e184d30082117404e400182ca0002006cd79002a313a000c039085e00cc000800d07ee0ff4255804907de0efc22b83f900c61194218841d0b4615842ad805701f23bfc68f8efd04ca19042eb879b0d1e029412c4057869602247e48f031baa07b457c85ff014a0c844d189a50be2266a024cead01f239da006c50b000200e42328033085e0ff42bf80490a6a0efc2d7800d00ae12ac57c8a0b047a3b640678f46801b00341fe40498a16000401c84650066232c180842f086212ac2bf85350ab2154c0a4846f205201940678d571c9a2b3c02440659b36347c70880651cee00bc6cd4049819e071c6ea81571d59003601c8465006615fc29a85af0b5a10bc1ed83be80030004019842f007211941fe887300c601241df83c5095610c406b886d03f6003474040d7885e142c1f7803907fa12ac1fc80010e0600cc217846510e6018c02483bf078a10c47408703001a22b2000c04900720ff425580010036005c6868c2f01ae1ed469440d7885e00e4019846507fa21cc25587671366346c12480d6809310bc019803907fa12ac02480f301f3147406740f3803634640598d4a809300e4217803307fa0efc1e284ab086203cc285851d07de0fe438180f9009103ce217803907fa12ac06780f2809301246ca40f993da3b4a079c039006610bc1df83c510da3b4c0598fa2819f) (ReplayFast.packedGroup 6 0x6b41eb419993e609ec124823d147a034c15e888502720cf426e819905b10a46158801d10f1060e742818307ba3a147438e8306b63a2a0aec01502b9060e0008e86822b14c4001847f01b213dc26f85a3030503ee0178e84817f045407c80fb093a02fc047804c8517146c0f2428980ee01bc6eb428780de01cc6cc42819506264a081c07b020509fe0d88a090986182a128c07704a1035e522814101ae279a13ac64f0ef622da054c56b015109ce243827180d61e7a12fc00b11dd0966158848f06e907e632081f884ab084c65c821320e506b62da81ac82bb122c0ae425180d235620b0c161009909362008144816b239c05a424b802a32da11cc01919fe00746a6401980360064720423389121ba2111c3170bf90746082806904ca10140e8421f855e25da06dc1a5022a16b406d41038ce2045408141f983f20802091c141148a05844f3410d821a048a0b0c5a50afe05820e8c1d10ded040616d87570201086603b801b0e3a1a3c01941018036100408081ca841f03f4028406187fe1004030420b8016400a0f9c1f315a5035632e80d50bca083c21e858705ed082600d80690d11081e0008daa84030c440824149802e0522029c11300a5073603781cc80830f7402041dd862a07720b5c48b02d507e682187a883ef1c7482181ce81b7126c06d41eb8a6204420eec1ed20a61892088c65d022211f20ecc65d10c50446400855d119d040e081811083ab223c1ca410f821e180c14e41cd80ee228a009c06f002603120e3c1910536034a0a4c02b0291070e158848b02bd014e0ce86d100a507060008050826b00bc0168c508097012c13e8a01086a04d45528308837f0c4409541a3880a01a445641918042016c17c824d1122068c27f8124820f1a0437d810681d31d5c453404b8d6a01f421a827d063a03a4025823a82df24bc1ff87430ea6404a0a0c117028105ae15883d882a3122c4d44141899e11fa095c069020a004c34541078622096c0e38684820b01a45e14103811e03ee24d80f881ef31140178c5c81eb313c01781b680e301c44c740df805621ea024c04903990286187802b10f60282065c50d1b99014602080ca8093041c4f540418016012402880411dd2008c00780631de223ac77940cb80820512028c04100a20512056c4891261026e00d816e80a301040248051013628bc05640c5805e2d6c45a80070eb21bfc35080c480a3014451780411dc90146024804100a2026e03b8ed91dc623ac770405180920104011816b0da227cc124823d06de0b04094806300fe04e444282af05521c6479180d3057a3c041ff80f7115e121c70d404980820124028800b0046003c001809b1dbd0126024804100a3000c5178ede809301040018edf0046037c0b54041809201047978a2f00a202b604d812880a301240208f908093002c0248041015a3cf40598e871eb23d6c48484d5016e0164028811b1c4e0b040a840ad80e62c22024c00300823d540208003145e04a404d8fec808301040248839145e0f140568f2b0076228428d81e51a5d02b60208a2f03f201260208049087620e43e08a2f079a12ac06580ac81cf006c57340cb807622843e084ab0f021da43a9900d0a36072c03040ad8f021da43a98f45061e261c0ec4049808228f40fe8003007622847af80031a6e006c132848d058d010606580ad0046010401d800f0092026c7998ecd1e69026e2cf89090282008c00189f30492013c437823d06ce01fc165817303c222141b482bd068e06fc252893b04ea026c2b340499e6e008c01d800f0a36000c4f9804910de09ec36880b100fe04e444282bd035211b43b48753201a3e72020c0ad1e5602b40658db91ef6167c48481410b5e27cc027826f1d26215407d80411ef9032e05680031eea36fc0018f9307fe07dc798800313e60924027826f047a3a6416083630ea20bf41058f99083e040a056c0ad03f6032c07380b30076167c28d807510aa120c1e283cd0dc21c6407d81910626070c15681eb0582041418d835701ea343a073cda90b3e146c03a885509060f34370871901f63d1c18980e709ae070474189eb00b2107c711812b15c503ee32e898703aa0bda065c0ad03f63d147b48ecd1ed502b610081fb040e000c6d7859f12120504001803b1ebe0ffc056801d003638a469b805903ba3a240f6830f0566142c230880101f615741a0901f20ea032a056c0030159081e00181fb1ec508060fd81fd80063cfa0fdc249064507e60018f3083ef000c7cb41919d2227ac02c841f074638c2099c85500360f1407a40ad815a0b1c26a819080a704cc00f80b080070e84001843900a507c628f831505d9079e202850e83cb006c07a41d980ee3b647a38f410a3e16dc17e405380a6076479b405383b2014a0d0c01b0341014e747800b000600047728f451eb623bc69e8f6900360ebc0298ca283c701dc039814480a701cc001803b0066228434780531a7907662868002837b072c3aa87590dba406c4a540f5880240440e540a183921c5c2f4403f80b6417a001c00101ea000c6f484cb007e028208ec4810e8d03d6001811d07423d6c7db800b1d823e440248cd300de237424286db090211f40a2850b05dd0126011816a807f00ec6e54003823a000c024803f01ea007400d8d0881eb0124001803f1aaa0064725403f809206f400e8011007e)) (q (ReplayFast.packedGroup 6 0x326204ac00300ea01f40c981af0622038c7a88f3b035a040c05c8e2480fb01d403e80031a66025400d8f3a812b000c04a831100d204444e9409580060f747a9819501b209dc79d848107663d3203ec00300ea02fc07d802d00fa04a464c4075817e000c09880751db6000c1878d331e7602540de411184ca3d3203ac003026201dc03a81111e9a03bc79d41118006097c07d407580063b6c1878f4d026202fc03a8f531e76005c1ff8c990592081c0f682b30a1604447a840bf80063ad40018183017e3444001830302de3abc025809b18f63acc0df81151d7102fe001816f1d5e064c3388ea11d723acc12c8e03017e3ada181c00302de3abc011811503060b5c75c824913e6362411e826f0582029a08ac1eb022906560988195035d05be0c180031cf2000c75b8eb31d4207ec63d816f0a16147c0888eb886033eb416a8cc8820f041c4198f0e8497084c1258e4085ff3bdc73c8c89075e348217ecfaf19960ebc6b042fb8d0a406c17cc5e9140503ee07d82068277000c6dd404d809a131c09d42f7805a3ac2149cd8d09120a4a17ac2dd05990bce12382f9046d03fe00180fe852b005c1e488ac82473b6c0988ecd1e9904262678a450212048a04ac51f0129002e005829481ff002c07f4111801604420aac00b02a90406005810083a3002c0e841618016058210cc00b0431083e005820e83d7002c0f541c78016071a174c00b123d0646005819082db002c0b6411b8016046a04bc00b012d068600581a080af002c02b41438016050a07cc00b01f1021600580848067002c019420d80160832173c00b06550136005804c81b3002c06c421580160852033c00b00cd0b9600583ac85c7002c36b42e180161aea16fc00b08350b76005869a85b3002c83342d780161ad2166c00b0f050b2600588a0858f002c4af42c58016155215cc00b20690ade0058496830f002c0c3414d80160532145c00b08f909fe005847e830b002c0c2418b8016062a0a3c00b028d053e005814e84ab002c80f41cd801616b423e847f093624420d7c28b00b33d1c7b280591ea50196005806481fb002c07e40599dce3ce40598e9100b207ba099c27f210904660018c8c822f00740e640db835e417a062c5a5022d01b6017806c8043008406d406b80d60312089c003023101667a980591a7e146c099405980b238c41d1841f1ea627ac7b740599ea6002c04b88551ede27ac02c8112801f003c71541c384aa070c6e542ad8916028a0d7c1af09fa0f02153c3c5031a28ea152cccf084a323a05dc58f0b160f0a04dc0bb01350a8e32082650cf60802150ce9900063a52021c04303df000409840439e5606b4189851d121e010c3e141b987ba014464b8c9f00ee3ca4082c487035902ee05d8135005631ea073c02b196d022e1e4808a81bb03747c040759e9e01d428f80e7121e1f0c3ab83e507fe3cea073c3131e5902567a9806b0802006c7a680e707ca09940f787990f361a943478095020a06e476d41ef80d610041f2850b0f5218fc4008f5081cf3d34200874f20121e5407382650b861752071c0731db500ee11e80e3047d003e0018e2900760ffc1ee800f0fae0144630802b040e23bc0f7400f80c601ac007802719f107be67c81ef0a36383214ec0031e590a2e0018f5284a7002c007423180d209940b241ad9e8608c47a780411942005c0d68f6100ee0f241458e2d039a094c7b5428b9e8608c47a7804119420f2400b80770516081c01588ad07fe3d9a145c2311e8606b47b0803b012e34ec1458ee284a700ac0168207016e3a32118c231026107be20081e511ca07ba118c0011e9d06b60018f4e826306b479e8131090e3d62098cf4900a2326c00b82d50e921d14814846b09561f041038131028906b60d68f54839b12243a3412f825e0b520d6c0031e91068e7aa83ff1ebd05ae2428292801b0a840d6804f03820a8414e800b00b600340088009005208c40d1823d1b7237346278d871af20b040c78522801b0a74007806301fe00340e68db91b9a313c6c3816b1af10736031829d0506173c0e6405b80b600fc0d784be839b094c13381cd005a363a129c4851b1907361338f29005a094a0d1c09f053a002c0078027046208ec1378283034600b41e48d8f006a33920d1c1a304ce00040e641a39bda33c41e481a28527363c7948d8a835b0a840058dd90546008c124888513e605a44dd829313c605c45cf81ad034a053c086c49f0b5e0432151cdc9053a0a8c16d8dbb114e3672151c4870e5505a6124816911090a8614e8df11bbe374c24380011bea314c6f442538002362a103cda9040e36b46d5804118960a741298daf002e0f243138d96853f000c6ee429d9b6607ce6fb8ddd1ba2000c6f7804f1b22370c0598da482ff0014129409b826a3622002c09b000a000c0058ddf0cba06ac431886f03d6133c13781f302fe08f403f82c1025204d40d987db0fa90a666ed8dc9006a33b204dc0031b92094c13b8dd70016377c08880d50a1633b4064809a84ef000c298800b0222377a08ac00b0229094e0018daa8227044c1ea8253086e09dc583429790de145c05882c90a2e00dc11e4277833e130408d40d581aa09dc0bf81f3848e07ca0bfc8f10eea033632e802715a604e411b81b512e501b603680cc822f045c25e817e8173007405c4295897a06120d6c93b173e) (ReplayFast.packedGroup 6 0x24005812913e60924011801900be08f408980ea8013008400480031fa60364786848106020b6c4538f868043002c0018f870042027c030803309020ee4033c2db114e3c32019c00300ee0a2c786850b13f2229a005c00b0012064c0018fd30326000c010809f004e094c031825f000a03ec04a402180063eb2005c02704be000c1248021047a031409680eb024900260018009001600cc124823d04fe0734092817b00420062019c00b001203b414b851704a600cc03384c90cca0a2c03c807b0642020c2d7881f0c9e0262041c003087a2be203cc0ed00ce1324072826f00160a2c28b8665097a00cc004825300c60a5c1cb800300f2207c0d88af9087a02ac0a182c1017101e600480ed04a600cc0058067099212f445b807f01e6031c0414067801609fa019c00b04fe09f407684c901c9002e019808d0012094c0058079053601fc13e8a3d10ee019c19b886280f3002c437808500f228f40ce833880f302140058033011a0024043823f04760a5c15e825300fe01e40ef85370b062b0a03cc147029e05dc4f382150b4e01e2043c00b0012094c046884a810b0a6c005800904a602344258876801700cc046877b0642002c010808502ce14dc2d385810b062be2042c77b011a00cc190800b0042004c12f808e8017097c14b851704d6021c0c282b70132002c4428084813309ac15e81db069d00ce046877b0012000c2bf803304a619e419083730ab20a5c135834f057a002a047c1d3014d00ce00180330012094c046857f0a2e1994561807e811b002429585250132023412480fd024208f40bd8018811b026423886190a4a14ac025877b0012000c1ea80ab0026145c25e886f04a6083407286650422031c04783eb021609bc21f800904a6018c1908003019e1f54160823d045e08ac07780f9018602346ef40c3904620943f9881d104e13bc2a482170af60d74196408d843a030c4d3896b134a266c4cb86690af2174c046819681f3000c0bc8a1b15462ac42e98fde81df000c14c8995153a030c40b40ab80060f54190804b00120d64437820d0216033c09d8ca91a8603c440b40998a56026413780e481330c84295804b0ef6142c004819b090202ac14b85170236094c106866504220bd403183ed0bbe062c11082bd027e179c160834f04ba03bc3ea80a5013e0262077c0031fce3f947ce80cf02c902ae025850b0012004c1068019023e03ba041c0ab010503be009800308ca033c150813b0c4a0622072c29b140900260118008802301a46764009804e0024008884504fa039419b8ac2802300440018f870202377a053c0030136029c07c40ed8026000c7c340a78026000c7ce81551ee1002e005822f047900ce0098f868017000c12182cf045e08d407580ed108a00cc0928211001500ce11a825300c608bc42282f1057e0d1c11281b505820abc00180a7000a18ec298824b01de3eb40198fd281df000c7f04033800600cc077871900560aa465440a7845e08ec13788450582000c7c380031fce029c6ef40ed8b4a132416640eb82f60bd203cc0eb01da01e4349410785ba417a080c10106223f9a080c06f05f603ee0158cc881f3000c0098f7e81c7000c0848f50817f000c7a84099844e09e420289fc80cf019c0cd407d8b5a14dc0e6407580f603f4338810301f222fc087406b914e0512010c0270131006612489f3047a12d44ec401380ea00640258003002601ac00c83dd00ea02fc676802f00de01f4124802304a604dc18780e304720084092818d114e08f436482c1167d038e3dd8a0280fb004c001806b00ea01f404f8d4c80fb000c009806b1a420c3c03780bf005e01d43428a03203609bc6af81d900f901ae0328019802601ac00c80031a9a02fc03a825f0006038c03580191f5637247d480fb01aa3eb207dc0031f5e190477b851f03b9038e035801900063e92035c00304a2097c14440198032051405f8003003201d40098d5904be375c017806b013e20ca035c0270006092412989f3047a04dc13785be803301d400c802304a628f403f8075049208f416089f304de28f4001806b01aa02e606787d480d707ec7864019802601d405f8003003230dc035825f026901ae04f800301de331200cc075013e004c05f802d003201ac04a80750006041a04ac00301de03547f0407d8006033c17c406b800603bc6ae4019800e4024001825f125e3572009c003012a01f400981151f49004e04a80031f5201f40408075017e02e40bf801300d632dc00c81710331025600d806900fa01d405f8003022a025405c817f005e1a240d086ff1f9e21a466040b984fa2b0c14d865d10ed0256001848502b60ebc240840501b23f3a03ec00300fa01a403a80bf1f5e3f8c067801b04ca274c4fa802f058228046f0407d80ea02fc03e8311012a01d4025831100ea02fc00180b9005e0a7c6ed8405054502e600d8069000608244e988a704ca3c2204ac0810006012c4378dc902da3ea477b83211f5607b4132864112d6058c4d2407d80fa025400180b91f5607e47d440b980ea0c4405f8003075e040437f8717055608041bd82af198a0974442409580ea02fc04080031f5e0bf44f9826f04323f8a03ec0031faa000c03483111f4a01f438a82651f9d01f6157807d1c9e0ac47e8407d862200a40e88fce80eb01d405f800300fa01ec04a802d02fa))) (q (q (ReplayFast.packedGroup 6 0xad40d68159040e0ac40af8182801b000c00383f4800b000c0038f3f079e000c003800900160e6c0288c9d1e7e02247b181a3000a22e2005c00100133b6c0038e2500120ac40d6400980060c3c0038e251e963cec244801d0dde0aac09887170e321afc05e902100f634ca003c0090052004416b8013001a032400f80070066027c6a18ca91b7603c401586810d46079c7c14007800e00a400882d7001a007c009830f001632dc6a68dc901ce04ac7d4400b800e003400f80130052008461b800b198900860108007003e002404f8013001a03241d340218052004416b8007001a004c676800b1bb500460018013003e03740088007001a007c009851b004200cc6a18ca906a20792010c0110026001c0068009019200a418780371a9a02cc6888021114e243441582bd0dbe015c2b24037800e0c3c008851b00260bb47d480070a36002407481ca8023001c006801300523e946ac8f7f00163f3a003c00d002600a4003801105ae0942003c00300263c1c00f8009006e027c0098029000e0b5c64483c91b3a00ac0ea8f0a800f007c0098c89003e002401b809f007a001c8048013001a075c1268d20807b003400f801300123c34644814500560bfc5b18d9c802301bc008403780263bda019c0131ee10036001801f0052003401082df057a076c135819f04be095411b849f0b5e156c05a4021852e0022006c01f00260084006825f013500860148397057a076c16c400d80060084004803d006e007c0098029108a010c1718237001a09741348139007e0b940d3830509020b0403780331ef61ef477b404380120aec142403f800600a41b382c303ea053201ec29b001100ce04f8033110e0edc3a48a871b3900ce6098b7706b21faa010c021007a00a41178032807b002411d80090052008401982bb05be00f41b78284807b002413d82048067000c0a6870d028d008600f803f0011007e0098009005209244f9872503220dbc0108139110a0af402980b10406007c02e81a5027a0272010c00913e604a4124801300be0694010402584ca00d420285c3049d00860018249005221bc51e81c7057a22144f1810d04a9004e0e08009004a000c0048097002600cc17480211ef63c047de84251f6d00ce0018009052e21bc16f82bd03b609ac0cf8255093e16bc2ad8934802f005c07a401380120ba404b80330026010c01e804d809a10946f4802b19a501366d3802b1925010e00980090066027c15c80630d12099c453803d1e4d004e00180090066027c04b82b900c6010c0098689114e00f478f4043800600f466d40338006025c004803b008600cc01e8f9680873bd401ec04f004100ee0d9804f1b8a00ac65940338012027c17482b900c6099c34684831f1d0086437805b00660e3416f8020806721bc1b3803a804300a401080db01620af407f4025857200040f44021872e09b41794017805a06da009c003001200ac0168d8d009e37c2004c00903de00240098021004a005c0198077020a22ba00bc017037100ce00983ff001200847708025073a06b2012c003008201dc1ee8c9d1a6e025c103802b03460a52010c0030026002400d8069004204c420080250fae00b40c180491ec609cc0d64025800600240108051026206e464e402180020022009cf2b00263b640048001026234c40fe830f0a3600661768f408027000c00481fd000204c4020801300b23b6428d830f012e081c0128c971e8a19740ac818305de1b6436d86a9058e07140ab81ed007a1a1c20f864500d9004e76c80431e8100260098d3305d200240d6401380523cb479d8edb1e9a002e1878265043e0742004c0031e76048c7a54005805600b410380b70305000e00480050066081c03780031e9a3cec712801d00163cb40098141148a142c24081bb026207ac0d780a3035900260018009000a3d42004c005003200140d680030012004c0a0850b004204c408181eb009a06bc18782311a6500861ee8021002500ce00480130066002412f8013000a000c01180291ea2133c52281410356154c40f80d7083a0c72026c00500063b6a019c2d700430014071401980063d32005c005017d002614e8005800a097c0048005004e002c168817302c201340308019048a00dc12980330042001403280090006035200cc061009a00240028027001605cc0b082cb05a2006411b839900660d0c066802080c30024048800b059601341708005004e05841688003049203f4092801f019a01f2026c00900160b2c1688005009a05a415e80d2809b0024002809100160b2c168810705be0a12005c0090122004c002872500c2059c081800301360134143816d01aa0d6419082750a6e002c145809f023901860048091000a004c01388f1009a0a1c0b68003013608f41238245006e2b4c09c832103a60d6400390090066193c00583b700ea120429b828a8043001433c802104fd00ce00285af03c20b1449a4021800a19e4488828a8033009c165817305d5001600280090122012c00980031f06350c7bf80191f1207c4775401982ea0022002c0090122004c001801903d6001403f81291f06350c7b8808b1951006600480910026000c7c18f891f0a19046a180191ee227cc13781f68033000c7c48d4319523e147c1813b1ee21014320837915ba073a005c0131d263ba40528db91efa3ddc1468f788013) (ReplayFast.packedGroup 6 0x3400480070426005400c83ff076a0b6c0388c8d0037229c6564019800631546df8cf100ca378c6d0828f05b6229a00bc009000e0034109800300de3334015814510663e2a00ac00300d200d402a8265080a09bc2f383b50e861a8c3a980930002178c20f89f7007100260008007001a005410981e30012122444a803b002e0134169816a801300246bb4015800e003400a800900de084c6318e0f00561a3424180011c6d0056003800d042600541098fa1005e00ac05688a718e60b4c649401789120a940568c5300d50056037803b112900460098005000e003411e8247002e003c002800b0026000c11f826f000e00341098019002201bc00d8015008a0d24132802f05020724032892102890056037823f04de00740a4800300de008466b8c6b18fe09940178f1d002a019400f402180de084c13387af06c22d6c07b86c10d1e1c643d58c81056221d44d4825b04c2098c2fd835301a100760018213003a320c637842d19b1007603781488037000c0378213035206cc54387490036099c71e80e11961006e001806f029232b2008c0030032001c00681f30b9e004400d8c4d090a361200dc00900060ac400e82650036019414984850505007662b83d91b1d006e61483d919c90046031806904a6009c1c98c2919ca00446744019800608f400384a5047e09bc0068213003207cc2e7801b00c601a41298027045a08a41c98b0319d1006e00182570dfe0b6c49882d518a90066001821300de257412b802f005603dc37f80ad18fd005e00782e70176422c10840138026001200ac0031a26121461d400d8382003a005c00700060014005800f0196000c006800f0082086c65d8f7501be229c77d400b80160024719400b800a005400c800b00320034212804f1e010056002800d0036005c749800f005a00542578ee8802f006c00280150062003403b800b084a143400b86850d7a39dc0c781511dfd006e002800d0036329c0078425190d006e00683dd00a2003a006c00d004100667bd804f001d003600c800d0016013c7db400d8006006c00c8fb11f6a3a8c003800b0012003428681c280373edc00cc0010015004e286800e800b004c0028f2a8027004c00c8023003a006a011c0230037001400d40238912003c0208271000a3b5c64a8d2f075200ac013820b040d004e00981308033000c00c402180263dca00fc00319ae0ffc666401b800e388200cc0051e61004e000800f801e000c00f400f801e004c00c800b1f05006600d801907fe08cc010400f801e00860058eea8037001c00d401f80163e0200dc00b1c69003e001801907ba003c0398007001606a4654801b029236ea00dc00b00963cb200cc00b1ee1003e007801380163dfa007c00f0046094c03180fd13e609bc0058d431ee200947c1400f80163cb2006c007000a002c0578249025227cc392820f0b3e1e9402f400b801601cc0378077001a001403181290012003c6ce4011856204ba007c003108a2d8c02582411f4a33047e680471d5d0036005800500ee01bc7e9804b1bbd002e001800b001a00140048fdb1f5a122403382d4801b000c004800519923f6c3928fad1fca0b04007400b80120014006801d0016122400881531376092400983b70772006c2238b19163a0e9400c890d1911006e00680090016004c07040198012122447c846b0a8202a2009c005002226ec124824705a60034004800b0912001c3a2902908d612ac09981868023004c008800d0012002c00c809b0792045a00cc0190e2e004c0068009001612240028a0102ea0b044b184851d7100660098011001a00240058489003a0b6c4e3832f076d004e008800d0012002c244801d000a31ec66382b102be3144025817519820c346654011801a0024005800513e61c9413782c10faa0c3c785800f803a148c153814a8017000c0068009000a003c758801119861c9451e8fd90582002c6ec40118006003c004800d003a001417b889f05f5003e0018009001a00740028b63137607fc6ec824904de330c01581c91e0d00360018fa7001a3ebc0048fab055a3ea2006c009000a001c0ba8dc9001a092439289bb10de0a6c7d582cb1d420ac424580cd0472057a006c00502ea37240048007049632dc01586850f263eac158848b0445002e01782908013000c006800b0382001400480070a1a003c72d8c691c8635f4037802b04ce397a007c003000a002c286800d0382001c0078c6b1afe028470b400f80ee0014005850d001a070421280071c2235cc62f83c9005622b41ff8e18801b000c00581c1000a0024003809f1c86086c2128e10801700240038e4f0016092c003800503f6384a005c0070012393c0028077001a35ec51e8c671cae2d8c701802d001500360068004801300140038001009635ec004800d801a001c015802f18ce380c12489bb1cad0036003806f000a002e34488a71c2500260008007049603f411c40058006001c0048005035e002c0fe8e230002049c188813100a2325c00680191a610036013820b040e00ac0ae81ac801700240e08003001a007400281af0012002c098807707f632740d18f630092056c0c1400d8012001c006800f03dd0036109801b041e33e2002c009001604c4002800d002209c4028807718a6327c69c8027041605241034011800e388c004800d000a002c02880891e8a)) (q (ReplayFast.packedGroup 2 0x541e283c1077e060420f8019002e020413284050f9600044378ccd082e042c49f88930b8620a406089b68033000c1e48c54802f000c003800d001200541e2801900ca0efc20f821300de005c1ff89f70fae1d5c015801b0231006600183c9187500560048007001a084c00a8019003a000400b401d8006) (ReplayFast.packedGroup 1 0xf000600140058013002200040048007001a084c6f68cd71f2601bc01588331e3500060018009001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29033 : (runProg 6 (evenMask 217) (s29033,get4 s29033 0) p29033).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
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
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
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
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [15] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6213 := (m.poolC false [9, 53] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 53] [63] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6677 := (m.poolC false [53, 57] [15] 0 0 (by decide))
  have Z6679 := (m.poolC false [53, 57] [63] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 60] [15] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h52 h57 h67 h77 h82 h85 h89 h114 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u118 := (R u114 (R u113 (R u82 Z2555 82) 113) 114)
  have u122 := (R u114 (R u113 (R u82 Z2557 82) 113) 114)
  have u98 := (R u114 (R u113 (R u82 Z2558 82) 113) 114)
  have u55 := (R u52 (R u51 (R u49 Z2576 49) 51) 52)
  have u59 := (R u52 (R u51 (R u49 Z2577 49) 51) 52)
  have u35 := (R u52 (R u51 (R u49 Z2578 49) 51) 52)
  have u19 := (R u52 (R u51 (R u49 Z2579 49) 51) 52)
  have good : Claims4 f s29033 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4789,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z746,Z5394,Z746,Z746⟩,⟨Z1931,(R (R Z6582 u35 35) u118 118),Z1931,Z1931⟩,⟨Z3032,(R Z7178 u98 98),Z3032,Z3032⟩⟩,⟨⟨Z247,Z4956,Z247,Z247⟩,⟨Z1201,Z5669,Z1201,Z1201⟩,⟨Z2136,(R Z6774 u118 118),Z2136,Z2136⟩,⟨Z3321,(R (R Z7304 u77 77) u122 122),Z3321,Z3321⟩⟩,⟨⟨Z379,Z5068,Z379,Z379⟩,⟨(R u96 Z1457 96),Z5871,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2280 112),Z6909,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3525,(R (R (R Z7451 u59 59) u77 77) u98 98),Z3525,Z3525⟩⟩,⟨⟨Z557,Z5243,Z557,Z557⟩,⟨(R u32 Z1631 32),Z6206,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2429 112),(R Z7050 u122 122),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3739,(R (R Z7698 u35 35) u89 89),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4855,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u112 (R u96 Z819 96) 112),Z5461,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1998 u35 35) u55 55),(R Z6685 u118 118),(R (R Z1998 u35 35) u55 55),(R (R Z1998 u35 35) u55 55)⟩,⟨Z3108,(R (R Z7216 u19 19) u89 89),Z3108,Z3108⟩⟩,⟨⟨Z283,Z4981,Z283,Z283⟩,⟨(R u96 Z1245 96),Z5713,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2184 u98 98),(R (R Z6815 u19 19) u122 122),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z3372,(R (R Z7353 u35 35) u98 98),Z3372,Z3372⟩⟩,⟨⟨Z472,Z5105,Z472,Z472⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5998,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨Z2316,(R (R Z6937 u35 35) u77 77),Z2316,Z2316⟩,⟨Z3568,(R (R (R Z7480 u77 77) u118 118) u122 122),Z3568,Z3568⟩⟩,⟨⟨Z600,Z5264,Z600,Z600⟩,⟨(R u96 Z1653 96),(R Z6282 u122 122),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2471 48),(R Z7075 u77 77),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3830,(R (R (R Z7730 u59 59) u89 89) u122 122),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z154,Z4914,Z154,Z154⟩,⟨Z989,Z5545,Z989,Z989⟩,⟨(R u48 Z2032 48),(R Z6729 u59 59),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3163,(R (R Z7248 u35 35) u98 98),Z3163,Z3163⟩⟩,⟨⟨Z308,Z5005,Z308,Z308⟩,⟨Z1360,Z5745,Z1360,Z1360⟩,⟨Z2224,(R Z6848 u35 35),Z2224,Z2224⟩,⟨Z3420,(R Z7375 u59 59),Z3420,Z3420⟩⟩,⟨⟨Z501,Z5158,Z501,Z501⟩,⟨(R u96 Z1549 96),Z6070,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2350 48),(R (R Z6982 u89 89) u98 98),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3633,(R (R (R Z7592 u19 19) u98 98) u118 118),Z3633,Z3633⟩⟩,⟨⟨(R Z643 u9 9),Z5303,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z6340 u77 77) u122 122),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u52 (R u51 Z2633 51) 52),(R (R Z7123 u89 89) u118 118),(R u52 (R u51 Z2633 51) 52),(R u52 (R u51 Z2633 51) 52)⟩,⟨Z3870,(R (R (R Z7760 u98 98) u118 118) u122 122),Z3870,Z3870⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4935,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u21 Z1099 21),Z5623,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u112 Z2076 112),(R Z6751 u19 19),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u119 Z3252 119),(R Z7270 u59 59),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z342,Z5034,Z342,Z342⟩,⟨(R u32 Z1419 32),Z5813,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2241,(R (R Z6881 u59 59) u122 122),Z2241,Z2241⟩,⟨Z3449,(R (R (R Z7418 u19 19) u77 77) u118 118),Z3449,Z3449⟩⟩,⟨⟨Z529,Z5199,Z529,Z529⟩,⟨(R u32 Z1580 32),(R Z6136 u35 35),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2388 112),(R Z7008 u35 35),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3680,(R (R Z7615 u19 19) u122 122),Z3680,Z3680⟩⟩,⟨⟨Z717,Z5356,Z717,Z717⟩,⟨(R Z1893 u33 33),(R Z6506 u89 89),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),(R Z7144 u35 35),(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩,⟨Z4744,(R (R (R Z7789 u35 35) u59 59) u118 118),Z4744,Z4744⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4811,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z768,Z5414,Z768,Z768⟩,⟨Z1946,(R (R Z6596 u35 35) u59 59),Z1946,Z1946⟩,⟨(R (R Z3047 u115 115) u121 121),(R Z7183 u118 118),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z261,Z4968,Z261,Z261⟩,⟨(R u32 Z1215 32),Z5683,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2145,(R (R Z6784 u35 35) u77 77),Z2145,Z2145⟩,⟨Z3325,(R Z7325 u19 19),Z3325,Z3325⟩⟩,⟨⟨Z391,Z5072,Z391,Z391⟩,⟨Z1476,Z5950,Z1476,Z1476⟩,⟨(R u112 Z2287 112),(R Z6915 u59 59),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3533,(R (R (R Z7456 u35 35) u77 77) u118 118),Z3533,Z3533⟩⟩,⟨⟨(R Z563 u67 67),Z5249,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1639 32),(R Z6226 u59 59),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2433 112),(R Z7059 u35 35),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3759,(R (R Z7704 u35 35) u89 89),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4872,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z921 82),Z5480,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨(R u119 Z2006 119),Z6713,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z7220 u19 19),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z291,Z4991,Z291,Z291⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5722,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2188 u98 98) u122 122),(R (R Z6830 u35 35) u89 89),(R (R Z2188 u98 98) u122 122),(R (R Z2188 u98 98) u122 122)⟩,⟨Z3384,(R (R Z7359 u98 98) u122 122),Z3384,Z3384⟩⟩,⟨⟨Z477,Z5126,Z477,Z477⟩,⟨(R u32 Z1521 32),Z6030,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2329,(R (R Z6943 u77 77) u122 122),Z2329,Z2329⟩,⟨Z3575,(R (R Z7487 u77 77) u122 122),Z3575,Z3575⟩⟩,⟨⟨Z612,Z5268,Z612,Z612⟩,⟨(R u96 Z1657 96),(R (R Z6308 u77 77) u89 89),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2475 112),(R (R Z7097 u19 19) u98 98),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3847,(R (R (R Z7736 u35 35) u98 98) u118 118),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z178,Z4923,Z178,Z178⟩,⟨(R u82 Z1018 82),Z5588,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u48 Z2045 48),(R Z6733 u77 77),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3181,(R (R Z7254 u98 98) u122 122),Z3181,Z3181⟩⟩,⟨⟨Z319,Z5013,Z319,Z319⟩,⟨Z1394,Z5749,Z1394,Z1394⟩,⟨Z2228,(R (R Z6854 u35 35) u59 59),Z2228,Z2228⟩,⟨Z3428,(R Z7381 u59 59),Z3428,Z3428⟩⟩,⟨⟨Z507,Z5176,Z507,Z507⟩,⟨(R u96 Z1559 96),(R Z6094 u59 59),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2360 48),(R (R Z6989 u89 89) u122 122),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3641,(R (R Z7597 u19 19) u35 35),Z3641,Z3641⟩⟩,⟨⟨Z677,Z5308,Z677,Z677⟩,⟨(R u52 Z1834 52),(R Z6348 u77 77),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 Z2646 52),(R (R Z7128 u35 35) u98 98),(R u52 Z2646 52),(R u52 Z2646 52)⟩,⟨Z3874,(R (R Z7767 u98 98) u122 122),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4940,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u82 Z1133 82),Z5629,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6756,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7276 u59 59),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z349 u67 67),Z5044,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1426 32),Z5820,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2248 48),(R Z6890 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3456,(R (R (R Z7434 u77 77) u89 89) u98 98),Z3456,Z3456⟩⟩,⟨⟨(R Z533 u9 9),Z5209,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u96 Z1600 96),(R Z6158 u122 122),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2401,(R Z7019 u122 122),Z2401,Z2401⟩,⟨Z3701,(R (R (R Z7625 u19 19) u59 59) u118 118),Z3701,Z3701⟩⟩,⟨⟨Z723,Z5363,Z723,Z723⟩,⟨Z1899,(R Z6532 u89 89),Z1899,Z1899⟩,⟨(R u52 Z2853 52),(R Z7150 u59 59),(R u52 Z2853 52),(R u52 Z2853 52)⟩,⟨Z4761,(R Z7798 u118 118),Z4761,Z4761⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z4841,Z35,Z35⟩,⟨(R Z774 u77 77),Z5440,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1959,(R Z6622 u59 59),Z1959,Z1959⟩,⟨Z3052,(R (R Z7192 u77 77) u98 98),Z3052,Z3052⟩⟩,⟨⟨Z267,Z4972,Z267,Z267⟩,⟨(R u32 Z1221 32),Z5691,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2157,(R (R Z6790 u77 77) u122 122),Z2157,Z2157⟩,⟨Z3331,(R Z7331 u19 19),Z3331,Z3331⟩⟩,⟨⟨Z405,Z5078,Z405,Z405⟩,⟨(R u21 Z1484 21),Z5966,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2306,(R Z6923 u35 35),Z2306,Z2306⟩,⟨Z3555,(R Z7461 u77 77),Z3555,Z3555⟩⟩,⟨⟨Z575,Z5256,Z575,Z575⟩,⟨(R u96 Z1645 96),(R Z6244 u19 19),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2437 112),(R Z7065 u122 122),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3763,(R (R Z7710 u59 59) u89 89),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z141,Z4898,Z141,Z141⟩,⟨(R u114 (R u82 Z925 82) 114),Z5506,(R u114 (R u82 Z925 82) 114),(R u114 (R u82 Z925 82) 114)⟩,⟨Z2016,(R Z6718 u19 19),Z2016,Z2016⟩,⟨Z3141,(R Z7226 u19 19),Z3141,Z3141⟩⟩,⟨⟨Z295,Z4996,Z295,Z295⟩,⟨Z1317,Z5730,Z1317,Z1317⟩,⟨(R (R Z2210 u35 35) u59 59),(R (R Z6836 u89 89) u122 122),(R (R Z2210 u35 35) u59 59),(R (R Z2210 u35 35) u59 59)⟩,⟨Z3393,(R Z7363 u35 35),Z3393,Z3393⟩⟩,⟨⟨(R Z484 u9 9),Z5140,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u32 Z1531 32),Z6040,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2338,(R (R Z6961 u19 19) u98 98),Z2338,Z2338⟩,⟨Z3614,(R (R Z7581 u19 19) u89 89),Z3614,Z3614⟩⟩,⟨⟨Z617,Z5272,Z617,Z617⟩,⟨Z1730,(R Z6318 u77 77),Z1730,Z1730⟩,⟨(R u112 Z2479 112),(R (R Z7102 u19 19) u118 118),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3859,(R Z7741 u98 98),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z184,Z4927,Z184,Z184⟩,⟨(R Z1040 u116 116),Z5603,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u112 Z2061 112),(R Z6739 u35 35),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3207 u122 122),(R Z7258 u35 35),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z323,Z5020,Z323,Z323⟩,⟨Z1404,Z5771,Z1404,Z1404⟩,⟨Z2232,(R Z6860 u122 122),Z2232,Z2232⟩,⟨Z3436,(R (R Z7395 u59 59) u122 122),Z3436,Z3436⟩⟩,⟨⟨Z511,Z5186,Z511,Z511⟩,⟨Z1572,(R Z6110 u77 77),Z1572,Z1572⟩,⟨(R u48 Z2364 48),(R (R Z6996 u98 98) u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3663,(R (R (R Z7603 u19 19) u35 35) u59 59),Z3663,Z3663⟩⟩,⟨⟨Z692,Z5327,Z692,Z692⟩,⟨(R (R Z1865 u98 98) u116 116),(R Z6422 u19 19),(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨Z2750,(R (R Z7134 u98 98) u122 122),Z2750,Z2750⟩,⟨Z3878,(R (R Z7773 u35 35) u122 122),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4944,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u21 Z1151 21),Z5647,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2110,(R Z6762 u59 59),Z2110,Z2110⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7290 u59 59) u122 122),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z354,Z5057,Z354,Z354⟩,⟨(R u96 Z1440 96),Z5848,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2259 48),Z6894,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3464,(R (R (R Z7439 u77 77) u89 89) u118 118),Z3464,Z3464⟩⟩,⟨⟨Z539,Z5217,Z539,Z539⟩,⟨(R u96 Z1604 96),(R Z6176 u77 77),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2405 48),(R (R Z7034 u59 59) u122 122),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3708,(R (R (R Z7688 u35 35) u89 89) u98 98),Z3708,Z3708⟩⟩,⟨⟨Z737,Z5373,Z737,Z737⟩,⟨(R Z1919 u97 97),(R Z6542 u98 98),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2958,(R Z7156 u59 59),Z2958,Z2958⟩,⟨Z4772,(R (R Z7810 u59 59) u118 118),Z4772,Z4772⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4850,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u48 (R u32 Z793 32) 48),Z5455,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1974 u118 118),(R Z6648 u59 59),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R Z3099 u116 116) u122 122),(R (R Z7197 u77 77) u118 118),(R (R Z3099 u116 116) u122 122),(R (R Z3099 u116 116) u122 122)⟩⟩,⟨⟨Z276,Z4977,Z276,Z276⟩,⟨(R u96 Z1236 96),Z5706,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2162,(R (R Z6809 u19 19) u35 35),Z2162,Z2162⟩,⟨Z3339,(R Z7346 u89 89),Z3339,Z3339⟩⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z5095,(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),(R Z5993 u35 35),(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨Z2312,Z6931,Z2312,Z2312⟩,⟨Z3561,(R Z7467 u77 77),Z3561,Z3561⟩⟩,⟨⟨Z590,Z5260,Z590,Z590⟩,⟨(R u96 Z1649 96),(R Z6258 u35 35),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2460 48),(R (R Z7071 u77 77) u89 89),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3816,(R Z7717 u89 89),Z3816,Z3816⟩⟩⟩,⟨⟨⟨Z149,Z4905,Z149,Z149⟩,⟨Z967,Z5538,Z967,Z967⟩,⟨Z2021,Z6723,Z2021,Z2021⟩,⟨(R Z3155 u117 117),(R Z7241 u89 89),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z299,Z5001,Z299,Z299⟩,⟨(R Z1333 u18 18),Z5738,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨Z2217,(R Z6840 u98 98),Z2217,Z2217⟩,⟨Z3399,(R Z7369 u35 35),Z3399,Z3399⟩⟩,⟨⟨Z491,Z5144,Z491,Z491⟩,⟨(R u32 Z1535 32),(R Z6058 u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2346 u77 77),(R (R Z6966 u19 19) u118 118),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3618,(R (R Z7587 u19 19) u89 89),Z3618,Z3618⟩⟩,⟨⟨Z628,Z5284,Z628,Z628⟩,⟨(R (R Z1737 u33 33) u50 50),(R (R Z6329 u77 77) u118 118),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2483 112),(R (R Z7118 u89 89) u98 98),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3864,(R Z7747 u98 98),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4931,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z5611,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨(R u112 Z2070 112),(R Z6745 u122 122),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3235 u55 55),(R Z7264 u35 35),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z334,Z5029,Z334,Z334⟩,⟨(R Z1409 u89 89),Z5801,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2237,(R Z6866 u122 122),Z2237,Z2237⟩,⟨Z3443,(R (R (R Z7413 u19 19) u77 77) u98 98),Z3443,Z3443⟩⟩,⟨⟨Z519,Z5195,Z519,Z519⟩,⟨(R u32 Z1576 32),(R Z6126 u89 89),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2378 112),(R Z7001 u35 35),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3670,(R (R Z7609 u19 19) u122 122),Z3670,Z3670⟩⟩,⟨⟨Z697,Z5344,Z697,Z697⟩,⟨(R Z1869 u116 116),(R (R Z6494 u89 89) u98 98),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u119 Z2821 119),(R Z7138 u35 35),(R u119 Z2821 119),(R u119 Z2821 119)⟩,⟨Z3885,(R (R Z7779 u35 35) u122 122),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4949,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1191,Z5653,Z1191,Z1191⟩,⟨(R Z2131 u97 97),(R Z6769 u98 98),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3317,(R (R Z7298 u35 35) u77 77),Z3317,Z3317⟩⟩,⟨⟨Z360,Z5063,Z360,Z360⟩,⟨(R u96 Z1450 96),Z5865,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2273 112),(R Z6904 u19 19),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3519,(R (R Z7445 u77 77) u98 98),Z3519,Z3519⟩⟩,⟨⟨Z545,Z5237,Z545,Z545⟩,⟨(R u96 Z1608 96),(R Z6194 u98 98),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2409 48),(R Z7043 u98 98),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3719,(R (R (R Z7694 u89 89) u98 98) u122 122),Z3719,Z3719⟩⟩,⟨⟨Z741,Z5377,Z741,Z741⟩,⟨Z1924,(R Z6568 u98 98),Z1924,Z1924⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7172 u59 59),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,⟨Z4776,(R (R Z7825 u59 59) u118 118),Z4776,Z4776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4801,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z747,Z5397,Z747,Z747⟩,⟨Z1934,(R (R Z6583 u35 35) u118 118),Z1934,Z1934⟩,⟨Z3035,(R Z7179 u35 35),Z3035,Z3035⟩⟩,⟨⟨Z250,Z4957,Z250,Z250⟩,⟨(R u32 Z1203 32),Z5671,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2138,(R Z6776 u122 122),Z2138,Z2138⟩,⟨Z3322,(R (R Z7322 u19 19) u98 98),Z3322,Z3322⟩⟩,⟨⟨Z380,Z5069,Z380,Z380⟩,⟨(R u96 Z1458 96),Z5883,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2281 112),Z6910,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3528,(R (R Z7452 u77 77) u98 98),Z3528,Z3528⟩⟩,⟨⟨(R Z559 u67 67),Z5244,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1635 32),(R Z6213 u118 118),(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2430 112),(R Z7053 u77 77),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3741,(R (R (R Z7700 u35 35) u89 89) u118 118),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4856,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u112 (R u96 Z822 96) 112),Z5476,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1999 u35 35),(R Z6686 u118 118),(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨Z3109,(R (R Z7217 u19 19) u98 98),Z3109,Z3109⟩⟩,⟨⟨Z286,Z4983,Z286,Z286⟩,⟨(R u96 Z1247 96),Z5717,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2185 u122 122),(R (R Z6816 u19 19) u59 59),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3375,(R Z7354 u98 98),Z3375,Z3375⟩⟩,⟨⟨Z473,Z5108,Z473,Z473⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z6002,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨Z2319,(R Z6938 u77 77),Z2319,Z2319⟩,⟨Z3569,(R (R (R Z7481 u59 59) u77 77) u118 118),Z3569,Z3569⟩⟩,⟨⟨Z605,Z5265,Z605,Z605⟩,⟨(R u96 Z1654 96),Z6290,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2472 112),(R (R Z7077 u77 77) u118 118),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3831,(R (R Z7731 u89 89) u122 122),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z158,Z4916,Z158,Z158⟩,⟨(R (R Z1010 u18 18) u19 19),Z5546,(R (R Z1010 u18 18) u19 19),(R (R Z1010 u18 18) u19 19)⟩,⟨(R u48 Z2035 48),Z6730,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3165,(R Z7249 u98 98),Z3165,Z3165⟩⟩,⟨⟨Z309,Z5006,Z309,Z309⟩,⟨Z1363,Z5746,Z1363,Z1363⟩,⟨Z2225,(R Z6849 u35 35),Z2225,Z2225⟩,⟨Z3424,Z7376,Z3424,Z3424⟩⟩,⟨⟨Z503,Z5163,Z503,Z503⟩,⟨(R u96 Z1556 96),(R Z6082 u118 118),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2351 48),(R (R Z6983 u35 35) u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3635,(R (R (R Z7594 u19 19) u98 98) u122 122),Z3635,Z3635⟩⟩,⟨⟨(R Z644 u9 9),Z5304,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R Z6342 u59 59) u77 77),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u52 (R u51 Z2634 51) 52),(R (R Z7125 u89 89) u122 122),(R u52 (R u51 Z2634 51) 52),(R u52 (R u51 Z2634 51) 52)⟩,⟨Z3871,(R (R (R Z7761 u59 59) u98 98) u118 118),Z3871,Z3871⟩⟩⟩,⟨⟨⟨Z194,Z4936,Z194,Z194⟩,⟨(R u21 Z1104 21),Z5624,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z2079,(R Z6753 u89 89),Z2079,Z2079⟩,⟨(R u119 Z3255 119),Z7271,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z346,Z5035,Z346,Z346⟩,⟨(R u32 Z1420 32),Z5814,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2242,Z6884,Z2242,Z2242⟩,⟨Z3451,(R (R (R Z7420 u19 19) u77 77) u122 122),Z3451,Z3451⟩⟩,⟨⟨Z530,Z5201,Z530,Z530⟩,⟨(R u32 Z1581 32),Z6138,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2389 112),Z7009,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3684,(R (R Z7616 u19 19) u59 59),Z3684,Z3684⟩⟩,⟨⟨(R Z719 u77 77),Z5358,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨(R (R Z1894 u33 33) u53 53),(R (R Z6526 u59 59) u89 89),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),Z7145,(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩,⟨Z4751,(R (R Z7790 u35 35) u118 118),Z4751,Z4751⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4831,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z771 u77 77),Z5434,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1948,Z6604,Z1948,Z1948⟩,⟨(R (R Z3049 u115 115) u121 121),(R Z7185 u122 122),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨Z262,Z4969,Z262,Z262⟩,⟨(R u32 Z1216 32),Z5684,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2146,(R Z6785 u77 77),Z2146,Z2146⟩,⟨Z3326,(R (R Z7327 u19 19) u118 118),Z3326,Z3326⟩⟩,⟨⟨Z400,Z5073,Z400,Z400⟩,⟨(R u21 Z1481 21),Z5954,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2295,Z6916,Z2295,Z2295⟩,⟨Z3540,(R (R (R Z7458 u35 35) u77 77) u122 122),Z3540,Z3540⟩⟩,⟨⟨(R Z564 u67 67),Z5251,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1642 32),Z6230,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2434 112),Z7060,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3760,(R Z7705 u89 89),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4875,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u114 (R u82 Z922 82) 114),Z5491,(R u114 (R u82 Z922 82) 114),(R u114 (R u82 Z922 82) 114)⟩,⟨(R u119 Z2009 119),Z6714,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7222 u19 19) u118 118),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z292,Z4992,Z292,Z292⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5723,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2189,(R Z6831 u89 89),Z2189,Z2189⟩,⟨Z3385,(R (R Z7360 u59 59) u98 98),Z3385,Z3385⟩⟩,⟨⟨Z478,Z5127,Z478,Z478⟩,⟨(R u32 Z1522 32),Z6034,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2332,(R (R Z6944 u59 59) u77 77),Z2332,Z2332⟩,⟨Z3579,(R (R (R Z7578 u19 19) u89 89) u98 98),Z3579,Z3579⟩⟩,⟨⟨Z613,Z5269,Z613,Z613⟩,⟨(R u96 Z1658 96),(R (R Z6310 u77 77) u98 98),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2476 112),(R (R Z7098 u19 19) u35 35),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3848,(R (R (R Z7738 u35 35) u98 98) u122 122),Z3848,Z3848⟩⟩⟩,⟨⟨⟨Z179,Z4924,Z179,Z179⟩,⟨Z1021,Z5596,Z1021,Z1021⟩,⟨(R u48 Z2048 48),(R Z6735 u19 19),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3182,(R (R Z7255 u59 59) u98 98),Z3182,Z3182⟩⟩,⟨⟨Z320,Z5016,Z320,Z320⟩,⟨Z1395,Z5750,Z1395,Z1395⟩,⟨Z2229,(R Z6855 u35 35),Z2229,Z2229⟩,⟨Z3432,Z7382,Z3432,Z3432⟩⟩,⟨⟨Z508,Z5183,Z508,Z508⟩,⟨(R u96 Z1560 96),Z6098,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2361 48),(R Z6991 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3654,(R (R Z7598 u19 19) u35 35),Z3654,Z3654⟩⟩,⟨⟨Z678,Z5309,Z678,Z678⟩,⟨(R Z1840 u35 35),(R (R Z6406 u19 19) u89 89),(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R u52 Z2648 52),(R Z7129 u98 98),(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3875,(R (R Z7768 u59 59) u98 98),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4941,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u82 Z1138 82),Z5630,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6757,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7277,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z351 u67 67),Z5046,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1430 32),Z5821,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2249 48),(R Z6891 u98 98),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3458,(R (R (R Z7435 u35 35) u77 77) u89 89),Z3458,Z3458⟩⟩,⟨⟨(R Z534 u9 9),Z5211,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u96 Z1601 96),Z6166,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2402 48),(R Z7020 u59 59),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3703,(R (R (R Z7630 u19 19) u59 59) u122 122),Z3703,Z3703⟩⟩,⟨⟨Z724,Z5365,Z724,Z724⟩,⟨Z1906,(R (R Z6534 u35 35) u98 98),Z1906,Z1906⟩,⟨(R Z2864 u55 55),Z7151,(R Z2864 u55 55),(R Z2864 u55 55)⟩,⟨Z4763,(R Z7800 u122 122),Z4763,Z4763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4846,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z775,Z5441,Z775,Z775⟩,⟨(R (R Z1971 u98 98) u118 118),(R Z6624 u59 59),(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨(R u52 Z3066 52),(R (R Z7193 u35 35) u77 77),(R u52 Z3066 52),(R u52 Z3066 52)⟩⟩,⟨⟨Z270,Z4973,Z270,Z270⟩,⟨(R u96 Z1229 96),Z5702,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2158,(R (R Z6791 u59 59) u77 77),Z2158,Z2158⟩,⟨Z3333,(R (R Z7343 u89 89) u98 98),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z434 65),Z5090,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1485,(R Z5970 u77 77),Z1485,Z1485⟩,⟨Z2307,Z6925,Z2307,Z2307⟩,⟨Z3557,(R (R Z7463 u77 77) u118 118),Z3557,Z3557⟩⟩,⟨⟨Z580,Z5257,Z580,Z580⟩,⟨(R u96 Z1646 96),(R Z6250 u89 89),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2456 48),(R Z7066 u59 59),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3764,(R (R Z7713 u89 89) u118 118),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z146,Z4900,Z146,Z146⟩,⟨(R u114 (R u82 Z927 82) 114),Z5508,(R u114 (R u82 Z927 82) 114),(R u114 (R u82 Z927 82) 114)⟩,⟨(R u119 Z2017 119),(R Z6720 u89 89),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z3147,(R (R Z7238 u89 89) u98 98),Z3147,Z3147⟩⟩,⟨⟨Z296,Z4997,Z296,Z296⟩,⟨(R Z1328 u18 18),Z5734,(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨(R Z2211 u35 35),(R (R Z6837 u59 59) u89 89),(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨Z3394,(R (R Z7365 u35 35) u118 118),Z3394,Z3394⟩⟩,⟨⟨Z486,Z5141,Z486,Z486⟩,⟨(R u32 Z1532 32),(R Z6042 u77 77),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R Z2343 u77 77),(R (R Z6962 u19 19) u35 35),(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3615,(R (R (R Z7583 u19 19) u89 89) u118 118),Z3615,Z3615⟩⟩,⟨⟨Z620,Z5274,Z620,Z620⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6320 u77 77),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2480 112),(R (R Z7104 u19 19) u122 122),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3860,(R (R Z7743 u98 98) u118 118),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z185,Z4928,Z185,Z185⟩,⟨(R u21 Z1044 21),Z5604,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u112 Z2064 112),Z6740,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z3210 u118 118) u122 122),(R (R Z7260 u35 35) u118 118),(R (R Z3210 u118 118) u122 122),(R (R Z3210 u118 118) u122 122)⟩⟩,⟨⟨Z326,Z5021,Z326,Z326⟩,⟨Z1406,Z5776,Z1406,Z1406⟩,⟨Z2233,(R Z6861 u59 59),Z2233,Z2233⟩,⟨Z3437,(R Z7396 u122 122),Z3437,Z3437⟩⟩,⟨⟨Z512,Z5189,Z512,Z512⟩,⟨(R u32 Z1573 32),(R Z6112 u77 77),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2375 112),(R (R Z6998 u98 98) u122 122),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3665,(R (R Z7604 u19 19) u35 35),Z3665,Z3665⟩⟩,⟨⟨Z693,Z5337,Z693,Z693⟩,⟨(R Z1866 u98 98),(R (R Z6430 u19 19) u118 118),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2754,(R (R Z7135 u59 59) u98 98),Z2754,Z2754⟩,⟨Z3879,(R (R Z7774 u35 35) u59 59),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4945,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u21 Z1162 21),Z5648,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2113,(R Z6764 u77 77),Z2113,Z2113⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7294 u19 19) u77 77),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z356,Z5058,Z356,Z356⟩,⟨(R u96 Z1444 96),Z5849,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2260 48),(R Z6896 u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3510,(R (R (R Z7441 u77 77) u89 89) u122 122),Z3510,Z3510⟩⟩,⟨⟨Z541,Z5225,Z541,Z541⟩,⟨(R u96 Z1605 96),(R Z6182 u19 19),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2406 48),(R Z7038 u77 77),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3710,(R (R Z7689 u89 89) u98 98),Z3710,Z3710⟩⟩,⟨⟨Z738,Z5374,Z738,Z738⟩,⟨(R (R Z1920 u97 97) u117 117),(R (R Z6550 u98 98) u118 118),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨Z2959,(R (R Z7164 u118 118) u122 122),Z2959,Z2959⟩,⟨Z4773,(R Z7811 u118 118),Z4773,Z4773⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4851,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u48 (R u32 Z796 32) 48),Z5456,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1975 u98 98) u118 118),(R (R Z6677 u118 118) u122 122),(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R Z3101 u122 122),(R (R Z7199 u77 77) u122 122),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z277,Z4978,Z277,Z277⟩,⟨(R u96 Z1238 96),Z5707,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2166,(R Z6810 u19 19),Z2166,Z2166⟩,⟨Z3341,(R (R Z7348 u89 89) u118 118),Z3341,Z3341⟩⟩,⟨⟨Z459,Z5097,Z459,Z459⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z5994 u35 35),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2313,(R (R Z6933 u19 19) u77 77),Z2313,Z2313⟩,⟨Z3563,(R (R Z7469 u77 77) u118 118),Z3563,Z3563⟩⟩,⟨⟨Z591,Z5261,Z591,Z591⟩,⟨(R u96 Z1650 96),Z6262,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2463 48),(R (R Z7072 u77 77) u98 98),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3817,(R (R (R Z7724 u89 89) u118 118) u122 122),Z3817,Z3817⟩⟩⟩,⟨⟨⟨Z150,Z4910,Z150,Z150⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5542,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u119 Z2022 119),Z6724,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R (R Z3156 u117 117) u121 121),(R (R Z7243 u89 89) u118 118),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z300,Z5002,Z300,Z300⟩,⟨(R u82 Z1347 82),Z5739,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2218,(R Z6841 u98 98),Z2218,Z2218⟩,⟨Z3412,Z7370,Z3412,Z3412⟩⟩,⟨⟨Z492,Z5145,Z492,Z492⟩,⟨(R u96 Z1546 96),(R Z6060 u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2347 u77 77),(R (R Z6968 u19 19) u122 122),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3619,(R (R (R Z7588 u19 19) u35 35) u98 98),Z3619,Z3619⟩⟩,⟨⟨Z634,Z5287,Z634,Z634⟩,⟨Z1796,(R (R Z6330 u77 77) u118 118),Z1796,Z1796⟩,⟨(R u112 Z2484 112),(R (R Z7119 u35 35) u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3866,(R (R Z7749 u98 98) u118 118),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4932,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z5615,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨(R u112 Z2071 112),(R Z6746 u59 59),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3236 u55 55) u59 59),Z7265,(R (R Z3236 u55 55) u59 59),(R (R Z3236 u55 55) u59 59)⟩⟩,⟨⟨Z335,Z5030,Z335,Z335⟩,⟨Z1413,Z5807,Z1413,Z1413⟩,⟨Z2238,(R Z6867 u59 59),Z2238,Z2238⟩,⟨Z3445,(R (R (R Z7414 u19 19) u35 35) u77 77),Z3445,Z3445⟩⟩,⟨⟨Z520,Z5196,Z520,Z520⟩,⟨(R u32 Z1577 32),(R Z6128 u89 89),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2385 112),(R Z7002 u35 35),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3672,(R (R Z7610 u19 19) u59 59),Z3672,Z3672⟩⟩,⟨⟨Z714,Z5346,Z714,Z714⟩,⟨(R (R Z1870 u98 98) u116 116),(R (R Z6498 u35 35) u89 89),(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨(R u119 Z2822 119),(R (R Z7140 u35 35) u118 118),(R u119 Z2822 119),(R u119 Z2822 119)⟩,⟨Z3886,(R (R Z7780 u35 35) u59 59),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4950,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u119 Z1192 119),Z5658,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R (R Z2133 u97 97) u121 121),(R Z6770 u35 35),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨Z3318,(R Z7299 u77 77),Z3318,Z3318⟩⟩,⟨⟨Z372,Z5064,Z372,Z372⟩,⟨(R u96 Z1451 96),Z5866,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2274 112),(R Z6906 u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3521,(R (R Z7446 u77 77) u98 98),Z3521,Z3521⟩⟩,⟨⟨Z548,Z5238,Z548,Z548⟩,⟨Z1624,(R Z6196 u98 98),Z1624,Z1624⟩,⟨(R u48 Z2410 48),(R Z7044 u35 35),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3724,(R (R (R Z7695 u59 59) u89 89) u98 98),Z3724,Z3724⟩⟩,⟨⟨Z742,Z5379,Z742,Z742⟩,⟨Z1925,(R Z6572 u35 35),Z1925,Z1925⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7173 u77 77),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z4779,(R (R Z7830 u59 59) u122 122),Z4779,Z4779⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4802,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z748,Z5403,Z748,Z748⟩,⟨Z1943,(R (R Z6590 u35 35) u122 122),Z1943,Z1943⟩,⟨Z3044,Z7180,Z3044,Z3044⟩⟩,⟨⟨Z258,Z4966,Z258,Z258⟩,⟨(R u32 Z1209 32),Z5677,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2141,(R Z6777 u59 59),Z2141,Z2141⟩,⟨Z3323,(R (R Z7323 u19 19) u35 35),Z3323,Z3323⟩⟩,⟨⟨Z383,Z5070,Z383,Z383⟩,⟨Z1463,(R Z5895 u77 77),Z1463,Z1463⟩,⟨(R u112 Z2285 112),(R Z6912 u118 118),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3530,(R (R Z7453 u35 35) u77 77),Z3530,Z3530⟩⟩,⟨⟨(R Z560 u67 67),Z5245,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1636 32),(R Z6222 u122 122),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2431 112),(R Z7057 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3756,(R (R (R Z7702 u35 35) u89 89) u122 122),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4857,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u112 (R u96 Z823 96) 112),Z5478,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z2002 u35 35) u55 55),(R Z6688 u118 118),(R (R Z2002 u35 35) u55 55),(R (R Z2002 u35 35) u55 55)⟩,⟨Z3115,(R (R Z7218 u19 19) u35 35),Z3115,Z3115⟩⟩,⟨⟨Z287,Z4984,Z287,Z287⟩,⟨Z1255,Z5720,Z1255,Z1255⟩,⟨(R (R Z2186 u98 98) u122 122),(R Z6817 u19 19),(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,⟨Z3378,(R Z7355 u98 98),Z3378,Z3378⟩⟩,⟨⟨Z475,Z5116,Z475,Z475⟩,⟨Z1519,(R Z6010 u118 118),Z1519,Z1519⟩,⟨Z2326,(R Z6939 u77 77),Z2326,Z2326⟩,⟨Z3572,(R (R Z7482 u77 77) u118 118),Z3572,Z3572⟩⟩,⟨⟨Z606,Z5266,Z606,Z606⟩,⟨(R u96 Z1655 96),(R (R Z6298 u19 19) u77 77),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2473 112),(R (R Z7079 u77 77) u122 122),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3832,(R (R Z7733 u35 35) u98 98),Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z159,Z4921,Z159,Z159⟩,⟨(R u82 Z1016 82),Z5548,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u48 Z2039 48),Z6731,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3167,(R Z7250 u98 98),Z3167,Z3167⟩⟩,⟨⟨Z310,Z5007,Z310,Z310⟩,⟨(R Z1381 u19 19),Z5747,(R Z1381 u19 19),(R Z1381 u19 19)⟩,⟨Z2226,(R (R Z6851 u35 35) u118 118),Z2226,Z2226⟩,⟨Z3425,(R Z7378 u118 118),Z3425,Z3425⟩⟩,⟨⟨Z504,Z5164,Z504,Z504⟩,⟨(R u96 Z1557 96),(R Z6084 u118 118),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2352 48),(R Z6984 u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3637,(R (R (R Z7595 u19 19) u59 59) u98 98),Z3637,Z3637⟩⟩,⟨⟨Z671,Z5305,Z671,Z671⟩,⟨Z1818,(R (R Z6344 u59 59) u77 77),Z1818,Z1818⟩,⟨(R u52 (R u51 Z2636 51) 52),(R (R Z7126 u59 59) u89 89),(R u52 (R u51 Z2636 51) 52),(R u52 (R u51 Z2636 51) 52)⟩,⟨Z3872,(R (R Z7762 u98 98) u118 118),Z3872,Z3872⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4938,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u21 Z1105 21),Z5625,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2083,(R Z6754 u98 98),Z2083,Z2083⟩,⟨Z3260,(R Z7273 u118 118),Z3260,Z3260⟩⟩,⟨⟨(R Z347 u67 67),Z5036,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1424 32),Z5815,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2243 48),Z6885,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3452,(R (R (R Z7421 u19 19) u59 59) u77 77),Z3452,Z3452⟩⟩,⟨⟨Z531,Z5203,Z531,Z531⟩,⟨(R u32 Z1582 32),Z6140,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2390 112),(R Z7011 u118 118),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3697,(R Z7617 u19 19),Z3697,Z3697⟩⟩,⟨⟨(R Z720 u77 77),Z5360,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R (R Z1896 u33 33) u53 53),(R (R Z6528 u59 59) u89 89),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),(R Z7147 u118 118),(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩,⟨Z4757,(R (R (R Z7794 u35 35) u59 59) u122 122),Z4757,Z4757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4835,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z772 u77 77),Z5435,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1950,(R Z6610 u118 118),Z1950,Z1950⟩,⟨(R Z3050 u115 115),(R (R Z7189 u19 19) u77 77),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z263,Z4970,Z263,Z263⟩,⟨(R u32 Z1218 32),Z5685,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2151,(R Z6786 u77 77),Z2151,Z2151⟩,⟨Z3327,(R (R Z7329 u19 19) u122 122),Z3327,Z3327⟩⟩,⟨⟨Z403,Z5074,Z403,Z403⟩,⟨Z1482,Z5958,Z1482,Z1482⟩,⟨Z2302,(R Z6917 u77 77),Z2302,Z2302⟩,⟨Z3542,(R (R (R Z7459 u35 35) u59 59) u77 77),Z3542,Z3542⟩⟩,⟨⟨Z565,Z5253,Z565,Z565⟩,⟨(R u96 Z1643 96),(R Z6234 u77 77),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2435 112),Z7061,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3761,(R (R Z7707 u89 89) u118 118),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4886,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u82 Z923 82),Z5492,(R u82 Z923 82),(R u82 Z923 82)⟩,⟨Z2014,Z6715,Z2014,Z2014⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7224 u19 19) u122 122),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z293,Z4994,Z293,Z293⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5728,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2193,(R Z6832 u89 89),Z2193,Z2193⟩,⟨Z3388,(R Z7361 u98 98),Z3388,Z3388⟩⟩,⟨⟨(R Z481 u9 9),Z5128,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u32 Z1523 32),Z6036,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2333,(R Z6945 u77 77),Z2333,Z2333⟩,⟨Z3589,(R (R (R Z7579 u19 19) u35 35) u89 89),Z3589,Z3589⟩⟩,⟨⟨Z614,Z5270,Z614,Z614⟩,⟨Z1723,(R (R Z6312 u77 77) u98 98),Z1723,Z1723⟩,⟨(R u112 Z2477 112),(R Z7099 u19 19),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3849,(R (R (R Z7739 u35 35) u59 59) u98 98),Z3849,Z3849⟩⟩⟩,⟨⟨⟨Z180,Z4925,Z180,Z180⟩,⟨Z1023,Z5601,Z1023,Z1023⟩,⟨(R u48 Z2050 48),(R Z6737 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3184,(R Z7256 u98 98),Z3184,Z3184⟩⟩,⟨⟨Z321,Z5018,Z321,Z321⟩,⟨Z1396,Z5752,Z1396,Z1396⟩,⟨Z2230,Z6856,Z2230,Z2230⟩,⟨Z3433,(R (R Z7389 u118 118) u122 122),Z3433,Z3433⟩⟩,⟨⟨Z509,Z5184,Z509,Z509⟩,⟨(R u96 Z1561 96),Z6102,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2362 48),(R (R Z6992 u35 35) u98 98),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3656,(R (R (R Z7600 u19 19) u35 35) u118 118),Z3656,Z3656⟩⟩,⟨⟨Z679,Z5310,Z679,Z679⟩,⟨Z1851,(R (R Z6410 u19 19) u98 98),Z1851,Z1851⟩,⟨Z2748,(R Z7130 u98 98),Z2748,Z2748⟩,⟨Z3876,(R Z7769 u35 35),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4942,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R (R Z1145 u85 85) u118 118),Z5634,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6759 u118 118),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7284 u118 118) u122 122),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z352 u67 67),Z5053,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1431 32),Z5835,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2253 48),(R Z6892 u35 35),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3460,(R (R Z7436 u77 77) u89 89),Z3460,Z3460⟩⟩,⟨⟨(R Z536 u9 9),Z5212,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u96 Z1602 96),Z6170,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2403 48),(R (R Z7028 u118 118) u122 122),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3704,(R (R Z7631 u19 19) u122 122),Z3704,Z3704⟩⟩,⟨⟨Z735,Z5368,Z735,Z735⟩,⟨Z1912,(R (R Z6536 u35 35) u98 98),Z1912,Z1912⟩,⟨(R u119 Z2876 119),(R Z7153 u118 118),(R u119 Z2876 119),(R u119 Z2876 119)⟩,⟨Z4769,(R Z7801 u59 59),Z4769,Z4769⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4848,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z777,Z5446,Z777,Z777⟩,⟨(R Z1972 u98 98),Z6628,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u52 Z3067 52),(R Z7194 u77 77),(R u52 Z3067 52),(R u52 Z3067 52)⟩⟩,⟨⟨Z272,Z4974,Z272,Z272⟩,⟨(R u96 Z1232 96),Z5704,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2159,(R (R Z6807 u19 19) u89 89),Z2159,Z2159⟩,⟨Z3335,(R (R Z7344 u35 35) u89 89),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z441 65),Z5091,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u21 Z1486 21),(R Z5986 u89 89),(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2310,(R Z6927 u118 118),Z2310,Z2310⟩,⟨Z3559,(R (R Z7465 u77 77) u122 122),Z3559,Z3559⟩⟩,⟨⟨Z581,Z5258,Z581,Z581⟩,⟨(R u96 Z1647 96),(R Z6252 u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2457 48),Z7067,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3810,(R (R Z7715 u89 89) u122 122),Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z147,Z4901,Z147,Z147⟩,⟨(R u114 (R u82 Z929 82) 114),Z5511,(R u114 (R u82 Z929 82) 114),(R u114 (R u82 Z929 82) 114)⟩,⟨(R u119 Z2019 119),(R Z6721 u98 98),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R (R Z3152 u117 117) u121 121),(R (R Z7239 u35 35) u89 89),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z297,Z4999,Z297,Z297⟩,⟨Z1330,Z5735,Z1330,Z1330⟩,⟨(R Z2212 u59 59),(R Z6838 u89 89),(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3395,(R (R Z7367 u35 35) u122 122),Z3395,Z3395⟩⟩,⟨⟨Z488,Z5142,Z488,Z488⟩,⟨(R u32 Z1533 32),(R Z6044 u77 77),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2344 u77 77),(R Z6963 u19 19),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3616,(R (R (R Z7585 u19 19) u89 89) u122 122),Z3616,Z3616⟩⟩,⟨⟨Z621,Z5275,Z621,Z621⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z6322 u77 77),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2481 112),(R (R Z7105 u19 19) u59 59),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3861,(R (R Z7745 u98 98) u122 122),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z186,Z4929,Z186,Z186⟩,⟨(R u21 (R Z1063 u17 17) 21),Z5606,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R u112 Z2065 112),Z6741,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3211,(R (R Z7262 u35 35) u122 122),Z3211,Z3211⟩⟩,⟨⟨Z328,Z5022,Z328,Z328⟩,⟨(R Z1407 u89 89),Z5785,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2235,Z6862,Z2235,Z2235⟩,⟨Z3439,(R Z7397 u59 59),Z3439,Z3439⟩⟩,⟨⟨Z517,Z5193,Z517,Z517⟩,⟨(R u32 Z1574 32),(R Z6118 u19 19),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2376 112),(R (R Z6999 u59 59) u98 98),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3666,(R Z7605 u19 19),Z3666,Z3666⟩⟩,⟨⟨Z694,Z5340,Z694,Z694⟩,⟨(R (R Z1867 u98 98) u116 116),(R (R Z6432 u19 19) u118 118),(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7136 u98 98),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3880,(R Z7775 u35 35),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4946,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R Z1173 u19 19) u55 55),Z5649,(R (R Z1173 u19 19) u55 55),(R (R Z1173 u19 19) u55 55)⟩,⟨Z2122,(R Z6766 u19 19),Z2122,Z2122⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7296 u77 77) u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z357,Z5060,Z357,Z357⟩,⟨(R u96 Z1445 96),Z5859,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2261 48),(R Z6898 u122 122),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3512,(R (R (R Z7442 u59 59) u77 77) u89 89),Z3512,Z3512⟩⟩,⟨⟨Z542,Z5230,Z542,Z542⟩,⟨(R u96 Z1606 96),(R Z6190 u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2407 48),(R Z7040 u19 19),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3713,(R (R Z7690 u89 89) u98 98),Z3713,Z3713⟩⟩,⟨⟨Z739,Z5375,Z739,Z739⟩,⟨(R (R Z1922 u97 97) u117 117),(R (R Z6558 u98 98) u122 122),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨Z2962,(R (R Z7165 u59 59) u118 118),Z2962,Z2962⟩,⟨Z4774,(R (R Z7815 u59 59) u122 122),Z4774,Z4774⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4852,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u48 (R u32 Z797 32) 48),Z5459,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1976 u98 98) u118 118),(R (R Z6679 u118 118) u122 122),(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨(R (R Z3104 u116 116) u122 122),(R (R Z7200 u59 59) u77 77),(R (R Z3104 u116 116) u122 122),(R (R Z3104 u116 116) u122 122)⟩⟩,⟨⟨Z281,Z4979,Z281,Z281⟩,⟨(R u96 Z1241 96),Z5709,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2169,(R Z6811 u19 19),Z2169,Z2169⟩,⟨Z3352,(R (R Z7350 u89 89) u122 122),Z3352,Z3352⟩⟩,⟨⟨Z470,Z5100,Z470,Z470⟩,⟨(R (R Z1515 u77 77) u89 89),(R Z5995 u35 35),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨Z2314,(R (R Z6935 u77 77) u89 89),Z2314,Z2314⟩,⟨Z3564,(R (R Z7471 u77 77) u122 122),Z3564,Z3564⟩⟩,⟨⟨Z593,Z5262,Z593,Z593⟩,⟨(R u96 Z1651 96),(R Z6274 u118 118),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2465 48),(R (R Z7073 u35 35) u77 77),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3823,(R (R (R Z7725 u59 59) u89 89) u118 118),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z152,Z4911,Z152,Z152⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5543,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z2025,(R Z6726 u118 118),Z2025,Z2025⟩,⟨(R (R Z3157 u117 117) u121 121),(R (R Z7245 u89 89) u122 122),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z302,Z5003,Z302,Z302⟩,⟨(R u82 Z1350 82),Z5743,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨Z2219,(R (R Z6843 u98 98) u118 118),Z2219,Z2219⟩,⟨Z3417,(R Z7372 u118 118),Z3417,Z3417⟩⟩,⟨⟨Z497,Z5146,Z497,Z497⟩,⟨(R u96 Z1547 96),(R Z6062 u98 98),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2348,(R (R Z6969 u19 19) u59 59),Z2348,Z2348⟩,⟨Z3620,(R (R Z7589 u19 19) u98 98),Z3620,Z3620⟩⟩,⟨⟨(R Z639 u9 9),Z5293,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R Z6332 u77 77) u118 118),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2485 112),(R Z7120 u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3868,(R (R Z7752 u59 59) u98 98),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4933,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1095,Z5618,Z1095,Z1095⟩,⟨(R u112 Z2073 112),Z6748,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u119 Z3248 119),(R Z7267 u118 118),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z336,Z5031,Z336,Z336⟩,⟨(R u32 Z1414 32),Z5809,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2239,(R (R Z6875 u118 118) u122 122),Z2239,Z2239⟩,⟨Z3446,(R (R Z7415 u19 19) u77 77),Z3446,Z3446⟩⟩,⟨⟨Z521,Z5197,Z521,Z521⟩,⟨(R u32 Z1578 32),(R Z6130 u98 98),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2386 112),(R (R Z7004 u35 35) u118 118),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3675,(R Z7611 u19 19),Z3675,Z3675⟩⟩,⟨⟨Z715,Z5353,Z715,Z715⟩,⟨Z1871,(R Z6502 u89 89),Z1871,Z1871⟩,⟨(R u119 Z2833 119),(R (R Z7142 u35 35) u122 122),(R u119 Z2833 119),(R u119 Z2833 119)⟩,⟨Z4741,(R Z7781 u35 35),Z4741,Z4741⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4951,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u119 Z1193 119),Z5659,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R (R Z2134 u97 97) u121 121),Z6771,(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨Z3319,(R Z7300 u77 77),Z3319,Z3319⟩⟩,⟨⟨Z377,Z5066,Z377,Z377⟩,⟨(R u96 Z1452 96),Z5869,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2275 112),(R Z6907 u98 98),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3522,(R (R (R Z7448 u77 77) u98 98) u118 118),Z3522,Z3522⟩⟩,⟨⟨Z550,Z5240,Z550,Z550⟩,⟨(R u32 Z1628 32),(R Z6198 u35 35),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2411 48),Z7045,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3733,(R (R Z7696 u89 89) u98 98),Z3733,Z3733⟩⟩,⟨⟨Z743,Z5380,Z743,Z743⟩,⟨Z1929,(R Z6574 u35 35),Z1929,Z1929⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7175 u19 19),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z4781,(R (R (R Z7846 u59 59) u118 118) u122 122),Z4781,Z4781⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z4810,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z749,Z5405,Z749,Z749⟩,⟨Z1945,(R (R Z6594 u35 35) u59 59),Z1945,Z1945⟩,⟨(R (R Z3046 u115 115) u121 121),Z7181,(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨Z259,Z4967,Z259,Z259⟩,⟨(R u32 Z1212 32),Z5679,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2144,(R (R Z6783 u77 77) u98 98),Z2144,Z2144⟩,⟨Z3324,(R Z7324 u19 19),Z3324,Z3324⟩⟩,⟨⟨Z386,Z5071,Z386,Z386⟩,⟨Z1466,(R Z5942 u122 122),Z1466,Z1466⟩,⟨(R u112 Z2286 112),(R Z6914 u122 122),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3531,(R (R Z7454 u35 35) u77 77),Z3531,Z3531⟩⟩,⟨⟨(R Z562 u67 67),Z5247,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1637 32),(R Z6224 u122 122),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2432 112),(R Z7058 u98 98),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3758,(R (R (R Z7703 u35 35) u59 59) u89 89),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4858,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z920 82),Z5479,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z2004,(R Z6708 u122 122),Z2004,Z2004⟩,⟨Z3121,(R Z7219 u19 19),Z3121,Z3121⟩⟩,⟨⟨Z288,Z4985,Z288,Z288⟩,⟨(R (R Z1275 u9 9) u17 17),Z5721,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R (R Z2187 u98 98) u122 122),(R (R Z6829 u89 89) u98 98),(R (R Z2187 u98 98) u122 122),(R (R Z2187 u98 98) u122 122)⟩,⟨Z3380,(R (R Z7357 u98 98) u118 118),Z3380,Z3380⟩⟩,⟨⟨Z476,Z5120,Z476,Z476⟩,⟨(R u32 Z1520 32),(R Z6018 u122 122),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2327,(R (R Z6941 u77 77) u118 118),Z2327,Z2327⟩,⟨Z3574,(R (R (R Z7486 u59 59) u77 77) u122 122),Z3574,Z3574⟩⟩,⟨⟨Z607,Z5267,Z607,Z607⟩,⟨(R u96 Z1656 96),(R (R Z6306 u77 77) u89 89),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2474 112),(R (R Z7080 u59 59) u77 77),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3842,(R (R Z7734 u35 35) u98 98),Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z165,Z4922,Z165,Z165⟩,⟨(R u82 Z1017 82),Z5583,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨(R u48 Z2041 48),Z6732,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3180,(R (R Z7252 u98 98) u118 118),Z3180,Z3180⟩⟩,⟨⟨Z316,Z5008,Z316,Z316⟩,⟨(R (R Z1385 u19 19) u59 59),Z5748,(R (R Z1385 u19 19) u59 59),(R (R Z1385 u19 19) u59 59)⟩,⟨Z2227,(R (R Z6853 u35 35) u122 122),Z2227,Z2227⟩,⟨Z3427,(R Z7380 u122 122),Z3427,Z3427⟩⟩,⟨⟨Z506,Z5173,Z506,Z506⟩,⟨(R u96 Z1558 96),(R Z6090 u122 122),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2359 48),(R (R Z6987 u89 89) u118 118),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3639,(R (R Z7596 u19 19) u98 98),Z3639,Z3639⟩⟩,⟨⟨Z676,Z5306,Z676,Z676⟩,⟨(R u52 Z1832 52),(R Z6346 u77 77),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u52 Z2645 52),(R Z7127 u89 89),(R u52 Z2645 52),(R u52 Z2645 52)⟩,⟨Z3873,(R (R (R Z7766 u59 59) u98 98) u122 122),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4939,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1121 u18 18),Z5628,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨Z2084,(R Z6755 u35 35),Z2084,Z2084⟩,⟨Z3264,(R Z7275 u122 122),Z3264,Z3264⟩⟩,⟨⟨(R Z348 u67 67),Z5042,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1425 32),Z5816,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2247 48),(R Z6888 u19 19),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3454,(R (R Z7422 u19 19) u77 77),Z3454,Z3454⟩⟩,⟨⟨Z532,Z5205,Z532,Z532⟩,⟨(R u96 Z1599 96),Z6142,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2399,(R Z7017 u118 118),Z2399,Z2399⟩,⟨Z3699,(R (R (R Z7624 u19 19) u118 118) u122 122),Z3699,Z3699⟩⟩,⟨⟨(R Z721 u77 77),Z5362,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z6530 u89 89),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z2840,(R Z7149 u122 122),Z2840,Z2840⟩,⟨Z4758,(R (R Z7796 u35 35) u59 59),Z4758,Z4758⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z4836,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨(R Z773 u77 77),Z5436,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1954,(R Z6618 u122 122),Z1954,Z1954⟩,⟨(R (R Z3051 u115 115) u121 121),(R (R Z7191 u77 77) u89 89),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨Z264,Z4971,Z264,Z264⟩,⟨(R u32 Z1219 32),Z5690,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2156,(R (R Z6788 u77 77) u118 118),Z2156,Z2156⟩,⟨Z3328,(R (R Z7330 u19 19) u59 59),Z3328,Z3328⟩⟩,⟨⟨Z404,Z5077,Z404,Z404⟩,⟨(R u21 Z1483 21),Z5962,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2305,(R Z6919 u19 19),Z2305,Z2305⟩,⟨Z3553,(R (R Z7460 u35 35) u77 77),Z3553,Z3553⟩⟩,⟨⟨Z567,Z5255,Z567,Z567⟩,⟨(R u96 Z1644 96),(R Z6242 u19 19),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2436 112),(R Z7063 u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3762,(R (R Z7709 u89 89) u122 122),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4887,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u114 (R u82 Z924 82) 114),Z5505,(R u114 (R u82 Z924 82) 114),(R u114 (R u82 Z924 82) 114)⟩,⟨(R u119 Z2015 119),(R Z6716 u77 77),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z3134,(R (R Z7225 u19 19) u59 59),Z3134,Z3134⟩⟩,⟨⟨Z294,Z4995,Z294,Z294⟩,⟨Z1307,Z5729,Z1307,Z1307⟩,⟨Z2202,(R (R Z6834 u89 89) u118 118),Z2202,Z2202⟩,⟨Z3392,(R Z7362 u35 35),Z3392,Z3392⟩⟩,⟨⟨(R Z483 u9 9),Z5137,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u32 Z1530 32),Z6038,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2335,(R (R Z6960 u19 19) u89 89),Z2335,Z2335⟩,⟨Z3613,(R (R Z7580 u19 19) u89 89),Z3613,Z3613⟩⟩,⟨⟨Z616,Z5271,Z616,Z616⟩,⟨Z1725,(R (R Z6314 u35 35) u77 77),Z1725,Z1725⟩,⟨(R u112 Z2478 112),(R Z7100 u19 19),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3854,(R (R Z7740 u35 35) u98 98),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z183,Z4926,Z183,Z183⟩,⟨(R u82 Z1029 82),Z5602,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u112 Z2058 112),(R Z6738 u98 98),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z3205 u118 118) u122 122),(R Z7257 u35 35),(R (R Z3205 u118 118) u122 122),(R (R Z3205 u118 118) u122 122)⟩⟩,⟨⟨Z322,Z5019,Z322,Z322⟩,⟨Z1403,Z5760,Z1403,Z1403⟩,⟨Z2231,(R Z6858 u118 118),Z2231,Z2231⟩,⟨Z3434,(R (R Z7390 u59 59) u118 118),Z3434,Z3434⟩⟩,⟨⟨Z510,Z5185,Z510,Z510⟩,⟨Z1570,Z6106,Z1570,Z1570⟩,⟨(R u48 Z2363 48),(R Z6994 u98 98),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3661,(R (R (R Z7602 u19 19) u35 35) u122 122),Z3661,Z3661⟩⟩,⟨⟨Z680,Z5312,Z680,Z680⟩,⟨Z1853,(R Z6418 u19 19),Z1853,Z1853⟩,⟨Z2749,(R (R Z7132 u98 98) u118 118),Z2749,Z2749⟩,⟨Z3877,(R (R Z7771 u35 35) u118 118),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4943,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨Z1148,Z5636,Z1148,Z1148⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6761 u122 122),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7285 u59 59) u118 118),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z353,Z5055,Z353,Z353⟩,⟨(R u32 Z1432 32),Z5847,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2254 48),Z6893,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3462,(R (R Z7437 u77 77) u89 89),Z3462,Z3462⟩⟩,⟨⟨(R Z538 u9 9),Z5213,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1603 96),(R Z6174 u77 77),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2404 48),(R Z7030 u118 118),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3706,(R (R Z7632 u19 19) u59 59),Z3706,Z3706⟩⟩,⟨⟨Z736,Z5369,Z736,Z736⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z6538 u98 98),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R (R Z2892 u116 116) u118 118),(R Z7155 u122 122),(R (R Z2892 u116 116) u118 118),(R (R Z2892 u116 116) u118 118)⟩,⟨Z4771,(R (R Z7809 u118 118) u122 122),Z4771,Z4771⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4849,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u48 (R u32 Z787 32) 48),Z5451,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1973 u98 98) u118 118),(R Z6646 u59 59),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R Z3075 u59 59),(R Z7195 u77 77),(R Z3075 u59 59),(R Z3075 u59 59)⟩⟩,⟨⟨Z275,Z4976,Z275,Z275⟩,⟨(R u96 Z1235 96),Z5705,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2161,(R (R Z6808 u19 19) u98 98),Z2161,Z2161⟩,⟨Z3337,(R Z7345 u89 89),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z447 65),Z5093,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1489,(R Z5990 u98 98),Z1489,Z1489⟩,⟨Z2311,(R Z6929 u122 122),Z2311,Z2311⟩,⟨Z3560,(R (R Z7466 u59 59) u77 77),Z3560,Z3560⟩⟩,⟨⟨Z588,Z5259,Z588,Z588⟩,⟨(R u96 Z1648 96),(R Z6254 u98 98),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2458 48),(R (R Z7069 u19 19) u77 77),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3813,(R (R Z7716 u59 59) u89 89),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z148,Z4904,Z148,Z148⟩,⟨(R u82 (R Z930 u81 81) 82),Z5537,(R u82 (R Z930 u81 81) 82),(R u82 (R Z930 u81 81) 82)⟩,⟨(R u119 Z2020 119),(R Z6722 u35 35),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R (R Z3153 u117 117) u121 121),(R Z7240 u89 89),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z298,Z5000,Z298,Z298⟩,⟨(R Z1332 u18 18),Z5736,(R Z1332 u18 18),(R Z1332 u18 18)⟩,⟨(R (R Z2214 u35 35) u59 59),(R (R Z6839 u35 35) u98 98),(R (R Z2214 u35 35) u59 59),(R (R Z2214 u35 35) u59 59)⟩,⟨Z3397,(R (R Z7368 u35 35) u59 59),Z3397,Z3397⟩⟩,⟨⟨Z489,Z5143,Z489,Z489⟩,⟨(R u32 Z1534 32),(R Z6050 u19 19),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2345 u77 77),(R Z6964 u19 19),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3617,(R (R (R Z7586 u19 19) u59 59) u89 89),Z3617,Z3617⟩⟩,⟨⟨Z622,Z5281,Z622,Z622⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z6324 u77 77),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2482 112),(R Z7106 u19 19),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3863,(R (R Z7746 u59 59) u98 98),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z187,Z4930,Z187,Z187⟩,⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z5610,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨(R u112 Z2067 112),(R Z6743 u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3234 u59 59),(R (R Z7263 u35 35) u59 59),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨Z329,Z5028,Z329,Z329⟩,⟨(R Z1408 u89 89),Z5800,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2236,(R Z6864 u118 118),Z2236,Z2236⟩,⟨Z3441,(R (R (R Z7412 u19 19) u77 77) u89 89),Z3441,Z3441⟩⟩,⟨⟨Z518,Z5194,Z518,Z518⟩,⟨(R u32 Z1575 32),(R Z6120 u19 19),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2377 112),(R Z7000 u98 98),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3668,(R (R Z7607 u19 19) u118 118),Z3668,Z3668⟩⟩,⟨⟨Z695,Z5342,Z695,Z695⟩,⟨(R (R Z1868 u98 98) u116 116),(R Z6446 u19 19),(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7137 u35 35),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3881,(R (R Z7777 u35 35) u118 118),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z4947,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨(R u119 Z1181 119),Z5650,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z6768 u89 89),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7297 u77 77) u98 98),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z359,Z5062,Z359,Z359⟩,⟨(R u96 Z1446 96),Z5864,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2269 112),(R Z6902 u77 77),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3517,(R (R (R Z7444 u35 35) u77 77) u98 98),Z3517,Z3517⟩⟩,⟨⟨Z544,Z5236,Z544,Z544⟩,⟨(R u96 Z1607 96),(R Z6192 u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2408 48),(R Z7042 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3716,(R (R (R Z7692 u89 89) u98 98) u118 118),Z3716,Z3716⟩⟩,⟨⟨Z740,Z5376,Z740,Z740⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z6566 u98 98),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨Z2965,(R (R Z7170 u59 59) u122 122),Z2965,Z2965⟩,⟨Z4775,(R (R Z7824 u118 118) u122 122),Z4775,Z4775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4854,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u112 (R u96 Z813 96) 112),Z5460,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1977,(R (R Z6680 u118 118) u122 122),Z1977,Z1977⟩,⟨Z3105,(R Z7201 u77 77),Z3105,Z3105⟩⟩,⟨⟨Z282,Z4980,Z282,Z282⟩,⟨(R u96 Z1244 96),Z5711,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2183 u98 98) u122 122),(R (R Z6813 u19 19) u118 118),(R (R Z2183 u98 98) u122 122),(R (R Z2183 u98 98) u122 122)⟩,⟨Z3359,(R (R Z7351 u59 59) u89 89),Z3359,Z3359⟩⟩,⟨⟨Z471,Z5104,Z471,Z471⟩,⟨(R (R Z1516 u77 77) u85 85),(R Z5996 u35 35),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2315,(R (R Z6936 u77 77) u98 98),Z2315,Z2315⟩,⟨Z3566,(R (R Z7472 u59 59) u77 77),Z3566,Z3566⟩⟩,⟨⟨Z595,Z5263,Z595,Z595⟩,⟨(R u96 Z1652 96),(R Z6276 u118 118),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2466 48),(R Z7074 u77 77),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3829,(R (R Z7726 u89 89) u118 118),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z153,Z4912,Z153,Z153⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5544,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z2030,(R Z6728 u122 122),Z2030,Z2030⟩,⟨Z3158,(R Z7247 u89 89),Z3158,Z3158⟩⟩,⟨⟨Z305,Z5004,Z305,Z305⟩,⟨(R (R Z1356 u89 89) u122 122),Z5744,(R (R Z1356 u89 89) u122 122),(R (R Z1356 u89 89) u122 122)⟩,⟨Z2223,(R (R Z6846 u59 59) u98 98),Z2223,Z2223⟩,⟨Z3418,(R Z7374 u122 122),Z3418,Z3418⟩⟩,⟨⟨Z498,Z5147,Z498,Z498⟩,⟨(R u96 Z1548 96),(R Z6066 u35 35),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2349 48),(R Z6970 u19 19),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3632,(R (R Z7590 u19 19) u98 98),Z3632,Z3632⟩⟩,⟨⟨(R Z640 u9 9),Z5298,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z6338 u77 77) u122 122),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2487 112),(R Z7121 u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3869,(R Z7753 u98 98),Z3869,Z3869⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4934,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u21 Z1098 21),Z5622,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u112 Z2074 112),(R Z6749 u77 77),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u119 Z3251 119),(R Z7269 u122 122),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z341,Z5033,Z341,Z341⟩,⟨(R u32 Z1418 32),Z5811,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2240,(R (R Z6876 u59 59) u118 118),Z2240,Z2240⟩,⟨Z3447,(R (R Z7416 u19 19) u77 77),Z3447,Z3447⟩⟩,⟨⟨Z522,Z5198,Z522,Z522⟩,⟨(R u32 Z1579 32),(R Z6134 u35 35),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2387 112),(R (R Z7007 u35 35) u59 59),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3677,(R (R Z7613 u19 19) u118 118),Z3677,Z3677⟩⟩,⟨⟨Z716,Z5355,Z716,Z716⟩,⟨Z1873,(R Z6504 u89 89),Z1873,Z1873⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),(R (R Z7143 u35 35) u59 59),(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩,⟨Z4742,(R (R (R Z7788 u35 35) u118 118) u122 122),Z4742,Z4742⟩⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z4952,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨(R Z1195 u85 85),Z5665,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R Z2135 u97 97) u121 121),Z6772,(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨Z3320,(R (R Z7302 u77 77) u118 118),Z3320,Z3320⟩⟩,⟨⟨Z378,Z5067,Z378,Z378⟩,⟨(R u96 Z1456 96),Z5870,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2279 112),(R Z6908 u35 35),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3524,(R (R (R Z7450 u77 77) u98 98) u122 122),Z3524,Z3524⟩⟩,⟨⟨Z554,Z5242,Z554,Z554⟩,⟨(R u32 Z1629 32),Z6202,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2428 112),Z7046,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3735,(R (R Z7697 u35 35) u89 89),Z3735,Z3735⟩⟩,⟨⟨Z744,Z5389,Z744,Z744⟩,⟨Z1930,(R (R Z6581 u35 35) u118 118),Z1930,Z1930⟩,⟨Z3031,(R Z7177 u89 89),Z3031,Z3031⟩,⟨Z4782,(R (R Z7848 u59 59) u118 118),Z4782,Z4782⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29033 ok29033)

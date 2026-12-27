import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s25033 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 7896044219945569435678) (lf 1106053) (lf 1106053)) (node (lf 103915460010125) (lf 945844442769276954) (lf 103915460010125) (lf 103915460010125)) (node (lf 12470512453668972429395) (lf 137449960325156) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 13946306040905085960250)) (node (node (lf 112710479126669) (lf 9150503889449974857772) (lf 112710479126669) (lf 112710479126669)) (node (lf 8120639543) (lf 747672307484491784) (lf 8120639543) (lf 8120639543)) (node (lf 122610245001371) (lf 909817289648717860) (lf 122610245001371) (lf 122610245001371)) (lf 3211535)) (node (node (lf 46731190542357) (lf 9371927876426256826426) (lf 46731190542357) (lf 46731190542357)) (node (lf 2105535) (lf 7453223273088327909388) (lf 2105535) (lf 2105535)) (lf 1908841) (lf 3424599)) (node (node (lf 160532187676709) (lf 17248124940) (lf 160532187676709) (lf 160532187676709)) (node (lf 1486237360290627659) (lf 9224470993237368012814) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 13724936103172250681396) (lf 6420241635954756255760))) (node (node (node (lf 891803995215036551) (lf 6420241649148895789096) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 12819226767) (lf 141298384584742) (lf 12819226767) (lf 12819226767)) (node (lf 1761367) (lf 111063962566726) (lf 1761367) (lf 1761367)) (lf 8389615709)) (node (node (lf 43433863667727) (lf 9298276000423524368428) (lf 43433863667727) (lf 43433863667727)) (node (lf 1531963) (lf 137448081276936) (lf 1531963) (lf 1531963)) (node (lf 14832853197) (lf 1098969576328478758) (lf 14832853197) (lf 14832853197)) (lf 3359007)) (node (node (lf 6107160603) (lf 9372026963314640552008) (lf 6107160603) (lf 6107160603)) (node (lf 14295834757) (lf 9224263826554996965388) (lf 14295834757) (lf 14295834757)) (lf 1117024664621449416) (lf 3211625)) (node (node (lf 161631296618535) (lf 738678859104550926) (lf 161631296618535) (lf 161631296618535)) (node (lf 1679437) (lf 1044919782924828692) (lf 1679437) (lf 1679437)) (lf 9298276040562678857908) (lf 6862900447727854010392))) (node (node (node (lf 110511187435657) (lf 9297996775047603634216) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879653521) (lf 1157562556476244038) (lf 11879653521) (lf 11879653521)) (node (lf 5973401625) (lf 135255500439656) (lf 5973401625) (lf 5973401625)) (lf 17114783967)) (node (node (lf 7600842263877932630150) (lf 8043618184630142189620) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8389107741) (lf 9076707886164538376200) (lf 8389107741) (lf 8389107741)) (node (lf 14967038159) (lf 1126015363751493674) (lf 14967038159) (lf 14967038159)) (lf 3195179)) (node (node (lf 33537051025421) (lf 9372026969911710318676) (lf 33537051025421) (lf 33537051025421)) (node (lf 179226167279687) (lf 84671925010446) (lf 179226167279687) (lf 179226167279687)) (lf 17114734827) (lf 3375481)) (node (node (lf 57727112224777) (lf 141301337702420) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027448463) (lf 1125991174495322132) (lf 14027448463) (lf 14027448463)) (lf 139654621749430) (lf 9297870667660967264284))) (node (node (node (lf 1155085) (lf 9372026945722454507560) (lf 1155085) (lf 1155085)) (node (lf 16443220149) (lf 76974940848136) (lf 16443220149) (lf 16443220149)) (node (lf 1794139) (lf 1125984577425588250) (lf 1794139) (lf 1794139)) (lf 3318163)) (node (node (lf 97316510998665) (lf 8855401025763917086774) (lf 97316510998665) (lf 97316510998665)) (node (lf 12819325087) (lf 1044912086343385100) (lf 12819325087) (lf 12819325087)) (node (lf 1810593) (lf 9224480033421971603530) (lf 1810593) (lf 1810593)) (lf 3547567)) (node (node (lf 8191210140627843104910) (lf 141304022384673) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 14564270279) (lf 738668407033200654) (lf 14564270279) (lf 14564270279)) (lf 16175145137) (lf 3383707)) (node (node (lf 8560081976655523119240) (lf 17248632906) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 14027448525) (lf 10335109146) (lf 14027448525) (lf 14027448525)) (lf 9445854497302812229816) (lf 7822347314543632957468)))) (node (node (node (node (lf 9463472261) (lf 9297996769550045495326) (lf 9463472261) (lf 9463472261)) (node (lf 103365905588364) (lf 1157559254988521498) (lf 103365905588364) (lf 103365905588364)) (node (lf 14631469267) (lf 115459861659686) (lf 14631469267) (lf 14631469267)) (lf 139105067032763)) (node (node (lf 112711552835717) (lf 9298086849239174463532) (lf 112711552835717) (lf 112711552835717)) (node (lf 8120639529) (lf 1044909887320129544) (lf 8120639529) (lf 8120639529)) (node (lf 138003407790235) (lf 1125990074983727140) (lf 138003407790235) (lf 138003407790235)) (lf 3490065)) (node (node (lf 101165808427144) (lf 9298276008120105762874) (lf 101165808427144) (lf 101165808427144)) (node (lf 2105533) (lf 9076536751577721241612) (lf 2105533) (lf 2105533)) (lf 66527500509225) (lf 3408225)) (node (node (lf 125906229469349) (lf 1157516373094875148) (lf 125906229469349) (lf 125906229469349)) (node (lf 120410416455883) (lf 11140382740) (lf 120410416455883) (lf 120410416455883)) (lf 139104933028021) (lf 9371765723749927010320))) (node (node (node (lf 40134926016521) (lf 8855211866882985787432) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288719377) (lf 1157559255793827878) (lf 3288719377) (lf 3288719377)) (node (lf 119311441748167) (lf 135253218738246) (lf 119311441748167) (lf 119311441748167)) (lf 1153060609606975708)) (node (node (lf 113809185431691) (lf 8855337970971087274030) (lf 113809185431691) (lf 113809185431691)) (node (lf 12685107355) (lf 8559982879317617229832) (lf 12685107355) (lf 12685107355)) (node (lf 16980353237) (lf 9002920926362240368678) (lf 16980353237) (lf 16980353237)) (lf 3195173)) (node (node (lf 120407194837147) (lf 8855419052257054507084) (lf 120407194837147) (lf 120407194837147)) (node (lf 15369609349) (lf 9076842996352382992396) (lf 15369609349) (lf 15369609349)) (lf 1117024664621220008) (lf 3244397)) (node (node (lf 96218610196615) (lf 1157552657113350158) (lf 96218610196615) (lf 96218610196615)) (node (lf 114912724082829) (lf 747687700647411732) (lf 114912724082829) (lf 114912724082829)) (lf 69827109511223) (lf 8855211858086892765208))) (node (node (node (lf 7379382255801213173892) (lf 8043681228427855724584) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12550856885) (lf 1157562556744679498) (lf 12550856885) (lf 12550856885)) (node (lf 5973286937) (lf 137455463252086) (lf 5973286937) (lf 5973286937)) (lf 2105473)) (node (node (lf 1187857) (lf 9298239976024551850036) (lf 1187857) (lf 1187857)) (node (lf 16980091067) (lf 9224470989938833129480) (lf 16980091067) (lf 16980091067)) (node (lf 14966972575) (lf 1126034055449444394) (lf 14966972575) (lf 14966972575)) (lf 3326251)) (node (node (lf 103914386186381) (lf 9372026971011221946454) (lf 103914386186381) (lf 103914386186381)) (node (lf 118210990497927) (lf 108861181181966) (lf 118210990497927) (lf 118210990497927)) (lf 17114734767) (lf 3473785)) (node (node (lf 92919941079177) (lf 141304022384660) (lf 92919941079177) (lf 92919941079177)) (node (lf 14966972615) (lf 134148203560980) (lf 14966972615) (lf 14966972615)) (lf 2039929) (lf 6862972507520915324956))) (node (node (node (lf 42334217805837) (lf 8855220876281263800364) (lf 42334217805837) (lf 42334217805837)) (node (lf 65424767508519) (lf 7305541231908302716936) (lf 65424767508519) (lf 65424767508519)) (node (lf 50033349713947) (lf 9076743924857162055706) (lf 50033349713947) (lf 50033349713947)) (lf 3482023)) (node (node (lf 7674638256168252850312) (lf 9372062982216054931510) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 17114325175) (lf 90169349013516) (lf 17114325175) (lf 17114325175)) (node (lf 2105553) (lf 9224471030620763357266) (lf 2105553) (lf 2105553)) (lf 3293511)) (node (node (lf 270365) (lf 141296371138568) (lf 270365) (lf 270365)) (node (lf 114912455614601) (lf 891790796242894862) (lf 114912455614601) (lf 114912455614601)) (lf 8255348851) (lf 5829873768000938803216)) (node (node (lf 32438747504683) (lf 17248878696) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027432137) (lf 127553684439066) (lf 14027432137) (lf 14027432137)) (lf 69827377979507) (lf 9150566931048665137180)))) (node (node (node (node (lf 1155205) (lf 9150566932148176764958) (lf 1155205) (lf 1155205)) (node (lf 26941189349391) (lf 141298250367012) (lf 26941189349391) (lf 26941189349391)) (node (lf 12544308438262711230484) (lf 137450094542886) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 1144052860663447770)) (node (node (lf 7527046280383705464964) (lf 9298122878036193493036) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12416639129) (lf 90169080578056) (lf 12416639129) (lf 12416639129)) (node (lf 9224371956933029609626) (lf 8560235096289913225252) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3424537)) (node (node (lf 1269787) (lf 9298077857433082495048) (lf 1269787) (lf 1269787)) (node (lf 1450145) (lf 9076545758776975998988) (lf 1450145) (lf 1450145)) (lf 1621361843598065704) (lf 3539297)) (node (node (lf 810742502202318980) (lf 1157540562351046668) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 129206375243915) (lf 14093533204) (lf 129206375243915) (lf 129206375243915)) (lf 139104664461525) (lf 9298239956233342550032))) (node (node (node (lf 1188989886728962057) (lf 9150368779262130241576) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 7583703057) (lf 141301337702442) (lf 7583703057) (lf 7583703057)) (node (lf 135804653068499) (lf 134153975529546) (lf 135804653068499) (lf 135804653068499)) (lf 1153060609204125884)) (node (node (lf 113811198713999) (lf 8855401021365870575662) (lf 113811198713999) (lf 113811198713999)) (node (lf 16845856923) (lf 7748371176069194350600) (lf 16845856923) (lf 16845856923)) (node (lf 6376087583) (lf 9076897053841562697766) (lf 6376087583) (lf 6376087583)) (lf 3162407)) (node (node (lf 837756402579759242) (lf 9372026965513663807564) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 125358017413252) (lf 9529622542) (lf 125358017413252) (lf 125358017413252)) (lf 8389533773) (lf 3482023)) (node (node (lf 95668787273862) (lf 1318932) (lf 95668787273862) (lf 95668787273862)) (node (lf 14832738445) (lf 1044925280483049492) (lf 14832738445) (lf 14832738445)) (lf 13798732086666477846582) (lf 7822347312344609701912))) (node (node (node (lf 7379454317793767399556) (lf 8043744278822639026216) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1523894) (lf 1157562557281550418) (lf 1523894) (lf 1523894)) (node (lf 16711885015) (lf 7305658335394219212826) (lf 16711885015) (lf 16711885015)) (lf 1056881)) (node (node (lf 82209907429036952849072140) (lf 8855337975369133785142) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12684992669) (lf 6051171644292049518604) (lf 12684992669) (lf 12684992669)) (node (lf 1827037) (lf 9076743949046417866822) (lf 1827037) (lf 1827037)) (lf 3359031)) (node (node (lf 990895282853224588) (lf 9298239996915272777818) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 117661167575174) (lf 134149948997646) (lf 117661167575174) (lf 117661167575174)) (lf 139654084772046) (lf 3219847)) (node (node (lf 101716168335497) (lf 17248321572) (lf 101716168335497) (lf 101716168335497)) (node (lf 8191291231262545068174) (lf 1126010965704917012) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 113643749955258445145505848) (lf 7600896313666168111132))) (node (node (node (lf 95117487743115) (lf 9371765739143089799212) (lf 95117487743115) (lf 95117487743115)) (node (lf 16577405111) (lf 639585916695986184) (lf 16577405111) (lf 16577405111)) (node (lf 138003542139091) (lf 9224416956638909235226) (lf 138003542139091) (lf 138003542139091)) (lf 3178761)) (node (node (lf 679963) (lf 8855355991966666555450) (lf 679963) (lf 679963)) (node (lf 516153) (lf 111060070252556) (lf 516153) (lf 516153)) (lf 1925349) (lf 3162443)) (node (node (lf 1319069) (lf 1157516372826439688) (lf 1319069) (lf 1319069)) (node (lf 14027399305) (lf 9002920913168100835342) (lf 14027399305) (lf 14027399305)) (lf 8255332435) (lf 7822122127965194256400)) (node (node (lf 163831125229611) (lf 16778535034) (lf 163831125229611) (lf 163831125229611)) (node (lf 14027399313) (lf 91270471270436) (lf 14027399313) (lf 14027399313)) (lf 68727732068411) (lf 9372026939125384740892)))) (node (node (node (node (lf 13355786375) (lf 9298239963929923944478) (lf 13355786375) (lf 13355786375)) (node (lf 11879702695) (lf 1157560355171254308) (lf 11879702695) (lf 11879702695)) (node (lf 134705007206611) (lf 15570108458) (lf 134705007206611) (lf 134705007206611)) (lf 1144052309766652090)) (node (node (lf 1171471) (lf 9371927868729675431980) (lf 1171471) (lf 1171471)) (node (lf 16711622837) (lf 115457848393736) (lf 16711622837) (lf 16711622837)) (node (lf 8389369941) (lf 9224471005331995918372) (lf 8389369941) (lf 8389369941)) (lf 3375389)) (node (node (lf 3959660571) (lf 8855419050058031251528) (lf 3959660571) (lf 3959660571)) (node (lf 14295867593) (lf 1098955282677317644) (lf 14295867593) (lf 14295867593)) (lf 136905372803273) (lf 3260771)) (node (node (lf 1026919682631049348) (lf 1157562552583929868) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 981897982156300426) (lf 16778215444) (lf 981897982156300426) (lf 981897982156300426)) (lf 1135043461982748852) (lf 5829873772398985314328))) (node (node (node (lf 110511187370119) (lf 9150404808059149271080) (lf 110511187370119) (lf 110511187370119)) (node (lf 16174686383) (lf 141304022384682) (lf 16174686383) (lf 16174686383)) (node (lf 1108007568621101266) (lf 134154512400466) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 14093889002893577273406)) (node (node (lf 113810124955783) (lf 9372026949020989390894) (lf 113810124955783) (lf 113810124955783)) (node (lf 4094074909) (lf 1044909887320309768) (lf 4094074909) (lf 4094074909)) (node (lf 14967070935) (lf 1126008766681628714) (lf 14967070935) (lf 14967070935)) (lf 3424553)) (node (node (lf 981886983952621706) (lf 9150666037728258162766) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 47834058006599) (lf 945833992576466958) (lf 47834058006599) (lf 47834058006599)) (lf 200119438671948) (lf 3277173)) (node (node (lf 22542605918217) (lf 141298384551956) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912858300615) (lf 891803990382395412) (lf 114912858300615) (lf 114912858300615)) (lf 140204444672183) (lf 6862900449926877265948))) (node (node (node (lf 10403045515) (lf 9150566937645734903848) (lf 10403045515) (lf 10403045515)) (node (lf 93091568025198314593222676) (lf 1157560360539963508) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14564368537) (lf 945840589646413850) (lf 14564368537) (lf 14564368537)) (lf 2105585)) (node (node (lf 97316511015053) (lf 9371864823832450269238) (lf 97316511015053) (lf 97316511015053)) (node (lf 8523341871) (lf 9224011624975863758860) (lf 8523341871) (lf 8523341871)) (node (lf 1826977) (lf 9224317903835385970762) (lf 1826977) (lf 1826977)) (lf 3440961)) (node (node (lf 10551960982613844549658) (lf 9298276037806919712880) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 57729796874249) (lf 693632410759413774) (lf 57729796874249) (lf 57729796874249)) (lf 139653681889454) (lf 3391869)) (node (node (lf 128104984289445) (lf 2105386) (lf 128104984289445) (lf 128104984289445)) (node (lf 5436448785) (lf 1126034055449444372) (lf 5436448785) (lf 5436448785)) (lf 136905775456441) (lf 9150422815860589019164))) (node (node (node (lf 112711552835723) (lf 7600977387255553949740) (lf 112711552835723) (lf 112711552835723)) (node (lf 16577388711) (lf 9224011622776840503304) (lf 16577388711) (lf 16577388711)) (node (lf 122610245066955) (lf 7305658340891777351716) (lf 122610245066955) (lf 122610245066955)) (lf 3178765)) (node (node (lf 3557007381) (lf 8043744288718243676218) (lf 3557007381) (lf 3557007381)) (node (lf 1564861) (lf 135249326424076) (lf 1564861) (lf 1564861)) (lf 15638241445) (lf 3342667)) (node (node (lf 29140078370853) (lf 1157562552315494408) (lf 29140078370853) (lf 29140078370853)) (node (lf 8560262142083443769480) (lf 9003056021156922195982) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 68727597867093) (lf 8043492064049366286352)) (node (node (lf 3020251149) (lf 141297579278362) (lf 3020251149) (lf 3020251149)) (node (lf 63227757764691) (lf 115459727441956) (lf 63227757764691) (lf 63227757764691)) (lf 69827243499579) (lf 7600833264370896437278))))) (node (node (node (node (node (lf 1138821) (lf 8043618172535514284062) (lf 1138821) (lf 1138821)) (node (lf 846773498580074636) (lf 945840592800858138) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 120410953392339) (lf 11140415526) (lf 120410953392339) (lf 120410953392339)) (lf 140204713140459)) (node (node (lf 112711552868493) (lf 9298077842039919706156) (lf 112711552868493) (lf 112711552868493)) (node (lf 3825639449) (lf 74769609424904) (lf 3825639449) (lf 3825639449)) (node (lf 138003407855819) (lf 945846087204552740) (lf 138003407855819) (lf 138003407855819)) (lf 3244303)) (node (node (lf 10330573028833030774804) (lf 9150666026733141884986) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 1548473) (lf 7748371178268217606156) (lf 1548473) (lf 1548473)) (lf 66528037642313) (lf 3539287)) (node (node (lf 1315079681447624741) (lf 1157509776025010188) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 181424653697099) (lf 9224480000436622770190) (lf 181424653697099) (lf 181424653697099)) (lf 13724918087124272185396) (lf 7600833256674315042832))) (node (node (node (lf 1122313) (lf 6715389554328785485864) (lf 1122313) (lf 1122313)) (node (lf 855780697969049742) (lf 1157536166049300518) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 52232641470535) (lf 115462009143366) (lf 52232641470535) (lf 52232641470535)) (lf 8389615677)) (node (node (lf 1216014783430656015) (lf 9372062976718496792620) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 67624059232283) (lf 693629112224530440) (lf 67624059232283) (lf 67624059232283)) (node (lf 16980353243) (lf 1107976775717437478) (lf 16980353243) (lf 16980353243)) (lf 3473695)) (node (node (lf 50031738740763) (lf 9372062992111659581512) (lf 50031738740763) (lf 50031738740763)) (node (lf 15369576581) (lf 8560235083095773691916) (lf 15369576581) (lf 15369576581)) (lf 1117024664621449384) (lf 3309929)) (node (node (lf 161631833489447) (lf 1157515273717448718) (lf 161631833489447) (lf 161631833489447)) (node (lf 5436448843) (lf 1098962979258581012) (lf 5436448843) (lf 5436448843)) (lf 2023543) (lf 8043492068447412797464))) (node (node (node (lf 110512261177481) (lf 9371783751342576058408) (lf 110512261177481) (lf 110512261177481)) (node (lf 16174686377) (lf 1157540566511796298) (lf 16174686377) (lf 16174686377)) (node (lf 8120901717) (lf 137454523727976) (lf 8120901717) (lf 8120901717)) (lf 17114783935)) (node (node (lf 7600842271574581174410) (lf 7527172400960118521908) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12685107381) (lf 9002956938666584981512) (lf 12685107381) (lf 12685107381)) (node (lf 17114587351) (lf 1108013059601661994) (lf 17114587351) (lf 17114587351)) (lf 3244331)) (node (node (lf 33537050976269) (lf 9372081013107238862932) (lf 33537050976269) (lf 33537050976269)) (node (lf 179226167328839) (lf 90169483231246) (lf 179226167328839) (lf 179226167328839)) (lf 16175161551) (lf 3408249)) (node (node (lf 89464347826477860678565896) (lf 141302814277652) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 13893198023) (lf 108856349114388) (lf 13893198023) (lf 13893198023)) (lf 1144050661371592886) (lf 9371657643955939688476))) (node (node (node (lf 24740957921293) (lf 9298275998224501112872) (lf 24740957921293) (lf 24740957921293)) (node (lf 16443154597) (lf 5682227753418909384712) (lf 16443154597) (lf 16443154597)) (node (lf 67626206978075) (lf 8560181047596826542106) (lf 67626206978075) (lf 67626206978075)) (lf 3350935)) (node (node (lf 114908697043081) (lf 9150666024534118629430) (lf 114908697043081) (lf 114908697043081)) (node (lf 17114325179) (lf 1098955282677137420) (lf 17114325179) (lf 17114325179)) (node (lf 1777873) (lf 9003056058540317540434) (lf 1777873) (lf 1777873)) (lf 3162439)) (node (node (lf 999903581619609742) (lf 137449759055994) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 15638012103) (lf 7748371179367729233934) (lf 15638012103) (lf 15638012103)) (lf 16174948529) (lf 3506559)) (node (node (lf 8560118005452542083208) (lf 14094180434) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14027448521) (lf 108861986488346) (lf 14027448521) (lf 14027448521)) (lf 9445854497302006923448) (lf 8043708243428550230044)))) (node (node (node (node (lf 11074084997) (lf 9371783745845017919518) (lf 11074084997) (lf 11074084997)) (node (lf 103365704188044) (lf 1157560354500165658) (lf 103365704188044) (lf 103365704188044)) (node (lf 14631485651) (lf 127554489745446) (lf 14631485651) (lf 14631485651)) (lf 140204578791611)) (node (node (lf 112711552966797) (lf 8043744281021662281772) (lf 112711552966797) (lf 112711552966797)) (node (lf 8120639513) (lf 1107960283042840584) (lf 8120639513) (lf 8120639513)) (node (lf 9224371956933029675210) (lf 8560181053094384680996) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3522833)) (node (node (lf 118759605141657) (lf 9372062984415078187066) (lf 118759605141657) (lf 118759605141657)) (node (lf 1515697) (lf 9224110704167666089996) (lf 1515697) (lf 1515697)) (lf 1621361844068098120) (lf 3440993)) (node (node (lf 99517413499013) (lf 141296639754252) (lf 99517413499013) (lf 99517413499013)) (node (lf 113813212455051) (lf 344084) (lf 113813212455051) (lf 113813212455051)) (lf 136905641205973) (lf 8043618164838932889616))) (node (node (node (lf 40134926082057) (lf 7379481348182792060968) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288702993) (lf 1157560355305472038) (lf 3288702993) (lf 3288702993)) (node (lf 135804250415315) (lf 137452242026566) (lf 135804250415315) (lf 135804250415315)) (lf 1153060609606975676)) (node (node (lf 96216999387271) (lf 9150485876150976970798) (lf 96216999387271) (lf 96216999387271)) (node (lf 16845873339) (lf 9002704737087451774984) (lf 16845873339) (lf 16845873339)) (node (lf 14832803997) (lf 9076707902657212792870) (lf 14832803997) (lf 14832803997)) (lf 3227941)) (node (node (lf 120409073885339) (lf 9298140910026889052236) (lf 120409073885339) (lf 120409073885339)) (node (lf 15369674885) (lf 9076897039547911536652) (lf 15369674885) (lf 15369674885)) (lf 2056427) (lf 3342701)) (node (node (lf 100616656707719) (lf 1157559254183215118) (lf 100616656707719) (lf 100616656707719)) (node (lf 14832738507) (lf 90162772344852) (lf 14832738507) (lf 14832738507)) (lf 66528440148023) (lf 9371765728147973521432))) (node (node (node (lf 7379454313395251101828) (lf 9371846801737359360040) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12483739828) (lf 1157552661676752978) (lf 12483739828) (lf 12483739828)) (node (lf 8120901657) (lf 7305649328194964455450) (lf 8120901657) (lf 8120901657)) (lf 1056895)) (node (node (lf 9346855575561) (lf 9372026952319524274228) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685058221) (lf 9224479997138087886856) (lf 12685058221) (lf 12685058221)) (node (lf 17114587295) (lf 1126035154961088554) (lf 17114587295) (lf 17114587295)) (lf 3391789)) (node (node (lf 121506572230797) (lf 9298276023513268551766) (lf 121506572230797) (lf 121506572230797)) (node (lf 118211393151111) (lf 111060204470286) (lf 118211393151111) (lf 118211393151111)) (lf 16174932143) (lf 3506553)) (node (node (lf 128104447402149) (lf 10805788698) (lf 128104447402149) (lf 128104447402149)) (node (lf 122609439662223) (lf 137447141097492) (lf 122609439662223) (lf 122609439662223)) (lf 66528440393833) (lf 7600842270470639566876))) (node (node (node (lf 1206988891270283277) (lf 9297942734051098345516) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 1396149973103861798) (lf 9076428662987640897544) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 67626072694811) (lf 9224317877447106904090) (lf 67626072694811) (lf 67626072694811)) (lf 3514795)) (node (node (lf 7674638256168252833928) (lf 9372080996614564446262) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819226783) (lf 91268860657676) (lf 12819226783) (lf 12819226783)) (node (lf 1712289) (lf 9224480037820018114642) (lf 1712289) (lf 1712289)) (lf 3342663)) (node (node (lf 270361) (lf 10805641224) (lf 270361) (lf 270361)) (node (lf 128107668906183) (lf 945833992576647182) (lf 128107668906183) (lf 128107668906183)) (lf 7852679251) (lf 6420169578360718196752)) (node (node (lf 1342104577880981547) (lf 16375881844) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 16174948557) (lf 134150754304026) (lf 16174948557) (lf 16174948557)) (lf 69827377979483) (lf 9298140883638609985564)))) (node (node (node (node (lf 1351813) (lf 9298140884738121613342) (lf 1351813) (lf 1351813)) (node (lf 34637770743847) (lf 1157533966891794468) (lf 34637770743847) (lf 34637770743847)) (node (lf 14564368595) (lf 13288128554) (lf 14564368595) (lf 14564368595)) (lf 1144052860663447738)) (node (node (lf 7527046286980976582794) (lf 9371909854331165917228) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16711622839) (lf 9127149576) (lf 16711622839) (lf 16711622839)) (node (lf 9224362949183415074970) (lf 9002956954059747770404) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3473689)) (node (node (lf 2080612379) (lf 9371864833728054919240) (lf 2080612379) (lf 2080612379)) (node (lf 2105521) (lf 909804095509184524) (lf 2105521) (lf 2105521)) (lf 132506789388489) (lf 3162467)) (node (node (lf 1026919682631073957) (lf 1157552656979132428) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 129207314800843) (lf 15570108436) (lf 129207314800843) (lf 129207314800843)) (lf 139104664330421) (lf 9372026932528314974224))) (node (node (node (lf 92918464454791) (lf 9371729708147047514152) (lf 92918464454791) (lf 92918464454791)) (node (lf 11879702701) (lf 141302814277674) (lf 11879702701) (lf 11879702701)) (node (lf 135804116164807) (lf 135253487173706) (lf 135804116164807) (lf 135804116164807)) (lf 2089087)) (node (node (lf 113810124955787) (lf 9150548926545760272430) (lf 113810124955787) (lf 113810124955787)) (node (lf 1126004373065261210) (lf 9002749773083725561864) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6376054815) (lf 9224471006431507546150) (lf 6376054815) (lf 6376054815)) (lf 3211559)) (node (node (lf 981871590655615114) (lf 9298276018015710412876) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 125358554284164) (lf 693632409685622798) (lf 125358554284164) (lf 125358554284164)) (lf 8389533741) (lf 3506545)) (node (node (lf 100066833784966) (lf 2105364) (lf 100066833784966) (lf 100066833784966)) (node (lf 990906280989769868) (lf 1098968476816801812) (lf 990906280989769868) (lf 990906280989769868)) (lf 13798705064518622036022) (lf 9372026936926361485336))) (node (node (node (lf 9597722763) (lf 8855401018067335692328) (lf 9597722763) (lf 9597722763)) (node (lf 1482805) (lf 1157559260223012968) (lf 1482805) (lf 1482805)) (node (lf 14564384921) (lf 8560036932408750424090) (lf 14564384921) (lf 14564384921)) (lf 2105599)) (node (node (lf 82209907429036952849072136) (lf 9150485880549023481910) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4228309039) (lf 639588115719241740) (lf 4228309039) (lf 4228309039)) (node (lf 1827033) (lf 9076897071433748742214) (lf 1827033) (lf 1827033)) (lf 3350935)) (node (node (lf 34636696870927) (lf 9372026973210245202010) (lf 34636696870927) (lf 34636696870927)) (node (lf 117661570228358) (lf 135249460641806) (lf 117661570228358) (lf 117661570228358)) (lf 139654084772014) (lf 3244411)) (node (node (lf 128105521160359) (lf 11141390374) (lf 128105521160359) (lf 128105521160359)) (node (lf 1712209) (lf 1044950569250865172) (lf 1712209) (lf 1712209)) (lf 113643749955257345633878072) (lf 7896044218846057807900))) (node (node (node (lf 112709673787531) (lf 7527109346167288709164) (lf 112709673787531) (lf 112709673787531)) (node (lf 135802102669479) (lf 7748272096877392019464) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733439131) (lf 9224470999834437779482) (lf 121510733439131) (lf 121510733439131)) (lf 3211529)) (node (node (lf 150638596145172) (lf 9298077849736501100602) (lf 150638596145172) (lf 150638596145172)) (node (lf 516145) (lf 115458116829196) (lf 516145) (lf 516145)) (lf 1917156) (lf 3195211)) (node (node (lf 1319065) (lf 1157552656710696968) (lf 1319065) (lf 1319065)) (node (lf 15638143177) (lf 8560235084195285319694) (lf 15638143177) (lf 15638143177)) (lf 2007157) (lf 8043483056850111528976)) (node (node (lf 1417261) (lf 17249026170) (lf 1417261) (lf 1417261)) (node (lf 16174948497) (lf 11006197796) (lf 16174948497) (lf 16174948497)) (lf 68727731871803) (lf 9372080982320913285148)))) (node (node (node (node (lf 11208351879) (lf 9372026940224896368670) (lf 11208351879) (lf 11208351879)) (node (lf 11879702671) (lf 1125990077601628196) (lf 11879702671) (lf 11879702671)) (node (lf 16443416787) (lf 16375513130) (lf 16443416787) (lf 16443416787)) (lf 2072701)) (node (node (lf 25840603766799) (lf 9150666019036560490540) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416524441) (lf 127552476479496) (lf 12416524441) (lf 12416524441)) (node (lf 6241820701) (lf 9224480012531250675748) (lf 6241820701) (lf 6241820701)) (lf 3391773)) (node (node (lf 6107144219) (lf 9298140907827865796680) (lf 6107144219) (lf 6107144219)) (node (lf 15369609417) (lf 1107962482066276364) (lf 15369609417) (lf 15369609417)) (lf 136905372803241) (lf 3309923)) (node (node (lf 1368103) (lf 141296773791758) (lf 1368103) (lf 1368103)) (node (lf 1053955576194228362) (lf 738675003700232212) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 1135043461982617780) (lf 6862891440528599253016))) (node (node (node (lf 110512261111943) (lf 9297978760649094119464) (lf 110512261111943) (lf 110512261111943)) (node (lf 11879686313) (lf 1157552660871446598) (lf 11879686313) (lf 11879686313)) (node (lf 1108004270019068102) (lf 135254024044626) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 14093889002893308837950)) (node (node (lf 113811198697607) (lf 9372062977818008420398) (lf 113811198697607) (lf 113811198697607)) (node (lf 8389107765) (lf 1107960283043020808) (lf 8389107765) (lf 8389107765)) (node (lf 14967070927) (lf 1098989367538040874) (lf 14967070927) (lf 14967070927)) (lf 3457321)) (node (node (lf 15944730714125) (lf 9372026966613175435342) (lf 15944730714125) (lf 15944730714125)) (node (lf 1468220762757857351) (lf 1044913185855012878) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 200119438671916) (lf 3211639)) (node (node (lf 57727112241189) (lf 17247322132) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027448523) (lf 909818389160312852) (lf 14027448523) (lf 14027448523)) (lf 136905775308983) (lf 7600770212876601507868))) (node (node (node (lf 13624270987) (lf 9298140890235679752232) (lf 13624270987) (lf 13624270987)) (node (lf 12416622757) (lf 1157562559563251828) (lf 12416622757) (lf 12416622757)) (node (lf 16711885001) (lf 1044919782924959770) (lf 16711885001) (lf 16711885001)) (lf 3187075)) (node (node (lf 114908697059469) (lf 8043708257722201391158) (lf 114908697059469) (lf 114908697059469)) (node (lf 8523341855) (lf 9395404812) (lf 8523341855) (lf 8523341855)) (node (lf 1810649) (lf 9076843030437243453514) (lf 1810649) (lf 1810649)) (lf 3473729)) (node (node (lf 86441664369572614550798350) (lf 9372063014101892137072) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 99135754527527676485877768) (lf 7748326143371455447054) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1974385) (lf 3416479)) (node (node (lf 128104447385737) (lf 13288874054) (lf 128104447385737) (lf 128104447385737)) (node (lf 7583965257) (lf 1126035154961088532) (lf 7583965257) (lf 7583965257)) (lf 136905641238745) (lf 9297996768450533867548))) (node (node (node (lf 86321394720901) (lf 7896125292435443646508) (lf 86321394720901) (lf 86321394720901)) (node (lf 135802505322663) (lf 9126969352) (lf 135802505322663) (lf 135802505322663)) (node (lf 138003676356819) (lf 7453232293481722200100) (lf 138003676356819) (lf 138003676356819)) (lf 3244301)) (node (node (lf 5704491029) (lf 8855419042361449857082) (lf 5704491029) (lf 5704491029)) (node (lf 1564857) (lf 137448349712396) (lf 1564857) (lf 1564857)) (lf 2007269) (lf 3277139)) (node (node (lf 1315079681447624741) (lf 1157503178955145228) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1663051) (lf 9076842997451894620174) (lf 1663051) (lf 1663051)) (lf 68727597867061) (lf 6346436645261274316816)) (node (node (lf 3020201997) (lf 1157533966220705818) (lf 3020201997) (lf 3020201997)) (node (lf 6107603027) (lf 127554355527716) (lf 6107603027) (lf 6107603027)) (lf 13946306041455445950554) (lf 7895981169550786134046))))) (node (node (node (node (node (lf 1138823) (lf 8855274911780210950174) (lf 1138823) (lf 1138823)) (node (lf 103365905588388) (lf 1157540563290570778) (lf 103365905588388) (lf 103365905588388)) (node (lf 119861130461395) (lf 108862791794726) (lf 119861130461395) (lf 119861130461395)) (lf 140204713140443)) (node (node (lf 95118293049477) (lf 9371864818334892130348) (lf 95118293049477) (lf 95118293049477)) (node (lf 8120639541) (lf 891787497707831304) (lf 8120639541) (lf 8120639541)) (node (lf 120410684874907) (lf 1098968476816850980) (lf 120410684874907) (lf 120410684874907)) (lf 3440913)) (node (node (lf 10330573028833030774792) (lf 9298239979323086733370) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1548465) (lf 8560027917512914272268) (lf 1548465) (lf 1548465)) (lf 66528037642281) (lf 3318163)) (node (node (lf 99517413531813) (lf 738678858970333196) (lf 99517413531813) (lf 99517413531813)) (node (lf 181425459003467) (lf 10334978068) (lf 181425459003467) (lf 181425459003467)) (lf 13724936101522781667380) (lf 7895981161854204739600))) (node (node (node (lf 22541666230281) (lf 7527046293573482151976) (lf 22541666230281) (lf 22541666230281)) (node (lf 1450033) (lf 1157540564095877158) (lf 1450033) (lf 1450033)) (node (lf 65426781003847) (lf 127556637229126) (lf 65426781003847) (lf 65426781003847)) (lf 114852675792889672658288700)) (node (node (lf 1216014783430770703) (lf 9372080991117006307372) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 67624193450011) (lf 7305604282303086018568) (lf 67624193450011) (lf 67624193450011)) (node (lf 14832853149) (lf 9076689888258703278118) (lf 14832853149) (lf 14832853149)) (lf 3490079)) (node (node (lf 6107389979) (lf 9372081006510169096264) (lf 6107389979) (lf 6107389979)) (node (lf 15369674957) (lf 9002956940865608237068) (lf 15369674957) (lf 15369674957)) (lf 1080992018976014504) (lf 3342697)) (node (node (lf 161631833538599) (lf 1157516373229092878) (lf 161631833538599) (lf 161631833538599)) (node (lf 5167996941) (lf 1107970178647539732) (lf 5167996941) (lf 5167996941)) (lf 69827109511283) (lf 7822194189957278826520))) (node (node (node (lf 110512261243017) (lf 7527172394363048755240) (lf 110512261243017) (lf 110512261243017)) (node (lf 16174686353) (lf 1157559258209747018) (lf 16174686353) (lf 16174686353)) (node (lf 5973385241) (lf 135256305746036) (lf 5973385241) (lf 5973385241)) (lf 17114587327)) (node (node (lf 7600842271574581174406) (lf 9371864822732938641460) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12685107373) (lf 9003056017858387312648) (lf 12685107373) (lf 12685107373)) (node (lf 14967038111) (lf 1126027458379579434) (lf 14967038111) (lf 14967038111)) (lf 3260715)) (node (node (lf 85837127663781805736280076) (lf 8855419057754612645974) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 118211393167559) (lf 91268994875406) (lf 118211393167559) (lf 118211393167559)) (lf 16175161519) (lf 3424633)) (node (node (lf 97318121824421) (lf 141303619682324) (lf 97318121824421) (lf 97318121824421)) (node (lf 14966972619) (lf 111055640805396) (lf 14966972619) (lf 14966972619)) (lf 136356019486902) (lf 8855211860285916020764))) (node (node (node (lf 42333143965709) (lf 9372062974519473537064) (lf 42333143965709) (lf 42333143965709)) (node (lf 1098981675520925860) (lf 6051162634893771505672) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 67626341195803) (lf 8560235090792355086362) (lf 67626341195803) (lf 67626341195803)) (lf 3416479)) (node (node (lf 7674566190327676371080) (lf 9298239977124063477814) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12819292335) (lf 1125976880844013580) (lf 12819292335) (lf 12819292335)) (node (lf 2105561) (lf 9224416987425234813010) (lf 2105561) (lf 2105561)) (lf 3211591)) (node (node (lf 1318945) (lf 1157502079175065608) (lf 1318945) (lf 1318945)) (node (lf 13490512009) (lf 8560027918612425900046) (lf 13490512009) (lf 13490512009)) (lf 1153054011328954544) (lf 3539327)) (node (node (lf 8560118009301034123400) (lf 17248698450) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 16174948559) (lf 111061009776666) (lf 16174948559) (lf 16174948559)) (lf 9445854496202495295672) (lf 8043744272225569259548)))) (node (node (node (node (lf 1122437) (lf 8043708244528061857822) (lf 1122437) (lf 1122437)) (node (lf 846773498580074636) (lf 1157562553523453978) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1744981) (lf 134151559610406) (lf 1744981) (lf 1744981)) (lf 140204578660539)) (node (node (lf 6346382602072256233604) (lf 8855401020266358947884) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12416639157) (lf 1125974681820758024) (lf 12416639157) (lf 12416639157)) (node (lf 8191345281055680184474) (lf 9076707901557701165092) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3358995)) (node (node (lf 972878685320454280) (lf 8855355999663247949896) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1515681) (lf 747674506776330252) (lf 1515681) (lf 1515681)) (lf 1621361844068098088) (lf 3490145)) (node (node (lf 125906229502117) (lf 1157533965281181708) (lf 125906229502117) (lf 125906229502117)) (node (lf 129207314784459) (lf 13288128532) (lf 129207314784459) (lf 129207314784459)) (lf 136905641205941) (lf 9298077826646756917264))) (node (node (node (lf 1188989885655154697) (lf 7895990182247599030312) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 3288670225) (lf 1157562554328760358) (lf 3288670225) (lf 3288670225)) (node (lf 135804250415303) (lf 115462277578826) (lf 135804250415303) (lf 135804250415303)) (lf 9445872513900345000124)) (node (node (lf 113809185431687) (lf 9371846805035894243374) (lf 113809185431687) (lf 113809185431687)) (node (lf 12819325083) (lf 9224065665972369047560) (lf 12819325083) (lf 12819325083)) (node (lf 14832738461) (lf 9224281855247157641254) (lf 14832738461) (lf 14832738461)) (lf 3309861)) (node (node (lf 120409073901723) (lf 9150666036628746534988) (lf 120409073901723) (lf 120409073901723)) (node (lf 125358554317000) (lf 9224470992137856385036) (lf 125358554317000) (lf 125358554317000)) (lf 1925323) (lf 3285391)) (node (node (lf 100617059360903) (lf 1157560353694859278) (lf 100617059360903) (lf 100617059360903)) (node (lf 13758980237) (lf 891802890870751252) (lf 13758980237) (lf 13758980237)) (lf 69826975031351) (lf 8043618169236979400728))) (node (node (node (lf 7379454317793297612932) (lf 9298077839840896450600) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1491124) (lf 1157559258746617938) (lf 1491124) (lf 1491124)) (node (lf 14564384981) (lf 7748371185964799000602) (lf 14564384981) (lf 14564384981)) (lf 1056893)) (node (node (lf 44533509398537) (lf 9372080995515052818484) (lf 44533509398537) (lf 44533509398537)) (node (lf 12685058205) (lf 639588114242846732) (lf 12685058205) (lf 12685058205)) (node (lf 778321) (lf 7748542346939895201862) (lf 778321) (lf 778321)) (lf 3391797)) (node (node (lf 990895282853224602) (lf 9372081014206750490710) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 117661570236615) (lf 115458251046926) (lf 117661570236615) (lf 117661570236615)) (lf 15772278959) (lf 3539321)) (node (node (lf 97318121824393) (lf 17248239642) (lf 97318121824393) (lf 97318121824393)) (node (lf 13893165199) (lf 945864778902454292) (lf 13893165199) (lf 13893165199)) (lf 113643749955258445950943288) (lf 6863008536317934354460))) (node (node (node (lf 1207006484530069517) (lf 9297969755648862617644) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 1396180759832100919) (lf 639585915219591176) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 67626072629275) (lf 9003056027753991962650) (lf 67626072629275) (lf 67626072629275)) (lf 3547567)) (node (node (lf 221205) (lf 8043681238323460374586) (lf 221205) (lf 221205)) (node (lf 17114325167) (lf 9395585036) (lf 17114325167) (lf 17114325167)) (node (lf 9445732885817342951584) (lf 9076897090125446414440) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3457353)) (node (node (lf 270353) (lf 17248092168) (lf 270353) (lf 270353)) (node (lf 128106595147913) (lf 1044913185855193102) (lf 128106595147913) (lf 128106595147913)) (lf 8255365235) (lf 6862891436130552741904)) (node (node (lf 163830319906859) (lf 17248977012) (lf 163830319906859) (lf 163830319906859)) (node (lf 14027432081) (lf 135250265948186) (lf 14027432081) (lf 14027432081)) (lf 69827377979451) (lf 9371927859933582409756)))) (node (node (node (node (lf 9597689991) (lf 9371927861033094037534) (lf 9597689991) (lf 9597689991)) (node (lf 25841409253391) (lf 1157540563961659428) (lf 25841409253391) (lf 25841409253391)) (node (lf 134704738771155) (lf 13556596778) (lf 134704738771155) (lf 134704738771155)) (lf 1144052860663316666)) (node (node (lf 7527046286980775231620) (lf 9150566939844758159404) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12416622761) (lf 108860778528776) (lf 12416622761) (lf 12416622761)) (node (lf 9224371956382669815962) (lf 9224317882944665042980) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3490073)) (node (node (lf 32437673631771) (lf 8855401035659521736776) (lf 32437673631771) (lf 32437673631771)) (node (lf 2105505) (lf 945832893065019404) (lf 2105505) (lf 2105505)) (lf 132506789388457) (lf 3195235)) (node (node (lf 1026915284316102788) (lf 1157559254048997388) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 120410416439435) (lf 16375513108) (lf 120410416439435) (lf 120410416439435)) (lf 134705544077493) (lf 9372062961325334003728))) (node (node (node (lf 110510650499207) (lf 7379517376979811090472) (lf 110510650499207) (lf 110510650499207)) (node (lf 11879702697) (lf 141303619682346) (lf 11879702697) (lf 11879702697)) (node (lf 9076798002144061571270) (lf 137452510462026) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 14093889002893577470046)) (node (node (lf 113811198697611) (lf 9150666020136072118318) (lf 113811198697611) (lf 113811198697611)) (node (lf 8389107771) (lf 747672307753074696) (lf 8389107771) (lf 8389107771)) (node (lf 6375989279) (lf 9224480013630762303526) (lf 6375989279) (lf 6375989279)) (lf 3309863)) (node (node (lf 981886983952629915) (lf 9372062994310682837068) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 125358554316932) (lf 738668406630416398) (lf 125358554316932) (lf 125358554316932)) (lf 7583932461) (lf 3178869)) (node (node (lf 100067236438150) (lf 90170758299668) (lf 100067236438150) (lf 100067236438150)) (node (lf 1695823) (lf 1125990074983677972) (lf 1695823) (lf 1695823)) (lf 13798732086116386258998) (lf 9372080980121890029592))) (node (node (node (lf 10403029131) (lf 9150548923247225389096) (lf 10403029131) (lf 10403029131)) (node (lf 64324987297813) (lf 1157560359734657128) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564368585) (lf 9076545766473557393434) (lf 14564368585) (lf 14564368585)) (lf 2105597)) (node (node (lf 82209907429036952849055752) (lf 9371846809433940754486) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4228309023) (lf 7748272099076415275020) (lf 4228309023) (lf 4228309023)) (node (lf 1827025) (lf 8560235117180634153034) (lf 1827025) (lf 1827025)) (lf 3375425)) (node (node (lf 52228882915343) (lf 9298276025712291807322) (lf 52228882915343) (lf 52228882915343)) (node (lf 1646665) (lf 137448483930126) (lf 1646665) (lf 1646665)) (lf 131957100495022) (lf 3277179)) (node (node (lf 128104447402121) (lf 17248337958) (lf 128104447402121) (lf 128104447402121)) (node (lf 7583965263) (lf 1126027458379579412) (lf 7583965263) (lf 7583965263)) (lf 136905775554793) (lf 8043618171436002656284))) (node (node (node (lf 95118293049483) (lf 8043618180232095678508) (lf 95118293049483) (lf 95118293049483)) (node (lf 12819292327) (lf 9002650693891923230728) (lf 12819292327) (lf 12819292327)) (node (lf 138003542139083) (lf 9224480007033692536858) (lf 138003542139083) (lf 138003542139083)) (lf 3293449)) (node (node (lf 1946361877) (lf 8043708259921224646714) (lf 1946361877) (lf 1946361877)) (node (lf 1056831) (lf 127552744914956) (lf 1056831) (lf 1056831)) (lf 16443580645) (lf 3244363)) (node (node (lf 1319057) (lf 1157559253780561928) (lf 1319057) (lf 1319057)) (node (lf 14564270217) (lf 9002956941965119864846) (lf 14564270217) (lf 14564270217)) (lf 68727597867123) (lf 6346391609265000529936)) (node (node (lf 24741897609229) (lf 1157515274522755098) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 108862657576996) (lf 1728595) (lf 1728595)) (lf 69827243696219) (lf 6346436652957855711262)))) (node (node (node (node (lf 13355835527) (lf 9372062969021915398174) (lf 13355835527) (lf 13355835527)) (node (lf 12819226791) (lf 1157562554194542628) (lf 12819226791) (lf 12819226791)) (node (lf 16443449557) (lf 16509747242) (lf 16443449557) (lf 16443449557)) (lf 8389615733)) (node (node (lf 43432789811215) (lf 9298239971626505338924) (lf 43432789811215) (lf 43432789811215)) (node (lf 16711622825) (lf 134149546344456) (lf 16711622825) (lf 16711622825)) (node (lf 8389369885) (lf 891803990382428198) (lf 8389369885) (lf 8389369885)) (lf 3440925)) (node (node (lf 50031738724379) (lf 9371927884122838220872) (lf 50031738724379) (lf 50031738724379)) (node (lf 13758963845) (lf 1125976880844193804) (lf 13758963845) (lf 13758963845)) (lf 132506789159081) (lf 3342691)) (node (node (lf 30239724216359) (lf 10805690382) (lf 30239724216359) (lf 30239724216359)) (node (lf 1053962173263995018) (lf 84665214124052) (lf 1053962173263995018) (lf 1053962173263995018)) (lf 1117027413064843444) (lf 7600761203478323494936))) (node (node (node (lf 92918464454789) (lf 9371765736944066543656) (lf 92918464454789) (lf 92918464454789)) (node (lf 11879686289) (lf 1157559257941311558) (lf 11879686289) (lf 11879686289)) (node (lf 1108007568621101254) (lf 137453047332946) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 17114816759)) (node (node (lf 6420178585566483398790) (lf 9372080992216517935150) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 4094009373) (lf 1125974681820938248) (lf 4094009373) (lf 4094009373)) (node (lf 17114587355) (lf 1126010965704917034) (lf 17114587355) (lf 17114587355)) (lf 3522857)) (node (node (lf 33537051025429) (lf 9298276019115222040654) (lf 33537051025429) (lf 33537051025429)) (node (lf 1468220762757857351) (lf 1098956382188765198) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 200118633070636) (lf 3252619)) (node (node (lf 31338833174537) (lf 141300532297748) (lf 31338833174537) (lf 31338833174537)) (node (lf 14027448519) (lf 1044926379994693652) (lf 14027448519) (lf 14027448519)) (lf 140204310192311) (lf 7822131141761518780444))) (node (node (node (lf 13624369291) (lf 9371927866530652176424) (lf 13624369291) (lf 13624369291)) (node (lf 16443187381) (lf 1157562559697469558) (lf 16443187381) (lf 16443187381)) (node (lf 14564270233) (lf 1098962979258712090) (lf 14564270233) (lf 14564270233)) (lf 3219847)) (node (node (lf 114908697059465) (lf 9298086854736732602422) (lf 114908697059465) (lf 114908697059465)) (node (lf 12819325111) (lf 738667307118788620) (lf 12819325111) (lf 12819325111)) (node (lf 1810641) (lf 9076897073632771997770) (lf 1810641) (lf 1810641)) (lf 3506497)) (node (node (lf 10551960982613844549646) (lf 9372081028500401651824) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 12101532535098593320968) (lf 8559982882616152113166) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 13577380161131920359472) (lf 3506557)) (node (node (lf 6789194545579406164104) (lf 17248600134) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5436416017) (lf 90170288537626) (lf 5436416017) (lf 5436416017)) (lf 136905641238713) (lf 9371783744745506291740))) (node (node (node (lf 112709673787525) (lf 8043699245025388494892) (lf 112709673787525) (lf 112709673787525)) (node (lf 1107989974287311014) (lf 693629111150739464) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 122610245066907) (lf 9002758795676143108132) (lf 122610245066907) (lf 122610245066907)) (lf 3293453)) (node (node (lf 5704687637) (lf 9150566947541339553850) (lf 5704687637) (lf 5704687637)) (node (lf 1564849) (lf 7748326142271943819276) (lf 1564849) (lf 1564849)) (lf 16443547813) (lf 3391829)) (node (node (lf 160531650773029) (lf 141296639574028) (lf 160531650773029) (lf 160531650773029)) (node (lf 50033081294923) (lf 9224416950041839468558) (lf 50033081294923) (lf 50033081294923)) (lf 66528305913909) (lf 8855193839290336739344)) (node (node (lf 90671650296583557193433100) (lf 1157536165243994138) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 63228026216531) (lf 134151425392676) (lf 63228026216531) (lf 63228026216531)) (lf 13946306041455445950522) (lf 8043564129339985739806))))) (node (node (node (node (node (lf 9262121092) (lf 9150422816960100646942) (lf 9262121092) (lf 9262121092)) (node (lf 96768634421388) (lf 1157552657918656538) (lf 96768634421388) (lf 96768634421388)) (node (lf 14363033811) (lf 111061815083046) (lf 14363033811) (lf 14363033811)) (lf 139105067163867)) (node (node (lf 112710479093893) (lf 8855364991469339918380) (lf 112710479093893) (lf 112710479093893)) (node (lf 3825541145) (lf 945830694041583624) (lf 3825541145) (lf 3825541145)) (node (lf 138003407855771) (lf 1107975676205809700) (lf 138003407855771) (lf 138003407855771)) (lf 3457297)) (node (node (lf 84628054252200188107194376) (lf 9372026955618059157562) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1548449) (lf 9002749775282748817420) (lf 1548449) (lf 1548449)) (lf 62129453998121) (lf 3375457)) (node (node (lf 99517145063557) (lf 1157515273583230988) (lf 99517145063557) (lf 99517145063557)) (node (lf 181425459019851) (lf 11006148628) (lf 181425459019851) (lf 181425459019851)) (lf 139104933028053) (lf 8855211853688846254096))) (node (node (node (lf 40133852274697) (lf 8043555127638289121320) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288719405) (lf 1157552658723962918) (lf 3288719405) (lf 3288719405)) (node (lf 12618104422856315822162) (lf 134153707094086) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 139105067245757)) (node (node (lf 96216999387275) (lf 8043618181331607306286) (lf 96216999387275) (lf 96216999387275)) (node (lf 67623924883483) (lf 7748326140072920563720) (lf 67623924883483) (lf 67623924883483)) (node (lf 14832804045) (lf 8560199068592405823526) (lf 14832804045) (lf 14832804045)) (lf 3178789)) (node (node (lf 102815008792731) (lf 8855401037858544992332) (lf 102815008792731) (lf 102815008792731)) (node (lf 14295867525) (lf 9224317869750525509644) (lf 14295867525) (lf 14295867525)) (lf 1117020815994978472) (lf 3178861)) (node (node (lf 100617059377319) (lf 141296773971982) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027432139) (lf 1125984577425457172) (lf 14027432139) (lf 14027432139)) (lf 69827109511255) (lf 7895981166252251250712))) (node (node (node (lf 6198790635083801870468) (lf 7896107275837910876200) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8855234388183685070992) (lf 1157560357721391178) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8120901705) (lf 137455329034356) (lf 8120901705) (lf 8120901705)) (lf 9445881521099733975230)) (node (node (lf 7600842271574514024582) (lf 8855419039062914973748) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12685107357) (lf 9076897037348888281096) (lf 12685107357) (lf 12685107357)) (node (lf 17114587343) (lf 1108019656671526954) (lf 17114587343) (lf 17114587343)) (lf 3309867)) (node (node (lf 85837127663781805736230924) (lf 9150666042126304673878) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 113812943986823) (lf 9529802766) (lf 113812943986823) (lf 113812943986823)) (lf 17114734799) (lf 3449251)) (node (node (lf 101716168335525) (lf 141303753916436) (lf 101716168335525) (lf 101716168335525)) (node (lf 13893197967) (lf 127550328487956) (lf 13893197967) (lf 13893197967)) (lf 139654554370230) (lf 6715398554930970476572))) (node (node (node (lf 42334217707533) (lf 9372080988917983051816) (lf 42334217707533) (lf 42334217707533)) (node (lf 1499191) (lf 630578717441228808) (lf 1499191) (lf 1499191)) (node (lf 67626072694859) (lf 9002956948562189631514) (lf 67626072694859) (lf 67626072694859)) (lf 3449251)) (node (node (lf 7674638256168252850316) (lf 9372026953419035902006) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12819292319) (lf 84671790792716) (lf 12819292319) (lf 12819292319)) (node (lf 1777825) (lf 9076897078030818508882) (lf 1777825) (lf 1777825)) (lf 3227975)) (node (node (lf 270367) (lf 1157503178686709768) (lf 270367) (lf 270367)) (node (lf 128107132035271) (lf 9002749776382260445198) (lf 128107132035271) (lf 128107132035271)) (lf 7986913395) (lf 5756068777307456864272)) (node (node (lf 8560118009301034107016) (lf 15570575464) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14027448465) (lf 115459056353306) (lf 14027448465) (lf 14027448465)) (lf 2056315) (lf 8855419025868775440412)))) (node (node (node (node (lf 11074117765) (lf 8855419026968287068190) (lf 11074117765) (lf 11074117765)) (node (lf 1433647) (lf 1157516374705487908) (lf 1433647) (lf 1433647)) (node (lf 64327135158293) (lf 135251071254566) (lf 64327135158293) (lf 64327135158293)) (lf 138004481663163)) (node (node (lf 7526974222789667537028) (lf 9150548925446248644652) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12416639145) (lf 84671522357256) (lf 12416639145) (lf 12416639145)) (node (lf 9224371956933029675162) (lf 9224281854147646013476) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3408153)) (node (node (lf 972878685320454280) (lf 9150503904843137646664) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 2105529) (lf 7305658327697637818380) (lf 2105529) (lf 2105529)) (lf 1621357445551554600) (lf 3514795)) (node (node (lf 125906229436549) (lf 945844441829752844) (lf 125906229436549) (lf 125906229436549)) (node (lf 120410282221707) (lf 13556596756) (lf 120410282221707) (lf 120410282221707)) (lf 136905641074869) (lf 9371864802941729341456))) (node (node (node (lf 1188989886728896521) (lf 8855220874082240544808) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 7583703081) (lf 141300532297770) (lf 7583703081) (lf 7583703081)) (node (lf 122609976631495) (lf 127556905664586) (lf 122609976631495) (lf 122609976631495)) (lf 1153060609606779068)) (node (node (lf 96217938927759) (lf 9298077843139431333934) (lf 96217938927759) (lf 96217938927759)) (node (lf 16845889723) (lf 7305649318299359805448) (lf 16845889723) (lf 16845889723)) (node (lf 8523604059) (lf 9076843010646034153510) (lf 8523604059) (lf 8523604059)) (lf 3326245)) (node (node (lf 120409073868939) (lf 9298239989218691383372) (lf 120409073868939) (lf 120409073868939)) (node (lf 116561924391044) (lf 9224479999337111142412) (lf 116561924391044) (lf 116561924391044)) (lf 16846250187) (lf 3457393)) (node (node (lf 100067236446375) (lf 1157562552718147598) (lf 100067236446375) (lf 100067236446375)) (node (lf 14027432077) (lf 945846087204503572) (lf 14027432077) (lf 14027432077)) (lf 13798732086666477846614) (lf 9371864807339775852568))) (node (node (node (lf 7379454317793767399558) (lf 9371864816135868874792) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1523892) (lf 1157560358258262098) (lf 1523892) (lf 1523892)) (node (lf 14564384969) (lf 8560027925209495666714) (lf 14564384969) (lf 14564384969)) (lf 1056889)) (node (node (lf 82208726765350394861289480) (lf 8043618185729653817398) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16980091061) (lf 5682236762817187397644) (lf 16980091061) (lf 16980091061)) (node (lf 106390194915959185433296928) (lf 9002956972751445442630) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3424565)) (node (node (lf 8117414157133615939724) (lf 9150666044325327929434) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 113263121064070) (lf 127552879132686) (lf 113263121064070) (lf 113263121064070)) (lf 17114456239) (lf 3187075)) (node (node (lf 128104984289447) (lf 11007172644) (lf 128104984289447) (lf 128104984289447)) (node (lf 14966972559) (lf 1098989367538040852) (lf 14966972559) (lf 14966972559)) (lf 113643749955258445950812216) (lf 9371765730346996776988))) (node (node (node (lf 1207006484530167821) (lf 7896026213243641315372) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 12416639143) (lf 78074452492296) (lf 12416639143) (lf 12416639143)) (node (lf 121510733439179) (lf 9076843004048964386842) (lf 121510733439179) (lf 121510733439179)) (lf 3383707)) (node (node (lf 679957) (lf 8043699252721969889338) (lf 679957) (lf 679957)) (node (lf 17114325151) (lf 108861046964236) (lf 17114325151) (lf 17114325151)) (node (lf 2900082) (lf 9224480056511715786868) (lf 2900082) (lf 2900082)) (lf 3539273)) (node (node (lf 1319071) (lf 1157515273314795528) (lf 1319071) (lf 1319071)) (node (lf 15638077641) (lf 1125977980355821582) (lf 15638077641) (lf 15638077641)) (lf 7986896979) (lf 7600761199080276983824)) (node (node (lf 163831125213227) (lf 17248993398) (lf 163831125213227) (lf 163831125213227)) (node (lf 16174948553) (lf 137449289236506) (lf 16174948553) (lf 16174948553)) (lf 68727732068443) (lf 9150666010240467468316)))) (node (node (node (node (lf 11208302727) (lf 9150666011339979096094) (lf 11208302727) (lf 11208302727)) (node (lf 97318524477583) (lf 1157552658589745188) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832804051) (lf 14093533226) (lf 14832804051) (lf 14832804051)) (lf 1135045110511911098)) (node (node (lf 7527046286980976582788) (lf 9298140892434703007788) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12416622745) (lf 111059801817096) (lf 12416622745) (lf 12416622745)) (node (lf 8389369947) (lf 9076897052742051069988) (lf 8389369947) (lf 8389369947)) (lf 3522841)) (node (node (lf 50029859676187) (lf 9150548940839411433544) (lf 50029859676187) (lf 50029859676187)) (node (lf 9445588753034933305504) (lf 1044912086343565324) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 136904835899561) (lf 3228003)) (node (node (lf 1026919682362613892) (lf 1157560353560641548) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1053962173398221003) (lf 16509747220) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 1135043461982748884) (lf 9372080975723843518480))) (node (node (node (lf 92919001325703) (lf 8855256902879259574312) (lf 92919001325703) (lf 92919001325703)) (node (lf 11879702673) (lf 141303753916458) (lf 11879702673) (lf 11879702673)) (node (lf 999917878962176198) (lf 127557442535506) (lf 999917878962176198) (lf 999917878962176198)) (lf 115457138711704186634616894)) (node (node (lf 96217938911367) (lf 9298239972726016966702) (lf 96217938911367) (lf 96217938911367)) (node (lf 4094074925) (lf 9076545756577952743432) (lf 4094074925) (lf 4094074925)) (node (lf 8523603999) (lf 945864778902454314) (lf 8523603999) (lf 8523603999)) (lf 3326247)) (node (node (lf 981886983818403978) (lf 9372081008709192351820) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1630279) (lf 78068144308238) (lf 1630279) (lf 1630279)) (lf 8389238829) (lf 3228021)) (node (node (lf 1384489) (lf 141298250317844) (lf 1384489) (lf 1384489)) (node (lf 43435743043599) (lf 91262283989012) (lf 43435743043599) (lf 43435743043599)) (lf 140204444672215) (lf 6346391615862070296604))) (node (node (node (lf 13624254603) (lf 8855419032465845207080) (lf 13624254603) (lf 13624254603)) (node (lf 11363716799950966136868) (lf 1157562558757945448) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16711885013) (lf 891797393312661530) (lf 16711885013) (lf 16711885013)) (lf 2105593)) (node (node (lf 79724190736521) (lf 9298077847537477845046) (lf 79724190736521) (lf 79724190736521)) (node (lf 4228243487) (lf 9002650696090946486284) (lf 4228243487) (lf 4228243487)) (node (lf 2105567) (lf 9002956974950468698186) (lf 2105567) (lf 2105567)) (lf 3408193)) (node (node (lf 52231030431771) (lf 9372063002007264231514) (lf 52231030431771) (lf 52231030431771)) (node (lf 57729259986953) (lf 6051225688587089690638) (lf 57729259986953) (lf 57729259986953)) (lf 139654084542638) (lf 3375485)) (node (node (lf 97318121808009) (lf 1318954) (lf 97318121808009) (lf 97318121808009)) (node (lf 5436465169) (lf 1108019656671526932) (lf 5436465169) (lf 5436465169)) (lf 136905775456473) (lf 8855274910680699322396))) (node (node (node (lf 112710479093899) (lf 7527172396562072010796) (lf 112710479093899) (lf 112710479093899)) (node (lf 16577454263) (lf 9076437670186895654920) (lf 16577454263) (lf 16577454263)) (node (lf 121510733373595) (lf 747687700915863588) (lf 121510733373595) (lf 121510733373595)) (lf 3326217)) (node (node (lf 5704458261) (lf 8043735281518988918842) (lf 5704458261) (lf 5704458261)) (node (lf 96718788214909369626001440) (lf 134149814779916) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1908965) (lf 3293515)) (node (node (lf 1351717) (lf 1157560353292206088) (lf 1351717) (lf 1351717)) (node (lf 15638012041) (lf 9224317870850037137422) (lf 15638012041) (lf 15638012041)) (lf 66528306159669) (lf 6862900443329807499280)) (node (node (lf 3020251173) (lf 1157516374034399258) (lf 3020251173) (lf 3020251173)) (node (lf 50033618231379) (lf 111061680865316) (lf 50033618231379) (lf 50033618231379)) (lf 69827243696187) (lf 7527046288075924013086)))) (node (node (node (node (lf 13356032135) (lf 9372080983420424912926) (lf 13356032135) (lf 13356032135)) (node (lf 11745419407) (lf 91270269976614) (lf 11745419407) (lf 11745419407)) (node (lf 1098999269854716114) (lf 16778215466) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 68727732084797)) (node (node (lf 43433863553039) (lf 9372026947921477763116) (lf 43433863553039) (lf 43433863553039)) (node (lf 16711622809) (lf 135249057988616) (lf 16711622809) (lf 16711622809)) (node (lf 14832853205) (lf 1044926379994726438) (lf 14832853205) (lf 14832853205)) (lf 3490077)) (node (node (lf 3959676955) (lf 9298239987019668127816) (lf 3959676955) (lf 3959676955)) (node (lf 15369674953) (lf 9002902897670079692812) (lf 15369674953) (lf 15369674953)) (lf 136904835670185) (lf 3178857)) (node (node (lf 1324087980348211239) (lf 17248141326) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1053962173398212746) (lf 945840589646282772) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 1135041811574325428) (lf 8043483061248158040088))) (node (node (node (lf 110512261111941) (lf 8043618178033072422952) (lf 110512261111941) (lf 110512261111941)) (node (lf 16174686381) (lf 1157560357452955718) (lf 16174686381) (lf 16174686381)) (node (lf 1108007568553951430) (lf 134155988795496) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 17114816735)) (node (node (lf 7600770206283894702214) (lf 9371765743541136310324) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8389107757) (lf 9002902895471056437256) (lf 8389107757) (lf 8389107757)) (node (lf 14967070879) (lf 1108000964973576234) (lf 14967070879) (lf 14967070879)) (lf 3162411)) (node (node (lf 51129237069845) (lf 9372081009808703979598) (lf 51129237069845) (lf 51129237069845)) (node (lf 179225630408775) (lf 1125977980355641358) (lf 179225630408775) (lf 179225630408775)) (lf 200119438377004) (lf 3277175)) (node (node (lf 57727112241161) (lf 141300800765972) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912858267791) (lf 1107976775717404692) (lf 114912858267791) (lf 114912858267791)) (lf 139654621749462) (lf 8043492070646436053020))) (node (node (node (lf 909811796654784651) (lf 9298239969427482083368) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 12685058213) (lf 630578715964833800) (lf 12685058213) (lf 12685058213)) (node (lf 16711884953) (lf 1107970178647670810) (lf 16711884953) (lf 16711884953)) (lf 3252619)) (node (node (lf 114910844559503) (lf 9371900852629469298742) (lf 114910844559503) (lf 114910844559503)) (node (lf 12819325103) (lf 945832893064839180) (lf 12819325103) (lf 12819325103)) (node (lf 2105565) (lf 9224471026222716846154) (lf 2105565) (lf 2105565)) (lf 3522881)) (node (node (lf 999903581619609754) (lf 9372081032898448162936) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 14027399367) (lf 9002704740385986658318) (lf 14027399367) (lf 14027399367)) (lf 16175145169) (lf 3359103)) (node (node (lf 8560118009301034123428) (lf 13557309514) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7583965201) (lf 91269800181786) (lf 7583965201) (lf 7583965201)) (lf 9445854497302812360920) (lf 9371864809538799108124))) (node (node (node (lf 95118293082253) (lf 8855355984270085161004) (lf 95118293082253) (lf 95118293082253)) (node (lf 3825655833) (lf 738665108095533064) (lf 3825655833) (lf 3825655833)) (node (lf 138003676356811) (lf 9076545771971115532324) (lf 138003676356811) (lf 138003676356811)) (lf 3326221)) (node (node (lf 29139004497941) (lf 9298140900131284402234) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564833) (lf 8559982881516640485388) (lf 1564833) (lf 1564833)) (lf 1876133) (lf 3359063)) (node (node (lf 160532187643941) (lf 10805673996) (lf 160532187643941) (lf 160532187643941)) (node (lf 1486237360290627659) (lf 9076897040647423164430) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 13724936103172250681428) (lf 9297915697060171284496)) (node (node (lf 97318390243469) (lf 945840589646340122) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107619411) (lf 135250937036836) (lf 6107619411) (lf 6107619411)) (lf 13946297033705831219258) (lf 7600896314765679738910))))))
set_option maxRecDepth 524288 in
private def p25033 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc7446a84470cb2239c46f86bd01061e241188ddd1b991af646f86530cae23a432a88eb11b215ec45f8dbb0f560a2c32c88e7063a2354281844707b60c4c184820d02ee06141ae883d0dde08bc0e1866d0d792366329865711d236ec3d5828b0cb2239c18e88d50a06111c1ed865511d619242e985310e92236433486ed06ba237e3298dbb0f560c7446a8023004e37243c4487183b606523e7c53310e10c76329865911ce1954475831d1b9d1aee32b865509f6165a2d0c0ab015a155a24ccd4901d10c76329865911ce0c7441e85a10046195447584e5061e14cc4388dc90f1200946ec431d8ca61964473865511d614cc4388ddb0b42008c32b88e90c92139426f8315061e0c2418c88df0af2110c24c831d0a02174c3a186650dfa104408787ab0202372a18ec6550ca623ac18e865911ce1684011853310e213a42728313061e0c241bc81e5003e375c10445a18ca6195c474865911ce19544758313061e1aec2808505107a1f3c0f385330a6213fc43888d9030a0c6445f85a10af625d23e7c6530cb2239c32a88eb1b9e194c32c88e70cae23a435d8505107a010c3c480450f5600fc01d8dd51ba613a426f8315061237841d983190636378c6de887100c61f3c0a78de580ba001a6dec6530cb2239c32b88e90a0a20f432a8313061208346de81850b41378e32a865311d6195c47488df0af2196447383130612265429985a110e206141064de18ca6196447383df0cae23a4225816b00c2377e06a8ddd8d0a199c6e8c69102091aee6ed8dd10d75376e329865711d21394187828b1baa37666b987aa9baf01e400346bb8ca6195c47488df0caa23ac2bc86bb12e625d427a85968d77194c32b88e911be110c32a88eb0af219242e987490cd21aec3a286670d0a1964473853111b214cc43883130612374c6e6820d06360ddc0bb8a53038616840c2883c9b9b0184041878902da37326eac289051620f402287aa9ba708bc118883d00861e226e8c6530cb2239c32a88eb0632373e29888d89b9b0f7c06a4dcb8f9e022c0a847598eb61d6267eccfd03dd372627483150626020c075465b8cb61a9c0c04dc79ab2068a6dec6550ca623ac32b88e911be15e46de46978cda1a5a6e2c3190b2d370e01d803f000d37064e385cb138536fe3a787129b7b2714329830909be0c540a887cf1b7603d43d54dbb89ca0c54187810a9b730ac41284db789fa34aa6dac059027136ce32b86530b7d36c602a80068ce31d3c3384d518caa194c30884870cc11ade35b8d51068136be1898301003e00741114dad80b2001a6d5c255030136a632c865309e215426d3c653098e13b26d2c23b030a07726c5c4d70ca6362a6d1c30109ae05826d0c05501211d7e26786370ebe1c1a6cfc2330411367611a8055000e04c46cdc2df1b05363e1f184bb136e363c276838908aa0cd22b2c65907de15926ccc1a903b9365e32c8564936f127c2508334936b26dc4da83169b2b0e241e846d78dae0bda67dc4ef19f607b26c7c3e31b1e13b26c9c389076536460c281e69b1f0d841e84d8d868e001a6c5c3d10a5a154a6c4c0550119361e33687109b0b199c3a24d838352088a386c66b0e1a133a6c0c4d307a135fe1a380208ebf1d843af4d7d83ca007c1bc4d7b89ee0cca6bcc2af1aef09d4128451f8a3e1792510c23b0596061450dc987130a0c5a367ca1b143a0c5a34ec14704b21a743a386ce821305cc0844a1f943e288418b4d75803e001a694c3831a5207ba6b9c17302191ace27786b3034135c667a86f28d071cf43414d6f89fe13ca6b6c63d0b8d35ae29584f28c77192c31d4d698ca2157417b872f0e621b6a6b3c73d0ea535961b1834c8dff1d8437f47278e9e1c9a6b1cd290709358632d87270a7121ae32a886b115d1bde18983090d87004c008820c8cc3066c32c86550ca60c4c180852b0c22184c23082a10aa2154c1da820f04460f1c33086c28dd31c1437446619a2e07c436386610dee0e1c4f046c393f2355c4fe465f8cbe1b0a6afc20f03e1357610a81f09ab706840bf8d599a661ac26a4c0531a6d1b2632c86571a91198e33186c89aaf0e1c69481f09aab347419f4d538cc61ada6a8c6630dd51a063a886809a9f002c0ca4d4d876e34626a5c6590cae14842918355036e0cfc0d086e90e0a1ad2471c6590cae141c28488e29a93141c28489469a8f00346884d199a3213ba37ac73d0de91abe33186ae9a8b0c4c184805700220eb410280949a8707dc6a0c1811a7f34cc35f4d3d89de1c6437dc72d0df534ee1b185209a7313bc359c6b30ea21c5269bc011000d34d620d85969a671d3c35346798e9e19e2698cd25070933e667c86f49a5f00d40744d2d80a60302695c6570caa098c2cc4d198e36349c1c3486b8cb2195468c886a9a531b1c693c7050ded349637b84ef0cc21c6a691c01d000d34861c38d1f8686347637286f29a37195c32984330b7d346632c86550a6a14dc45b486b90d614c4434465d8d82197435981a09a2f03b44dd4d1583f60e9409d806e9a2700240298d11802a001a687c053000d34360fb81809a1713bc1a18d098e2a1b963a886e48d871b0c0f74d0789de33ec0f84d058e7a1b0a681c65f0e2f1c5c2774d0183f20e9443e4cff886e16fa67ec4ef19f71b0c67cc73d0e2d33de3608cf58ea21aca679ca3303762842678c2790b81) (q (ReplayFast.packedGroup 6 0xc540298dce80e302dc00880070cb2194c18a83130602014c02a84b10446368c45c881b01361e4c0398071099b23140c644b18caa194c32c895d09be135c184830100a6015402b89a50cc20acc24889af120e17cc4a943d989ee14820aec6590ca60c4c1808099042a088c45c40b78ca6196405b85a10ca6195c32c895b09d20c54189830101d2005c01a8033109614a44d48a27044628cc10a88b8816f02dc00b8313060200541118019019f196432984e91b16155a05bc0cf0ca619643c984e906260c3c25880b702ba0bcc0f281a91b161d72179c6590cae194c189830f0a4213c427c8d990aa5057600286590cae0c4c187801b0d7a1a7c0ee40b7819e26cc32986590f26195c4ad8dbb0f660a2c225816b0caa257432484df062a0c3c1848d7d0a02363404c801b02ba24ec1eb84cd117202dc40d84b507b20bcc115889f1b4a232c2bd80ff0ba61fc43a0814d0cde04446ec43d98ca6195c32c895b1b761ecc145844b02d60184324830f0602034434286690cce0b541ec44cd8ca6195c32c895b1b761ecc145844b02d60184324830f060208a406886850cd2199c16983d98e8a0c742e885a304f905766c6801b0132033c6be85010ca619646dd87b30f26195c4ad828b089605ac030865512ba192405c80bb103622e416b82290cd2034426683d9031a057418c86a1128219bc2bc87410ba519a632986570cb2256c145844b02d619544ae8649061e1a1434386670cd21d1436d85d305ee15ec15f88cb1b4a227a6c6c6530cb21e4c06784b109d20c4c180875d1b06362a3aec0cf0ca619642ab866b86260c046c144b1800a000432c86530cae135c18a8313061e0c0400e801f02c607940ee881b09f214846c6893b013a267a067c6530cb21e4c00280011b761ecc0b5806110c2009411684b100561d74333868501aa033c1eb809912763634335475d804a194c32b865912b60a2c225816b1ba112c632986590f2621841168dbb0f66009432b895b0516112c0b58061002a00646ef86530cb213a4258475782d6041c06a86918d221d1c342469f89f21482335c6530cb213a4189831501d21e4c258c4d707ae0f6449d818d075a0f42135c6550ca619644ae82c1093a05a432484df09ae0b5413581450d321a7c337866b0d421d740ac86250962179c248895284d70b5432986570cb2256c140865512ba0b0424e864909be135c08b89530922179c330862504d61d5c368c7610da1221603b8075110a06326f3c70f0d29239e02d88e68053141c0144de38cb2194c10f8552828f0b040a34d118a4200ec291484b8cb2194c42585031a21212e32c8653109624826f0c313061e364215dc5050575377634887470e15376e33486869bb31a840ad4dd58ec21a826e9c0a9000d1cee3a8873a9b9f01546d148bf917e23126e6c071000d244e27e8598918b196432a8653118a244c4ae4dc984a616626dec057000d34462848860926b13f40cb484b8a0a212a014c02912e524c621e85ab8cae1954329895f0b562532489c5351149231632c8653118900ae32c86570a52194c4ad87b310c22484284802b12e5231629888858a6e227a427c6590cae148a3efc5ab13dd1ebe1bb83308f1f196432b81d50a4519b6336868a857700944b9418d831a22fc6e942598012001a0c6c6530caa24dc32c8931031a344212bcd0909dd06366db8259031a195c32989350cb224c412b884f0a0a195449b82bb0f1e18746b58a568f1f195c12c818d0cb2095c29142bb84b2063432b8653126a19644988257109e14142918a5284b3195c32989350cb224c412b884f0a0a25d40078655126e23140cb857b09fa13e4529425782ee194c32b89350caa24dc32c89310c92096448984470a0614cc4428185118a15ec15d82850ba6095c3a1469d8cae19542cc42598ca6195449b865912623734329869d008a1ebc021878f0cae24d432a89370af6096234ec6530cae24d432a89370cb224c46e7869c8d9b13a418a8313012e025402980e88d3b25d4007806102ee195c32989350caa24dc27484e5062a0c4c18786cd0f1e03a40298dbd0fbe025424e82c1030a2314142869d01fe372234ec1690d3936f64ba86530caa24dc32c893100fe3442366c6530caa24dc32c89311b7a194c2728315061e23146e482598cae194c49a82850caa24dc15d8975001e05dc26f83150612112c12c80ff0fbe053402a8dd504af199436682569bab195c3298935050a19243a185d30a0235f400342598cae194c49a844b050a195449b82bb02da05dc12c86cd0cca1a3c0814d7d89d21394189830f007635f26e9c6530cb224c432a8d11126d373e2bd8dcd9b7a23126e5c4e9062a0c4c02180ea9b93043c3d74dbd830a3446299888499f313e432c86570396148a4bac3090626194c32c89310caa24dc2998209110923a62778cf90705239e00d80068eb71a6c3ad868e91bf19a439748d9801e099246ac313061223540c58009041923561898309000e22fc0c2804b00e2082245fc31306120812376c5d306ba1d2439886ec8f9f19643298313061e140445f85030a121f3c43048bf8a02196432b865306260c3c4ad850710ca1f3e35e801b000e1eae0098789801a079a35ec313061e077c0f2800b1a210c7632c86550ca623ac47387cf0ca61964473865511d6373c329865711d236ec3d5828b02d6) (ReplayFast.packedGroup 6 0xc04011803b02c6219c40f8505013a157406987338e661a263878688806b0c5427483131a5d00ce32c8657062a13a418980e9006a00cc29440d184620f7c06845cd8cae17322e9c6550cae13ec19085968083010432a86530cae13ec6958597063222fc49b40418cae010427d85cd8cb214820aec073000d010618a815d0612137c0208151029a0aee02a8d3684b3015412c415d8caa194c32b895f00561d740ae86550ca6195c4af802b0076219c28289e882bb194c32a8dbb0f6a195c4af802b062a13a427283130ba624946be837910ce007415d80e90f2d010632a86530cae257c015831509d20c4c0ae8dbb0f6a01042e985cd124a03ac6be87970d2b0aec43340418caa194c32b895f0fe600ac020875c8b9b194c32a815d0002001418a84e909ca0c4c2e9892506f2173400e80e9011d174e32986550cae257c3ad802a89331e4c452415d8ca619542b9865712be00ac324831509ca0c3c0ae89250932008c376828b02161ed224cc02b0caa194c32b895f0a060c5427484e506260c3c08789730f6a009c3cb849901d5057632986550f6623343f9865712be00ac18a84e5061e010408787b502ba00442e686cd1bc2219c15d8dcd0f2d173627d86570caa3712020c6550ca6195c4af804105120a2c43380450f6901061b280230af215cc32a86530cae257c015864900821ed422585cd0a0a219c021879704620f7c2e985cf0d2a24dc18c8943020227043e189bc8d2b05a40328dde8d0b1cc434981048ba700ac1ef82310caa194c32b895f089605a43a2874b0e8e1c3c342869501aa041c0328101126e0c644a145cd8caa194c32b895f00821ed4225802302d215cc32485d30e961c3c34a810480830d94011857902d213ec2b986550ca6195c4af802b0c920104022879710ce08c41ef8505149628ec3e185cd0e8a165c3a383190d0a24dc03280d48f87195432984e509ae168c212843512991bb61ed8503088e1bb23d9c4fb0cae19546e447938caa194c015878f8a6a24da3aec9250eb7140c4f447439b6205321c7c38f000d170e2e184b08dfb13d427946cb8cb2195c27484d707a20d1c29046a18056195432984e909ca0c4c18781e706f2219c014c0291249062e0fb8a1682bb062c0ae84cd09f6195c32a86a10b2d19be01586550ca614cc03187f28b5700341b283308af313ec33744b18b5627ba0c5c4b102ba15e40c580068d3b0d94026418b83161a72350c327000d199e33387ed0fba048c3e146678cce202c08b890089630c4c18484fd04190e464c98a070276270a1c5c20f0aad0576258815d099a0e2c1c8807082bb13a426f815c8d370d94025468f8056195c329890b0a0a210a333c11d022a2052332c4fb09e515e61898309041912c618983090411104615381ee80e3196432985508057196432984df062a0c24038802b02a21fc2115c22b000d0a1602c8d22840727f41d28982816f0c241898203099900ae03889810ca619640388309062600ac106889f03f62742015c02b016e199437e86550ca619644ae849d0cae256c2728315061e0a1418c89410af2110c208810102161eca142c18d00e2260403886590ca60c4c18480690412227a135c4ff066508ae27484df06260c2402e81fd841205761d984cc8057194c32c89b302ba00ac46580ff0509057632c86530cae256c425852913d100ae015800b02ee02dc33286cb0ca6196403881850392227c0ae8015118a25d4135800682bb1954329865912ba0b0403884e9062a0c4c073879300c608ac4c481fd02ba25ea135c07109d2137c02d83b2828f016c003402b8cb2194c05b866504d625042748313062a01c407587930d3613941878147021e1ecc07f88cb00560c640c68065118a25940c2802510c100ae3298659062a0c3c272810f0f6603fc46584e9062601c40758793124200ac258818500c6227a0a3c6530cb213a4189831500e203ac3c9865512ba12740b4814700ca25d418c89210ca619642748313062a01c4075879309ca0c3c0878969004e1eca135c6530cb21bf432a895d093a195c4ad85790886104432c865309ca0c54187810104d512c6329865909d20c4c18a807101d61e4c272830f12ca009c135c10f0f6502de32a86530cb225740b480710cae256c274831506261a3c3a180b7119636ec3d9844b051604140818023020203ac4a08793004a009c43089210962061444f831904d512c63248313061e0c2413281e70ae614042e940b78ca6195c32c895b0d1e02dc142cdbb0f6502de1428169089603fc08140718caa194c32c895d0cae256c0308dbb0f6605ac225828b00e2232c3338011016e001c32a86530cb222144ae426b8a6e0632038c6530cb20c2426f8315002202dc038800700aa05343f880570ae612c440d806104d60c7412489cd022a241a038c9ed00e21b6435080110ca61964258881b016e19544ae865712b6139426f8315061215e44a0841f000e01540a687f10eb6045408b890712a60924201831d0fbe25223adca070b96282a36dcdc113891b6632b865319e11a86038830f061233e4132807119f2195c32c865509ea165c3c785210632004405b84e909be0c541898309000e352402a80e9029a1a7e10280968cdf195c32a8d348cd313a418a8313016203a2258c4b1016e34da333c7f1093a03fc0a3875b0205168636c82f68963))) (q (ReplayFast.packedGroup 6 0x170421e40338caa194c32b895f005613a42728033007201142818505124a219c6e18378808b011401c8033005213a42728077002609ac031c007002a0de2022c9e9007200cc32a86530cae257c01584e909ca140c282892510ce0de4190803b000d00e6019802901321954329865712be00ac18a84e909ca137c184805300b2053c3f9816900c6140c282892510ce0de40218023007201143cb87b507be0a2c22580d30d0e1cc43498107020203fc1448943119a0c640c284cc80c7195432984df0052014c184831500c500de1d9832e806700a432a86530cae257c015831509be0c2400e8033124a140c01b8d49000e018e02c814f07221fca01bc00d002600da019c365061e194c32a865712be00ac4f4850510ce00a400e803700260c5427284df061235240038059029e1fcc08780750f6a040407f89430066233201bc6550ca6195c4af802b06260c3c0f388670a0a01da014c6550ca6195c4af802b06260c3c01b802900c604344d485030a0a021c492410d8cb2195c05bc36307b1018e01b831509ca0c3c03180b706da043432a86530f6a194c32a84e906260c5401b8063016e0db4074879709ae0c3c1808163103e026c04e88bd127e0d146d984b112da23ac012827d034e219a05bc063005200dc32a86530cae257c0158313061e01dc282808790ce0d940f3406380521954329865712be00ac492850300c601de0208a53142e1954329830f061208ba031c6570cb20f6201fc9ab1352172c4d64033863237842664029806e00cc32a8653062a13a418980290f2e03a4073800b06ca13fc0ae8330805300dc01483650caa194c18484df062a00a4005803f02a21fcc01580c90066195c4af89250096140c0ed822b072100fe011802b07be08c40b68037066e1954329865712be018406a868b0dc21bbc01f89250a06111c1ad403f86ca00da014c0370caa194c18a84e5061e043c3da802900c2003c0318925007e25a4012886706c601d602086550ca6195c4af8313061e1b6c36c81e4807f1954329806100c6249418a830f09ca043c3da80c9006e00cc32b895f005600fc1b182f30d29018e3298655062a0c3c272810f0f6a195c4af8077005500a63298655062a0c3c272810f0f6a05dc01584df0612054404387f3020203fc4a188cd09fe01d40318065114a24dc0c2831910ce213c01440758caa194c32b895f00560c3c180896500ee009449288670632288426640378ca619542748313062a00dc07487970cb2195c0b086a109ee148432c86530caa13a41898315006e03a43cb81610d4213dc32b83db0a46140403a802b07be08c44af864909ca135c067855d034e1cbc4758731050202dc3a483191286110c2e885a312610f6e329865509d20c4c18a803701d21e5c35084f70cb2195c18783d583ba148a0b0c4e9062600dc272830102c20de467c835d8446033a0b0c0750ca619542748313062a00dc07487970cae257c01589250a0605844d489730196264a0b0c4ff0b99021e4be89690196266a03ac0330caa194c18a84d7060201d440f82bb02c102161d68057011d01d632a865300ea01842748313062a00dc07487970cae257c01584e509ae0c3c08787b5002201dc492837909ee0214012886705e6266c4de809b013a24fc6a583d1137233e46a24085806e194c32a84e906260c54074879700ea1394015865712be0184187810f0f6a01dc492837909ee004432c896905e6148a03bc44b07be08c40b68503004e03541ae868b0dc21bba03ac0330caa194c03a8007010e021424c40758ca61954015807500ee1e3c452403f862a137c1848742806f1954329865712be00ac01180370a06141449288670072011402187b50f2e05ac145844b07be00fc6ef42f380821954329830f06121fcc08080ff1286233418c8265030a025a01fc6530caa00ac32b895f006e140c492850510ce010c3cb80450f6a00fc019831509be0c2403082f307aa05443f9806301fe22940c288cc87ab018432a86530cae257c02083d50fe619bc03288a5126e061418c88cd128615f44e243d5862a137c184822b029d0bce030802b0ca6195432b895f006e140c492850510ce01143da850106260c3c0ef828900821954329865712be1b6436d428980821954329831509be0c3c184815104ca1fcc07f88cc806f00dc1bb89e8845f270c1328255119900e601586550ca608bc118886700861e5a01bc9e90ca619546dd87b5124a008c32c86570a52076c4e886550ca6195c4af828b008200ac324830f0612099446686ed04aa26ca01ac3d10446155a019c6550ca6195c4af802b006a249428189e90caa194c26b8301062a00e40b1881f02ce008c015865712be00d4492850307b6196432480330a521e5c01b82310f6a157432a86530cae257c14584470d0900e601586550ca6195c4af8035124a140c18a84e909ca0c4c18780e90f2e04343da802712e6196432b82f30a5100d632c84e907aa0d1c01a87451b1500d601586530caa00d43cb83df046205b432b895f0c92008c01d803910ce1ed4282828908961574342c6850e5d1d1632c865709d21394189830106f213dc6c1852287ab1954329893f07aa00d43cb8659062a139426b830f060204340b187b5103e02744b380250aae19ac43343d580560f543298655006a1e5c118816d0cae257c324831509ae) (q (ReplayFast.packedGroup 6 0x23be0e481908b07172c2c148eb876e347c1c148e38556093a470c263033123762958d6e91b70ed4474474f89fe1d3a469c3ed01d1234633188cd854207ba465c219038a06c2462c3b1066922fe1738162917b032c03648b983ee229245ac2530b3922ce0778b8691570f9445548b1876a16d43198558915f143429985809157090c6cb489f8e2e34140fb81ed041e1c4c699889e915316c42868633108d22960e0817c913f06c444bc1b702f921866828d3310c1221610f81b090fb06d40d9820f036e07b4439cd3f02f9219e107855b0aa9219635686c710c305f40f681b7041e06c242fc5cb0b671a1c39d85b290bb03bc5c4485789fe0cd2285c5af0a1618cc2ad8550909313fc00983348fbb07e41d2853e8f1f172c2bf85310a151d860778ba88ea30ac4127474f802606623a3c38306aa0e84198473d86ca00640244739874a0e0a390c1ef05421c82350c52b1092156423086a08e6b07dc38b8d0503de1f74394c2a10e511cb6146827c8e53094c1274721849e1c3e129818082d70edc1a1403982d600e2179c44505e51c163c7802a8d3b003434e469b801a1a6a369c23b1b35147e32b851e8ba3193c2e8414582d2051231bc64b0c6d18e632586388c6b192c31a45cf8c9e173a06ac16d01a9041e0b58106820705ac081410582d60412312c64d0c491a9638786a48cff1b4c33f46778da619da33ec7050cf919d638286748e031d1c38040f38ec203ca38fc72d0e711c6e39e87288cf71cf433d47118ea21c82339c7510ce51c2e3a787348e131d3c38f44ef8e3613ba267c711099d1c1e38584ce8dbb1c24267468d8e0e133a17bc6dd05ed03ce34680f282b3059c0ac415b82ce056a069c16d01a50a0625d828083fb05d40fe408580220212019c173006509ae009826a90ab0b146cf40d182da0342429c2951b4903ae0ba80ea81cb05d407240e982ea03a20a6c1710299039e0ba80e6829f05c40a7416382de058a0afc16f02bd042e0b9810a8c63195431845e58cae17922f1c6570bc5178632b85e08bbf195c2ef46478ca6191a317c6550c5d18b632a862c8c57195431546298caa18a2087c173021d1ae63a386b88c37186c30b46df85ee133c6c386de909f07dc41a46d58daa0bda370c2f70dc21b7a425c3cd003a0d4a424c52b0c31211e2ad8552908706ec0d14839884a119c690431d8caa0c7446e85eb11b520de37286a8906b1a9c0be47138e2613ba417cd25070e1184417840a906300341bc482f8842342a416cd1d070d20ae0dd86ce903f195c32984e509ae33fa40dc4f904c91c5638a86da862b0c54274831301d2002407347158e2a1a5240ac1bf0345202e32a86530906184239fc72d0e7d1d5639687548e2b16b438a47f3849216623f8c019000d1fb600b80068e5f195c39747438e8628da3efc1b70d651b2652086c914b91e4e32b87928e630c24180866105651cbe39787311062140c41547938f26216428188488e8728c42128a2e8d2b195c34a87de8d93109452846958cae1d0c36486948fbf1d0c48b8505108d1f760c086a789de36fc35347c38cae194c01589570a0a21723dac6590caa00ac4a885ed11f51ece23683868f5f18043a9cd030ea51e5e0df89788f27196432b8919129e142442b472f8cb2195c39741838376060a3aec9dd0eba27ba3c7c6590cae251c2d488e08ebb10944f247438cb21d0a3adc3b507151d1615886608d0b196432b86550d091d0e42986c912291b6e32b86530056212c36d850712451c7632c86570e391cc6282850711551cbe45a882f0a1222a238ec8b3105a141445847198e3213ba38ac6590cae1c5447188d10a0a234a38ac6590cae20dc41c850310691bbe69c81a28ddb17b42f58d568db7195c329884b10c91ade1508d068d430ed41c346958a062152349ca590af2293a345c71d09dd1a1e38a84ee8d0b256442f8509123d19be2fc85f3005117de2fb85f10051018e03183308b9b19540c688f30bd623ba2e1c56d0e2d16460fc898889330e940fc83d883d30dec26f8309008213a41d986590caa135c18082b30922170c0f48499040623c4258c53311e5080e1bd820308da0f6a24cc6590caa12620f4c5c309d20dec26f83b30caa07a42c888af0bda12c22e1c37b09be135c24886550b86080c1ed846d0885170e1bd84df09ae124427483b30aba12c22c8c37b04060a9c1ed457d9ac607c22aec8730bf221f2258c37b09be135c24884e9076626645068d0103f221cc09187f6893323ec29988fe888721d42f6889687b70e944cc43d99ac607ba1c8c0ef13750d6e49589290a6621f2028c4ef1a120cfa027c0510002013a179c16902020a1c08342898b2213ca140c3e11b2908be1f484a109d908ae328855c83fb0fc4073415182e205420b0c23d0411057600684f70f5d043e148803281ff134426a83b2810f113c26083e309d900e6145844b099e3774081403388a6042a014c029007200cc029805b008313a426f8313061207f201cc0410caa194c32b895f062a13a427284df06260c3c184800d0022004c0a880eb04ca043c3f98797119a1ed407f89c512d215f4013894306422492019c007061e00a400d8033021a13dc32c8657060200e4133827d0a4614846d981b706aa01de210807593ba2754022c6b7034500e632986550066043432b88eb0b86195c32984e509ae) (ReplayFast.packedGroup 6 0x17d40144973802e06c241ac1f510691af600d86bc92e334ac4b981bb12e134ae0dc81c1144d348e14985e29a43001400180e701ca09040264d1f893e1242687c0130661342e16882089a13007c0da4d0788aa11341a64d0380220cca625c71b0e2d14362e5850c973710941a14b67898610e25b2c1970596367a4f3c9e913ce0c5a33fc67f0df12cce07880ef16652d5e10a87de95870e1408e806e957f13e42794ab3890e102a502c3b5068526461658233062d256e30c86130946256a4c7c991131e0c5a500ca0514020c5a542c5cb0a21164e2c986169417172c2c047df8fbe282a30dc01309fe186c121833114a70fac6cb4a4b86ca0792505c19503e633ea4fec2e504a126ce12f88e2930b11640854975876e0e0a4afc1f3032924c60778b3a915f10941a0489f87ca0d3a430c1cb03611e3e46e80968e8f0a540f2469f84c6093230dc01309fe1594121823f0329142e0078d0e865713e46b5432383f201b218fc9750df1028e1bb895e812f227c3a380a30b46025c000801b003e14ac27786e90e2e1bd4332831f1366102c2438323175a292c59a431f8812142c4574097812e028c3a3852b113e24dc332871709de1a1c68286f50e361ba4388873b0c360c7c195832305762ba2195c21f1a922c1c58285cb0f1d0c8e37480ed1896292c5ab431f975a2b745258d491669025e3a3852b09e61c5c68286f50e36186c44f8323082e104c192832b063e24c41a7809710c10c8e4dd852b081211841c2838707420ed4038834f13ca0c8c04bc69f1309024e04b8003012527962048407085227b24ddc3bd12d9227e29584f309ee227a4d9c52b0806113421e84d10c7e268630c8611059218c2294c1a70a51256e1678630926311842018387076a0d4a490c2930bc122c61de8367069d227e29580a30e8e227c00d801f002e13bc3898d330dd207dc33288b1117227f45258a851b562afa458c6e9169e292c61248af8812101c197847b1415227e44f80a2915310642044861877a14ac5298da70caa18423a3c0a313661d1c5fc419d876e06723a3c52b03ee1c5c34387131a0a1c4439d8d3303da083c3a38861126e30da430c52b0b9622e43c7801715311e3e0d881b5036e099c45447478a56199449b81f70e2634cc67188b91586005c430465f8cbe1aaa34dc0ed176106763a3833e81471a6c5cd80a30e6a067429586870e2213bc3748665126e2fd45258b43002a2fec5fe8a910b960d5c0df8510833b2e6c39a819d1161142e230833987420e120cec52b1aa21c5c68286f50e36186c389870b0d0e1c4427786e914960ce4568878f033a24dc582419d8a561c44285826704a2093433282a104a60674583450b930a14ac6a88cf50346142c0db81bf08422994203840b001a012c20980dd13d91e3e4c2835506821084203840b081a104c20d846113da2c1c1c2836f0f1e2c1219cc4ef0dd2292c29587130e161a1c38887171a0a251c498833904ce094412686651a920a841298b67033b07bc0f885cb033a22ba19cc52b09de1ba452587170dea24843438947126200446a887130e161c4467a81a50346142c10781bf0842101c205840d0826106c2308385070e0e841da83390d3e15543c789ed13ca2aca285ccf50a160692498cd4916c92486295835506821084203831f09e522c6051873517e91a8621e840a8d371cd4681461b8a56186a285c20f1161028e39a8b9b014624c429589371241028e68187170dea341438d852b0c363544343873b0e2224dc0518383070a0ed4230834f06a60d541b0835f084210bc5fd850b0b962ba434d831908111a6e008869f09da105c19a868389f62ff2051c7170dea14ac49b8d050e36186c6a8868307422fec350834f076a256c10a86b3014606dc0df80c90d362a424adc34f079a2684568801114a51a8638b86f51a0a1c6c295861b126e0e845fd86870e761c441aa836513760d4c210850b0b961a8429a850f037e2acc53284fb0836256a350c52b0d0e1cec38887170dea34140f781ed0542083c35086330aaa156c2da819d0a1d26ee1da83451375340e4d98bf89a0319946494cff89ee0d8c1984b9b8e6a2fc253ac487081129b627d841b0669294e1a783c9065e0d3c20b8413077a13b2525c3b71a9a26e41a14a21870e26e621089b8941b0a742f04a0b889e10f24feca751b5629b24f6c47108f613b24f2c3f30ac6012c024829b03bd1a7e188830702e205d434f49d1889e101a4e6c4f706c627160088330938712a420449c1882e10224dec41b080d26ee1c389b988c2102a4d9c735116526963748340933714ac3324983843226060e781b092f704cc0b8814b09d9233668288cc90c31c5c430871292eb198c0f6496d86be0d3a4b4c363069d259e0dc817c92bf00346bd495d87c20cc24adc011066922c6372873b11620d0a4a9c215034925361b183509293103419a49478a5624da4a1c4f7002235ec198844d094e13b24a0c5250a420a7449fc4510bc124ee69f81ec926f13dc2794931803a00645a18a91042a24a60df86b2924b0d542068332924707dc3904921803a00645fd8b4f1536085448fc1b90d6524660778b9a922f0a841338250922b0a84125461b83f20e9430d84610709241e10a81ec91e70d5c1a0461b83de14fc150861a91e3004c27f81f311e206dc0ca48f1874214d419883550a1d)))) (q (q (ReplayFast.packedGroup 6 0x1a160fb81fb131514ee1aa8111003e043c1a8415b8392002c0ca88d5032d0446329815b0caa01e4230811082b7056c01f83550cae194c27484df149229041ab8979001a0cc41d083b30b7e108429d45a78af2207a0adc03f02b629742e58a5b0af2294407789c882b7195403c84610ca60446295861080f3140c015803f0222169403c8d6b14b901e60ad85010a06142401f83550cae194c27484df0b7e108403c8d6b148219ac1ab8dcd12f21e4c6ef83a1076614ee4758d94862b002c6ec40798ca6195c2df85c106aa2924335881f0cb219542bc840300f229142bd895082b7044428184f30056169401f815b0a5629720adc1111a36142401f83550a02137c26b8313061e13cc295848b1b1a1e543c9412b869e36bc2ab41118a060d54280811102b61a12088c5090a060d542808111074214dc18a41119a6200fc524850306aa19ac4df840d0cae194c2e5857b148e17042df842100f2290c69e840080f3196432a86530806185412488c6807f0d542f38079005600fc2f685eb0bd21884311861d0a760444335869902561c6437d840d0af2169c21084011a62290a2d3c02b0cb2195c32989450b4e16fc34980ef138d1a662f384df09ae122c2bc812a8cd713a426f8333065a051600883b2825734c452241118056196432b84e909be135c4a78903125a1244095812d076604443f7881700c20b6c25b81450d3237540ac453b807e01e41aa86590cae0e8429b853b11361bdc198453b8a020d5403c83a1007e14dc28483158cb20cc437b8ddf105100fe03c85e706aa140432c865509be135c342803f091625442f7815b8e261c9c6f48538807f195432c807909e614041aa86850da6179c27484df06260c24180853b120a0acc01f815b0cd608241d9889d0f1224ba0adc35506260c3c0f38d0f1b7e0e846b08712807f195432b865912b20d5426b8313061e0c040ad81e503ce007c6db834f079a15340b18315007e225445b415b8222196432a802b06aa135c180802300320d3c1e6854d02c60c5445b88190f220b6425b83dd013608a40ad453b8caa196403c84f30bce14041aa86850cae256436984df09ae0c042fb866f0d0e1c4c4a887110e4e124429c853b074207cc420881d00320d441a78dcd079a15342cb8163062a21ac01f88959032026c3c8481d8a020c4c187881c90830d54342850106260c3c3c4881d91e2079a3c4c66b0f121f3e00a800d1b591e2632a86570cb2256401584e906260c0406780e704461e440d3806711ca16a44cb466b8012344c6d8866b019d1b4e32a86590bce0d5432b86530b7e1b4c482866f12a237343c446d38cae194c2e08d1b06260c3c184830105661b6412481df03ca002c0cc82091b62344c36980ce80f3210403c89088f2b1b640ef46db89de349c34586631abd01e628185330c3a14c403c86db0bd602242f3865709be135c18983091b6e081444a857909151b6e32b865306260c2445182051b6e02264568a3480f3179c1aa86570ca60c4c18483010bee17bc2f4890b0db6228c0c689570566082410280890116020c03c812d1b6e1f3c3ca8d9d103a26ac04d88ba9213210428185e706aa140432b865509be135c2838deb03e614d43c48909091625542f784670d161c5c33186f51abe28c2484c40d0f5615e44848dbf0d161c4c38b870b0cc61bd42bf8a351abf19643298383070a0ed43378d5f0aad24262f386570caa194c189830f0b7e17046e689550cde242412486d90332077a6f5c6570caa179c28086531bd214fc38d87890e2e17bc6df89551b9a16fa6f4c3a11bbf1eac19848ad8d161c5c33186f5115a1d6e32c865303da1d6c1c34ddb876a155a681c70b0e2533c60c28204908333c4420850306aa140428387190e3e1e24206857f137d1eae189830f0f551e266818788908315c42b4884099e318744dfca450af2290c07789be945328a43308a5a90c7195432988628d4715a4678415b82b6034c6ed86a29bbb06ec0d048638c22184c23082a11aad141e1aa86570caa1a14283850310c537660e481949baf004c0034dd184aa05fa6e7c1f51b5520c627484e51061373626f84d70806122a6e4cd530e49345e68b89f89b8b099c6e1c2530499370630986110562123218fc31f07052106521857914891a3e420868e90b70994127468f8d1e19bc3e148418cb2195c32a885b0cde17ac48289090a0a210242dc6550f6a3704282885b0bda20fa6e0c6570caa25542f688fc9b7f15a42b685710d2536ee36c8da78cb2194c189830104460f1c2a84a4f8ace15ac40f8a4e9b4b196432983c30aa1368e3aa86c499e3195c329856d19e229626cdc01906a1366652d85670ad6297468d8a509b2b344c4d74d8d9b2a297468d8a510ad636326cac5671b1b36dc52d487390e607ba3f8cd2707090c56274831301ce03a418a80550fe1292e3ac86dc80f70164098807b01791cfe39f85b48b6316c439fc73f0e3122b633781ee8f1313a426f8313061e09ac3c480369067043432b8653117600ac189830f0a0a140c4198a4b1159361e0448dd69b07007c0ee42b5856a34a26becdc702f935be34387110a21358e02c815e9aab35541c14d4d947228d42b480509a97006c6a44d4586f20cc269cc4610542185269bc1c912e534d609780069a5f17a42f58d189a5734142ba87168beb17a438b45ef8bde) (q (ReplayFast.packedGroup 6 0x194c27886590aa2083c16c8655111a224c298887b0712184444585eb14ba15bc67d43918caa0e4409584e509ae207c21a875d11210e4627886590ca615442a98da709fe1a1402b83ad002202443f68668867707dc50c42d9825613c46d286530cb228c42a9820f05b2293c67d81f709fe285216cc4fb14990ad60158531005106b61078972831f295c27a8a5a82b700546d6412b9b520cec1ca84f102560ad440584e509ae0c3c184830102b6026415983c3019e369c16c824f04a210f40d68407000e16540c78264867713c40958da909ca135c1ce805b08160f0c0678dbb08790ad602e8485073904ae6d484f10cb213a409582b502b602646dd8d8a85b3196432986d91b4e154a0adc15b1b510ad609584d71b520e2427286a082b70f1c4cf412b89e2369206bc057075a0e6a044c5350961018e01f85010cb2194c27484e513c202240ad801101ae04ac2ab8551041e14ac15a83a10662018c1bc82d9147226bc1db833f0dc61b9c3848d0503da23c410842d98cb2194c2ab83130602088c2b482d9076e014216cc9a7115a07cc0fb8dd913450ad632986590aa214ac2ab820f056a0afc4d38391135d0afe1db8d54856b194c32c85510a56155c10785010cae087c15a8391145a0afc2b38a5d1b66170421082671a261e5c02242bf86260c3c18483010fbe20ac35942b586260c3c18483011472287c2b4861d0e2e1acc38d81b719e6257c29f412b81ae056c4f0803f0a0213a426b83b507a2018c1d08d5480c7014c00884e909ca018a06bc15b002202244f0850109d2139426b8a2f056a0e841988379057e0ed41e880530256035c52080910ad207cc45642bf945e196432985510a5629042b48687115a1c440fb88f114250ad6517808913c2196432982b50aa214ac52085690db50ad604489e1076a0e0c37a812b148215a438b412b8cb2194c2958553041e04aa0adc08913c200fc32c865309d2137c1d9815b076a0b64517898d056a0e940fc852b057e0c7a16ccd550cb2194c1d2898b06760b644cc43a3841e218a19dc3a50675056e32c86530aae1544107852b02b60e941ed833b931615a434388ad0e2223c4342415b8a0213a4272815b10620de419d898b13320e462b487171a62341433781f086770c4c18482090cae0cec30e8a3903f2220469581ec86770c4c18482090cb2195c32a830f060224cc441892f0a0a07e43428a391bb215a43598a1e856b0c4c18482090caa28bc4c68a4103f20e9430e88828113278415a803f0676140427484e507220de441889e1056a0e841d28995146a28f432a865307461c5c3438d050dea1b940ce89ab00a6035c04881f3011207bc3ad8d3914b50e8e27484d70746344c1e843a38cb2194c18983010aae15442958a5b0d46344c1114391856a278401f833b07420e94198801113290cee51a833b146a28f41c883b51aa90e4632c86530aae1544107852b14b617dc2f7857c86771964329871711d2341437a83b51abe15442958a5a82b7196432b865506260c244868911121e0cec2bd850510ee056c46143598af20e4451842b593b215e415a433b8cb21954486853312210ad615a81f706260c3c18483011b6e285407789b485b314ac43182bf841e154a15ac579056a19544f0803f0cb2194c38b8687115a341437a86e503da07bc3ad820f054211842ab8615076a290419d85a70d910ad62bc84f3057e14ac15a42bf903e36fa15ac57914a2169c2b78a5c82b733c442240799aa201e2095c863145d00fe6b5803e80f3195432984df09ae370201fc12b00f200fc1aa84e909be29040ad835712f2003419883b31472290452486590cae195427484d71a260f4406789af041e0edc18f89390a6624f2095c355007e35ac0ad8a490cae1954189830f06120c0409583b5056a23a43788d8d1b3234cc36782110e1e1662095c6590ca604aa15ac3831491056e52483a1138a0f6a088c01f06a101e615a815b0222140c0158079095e00fc1aa85010c920c4c187835912c2363451682d903ca25e42838497057d0b66524801905b2236c1a7435988c21954329861506b20e8c68d82b10cc227dc2348a2487470ac43308a2b1b6e172c51443598e8a288a16cc3a10b550afe3458d53088e14241ac870d0d66068c3b182d90c6d0ad608883550cb2194c095803f0a06056c2808313061e077c284865906120814414821102221964329831306020f3429582230aa50846189830f06120c0436781f71471056e0888503005601e425784470a1200fc1aa85010cb21924189830f0612007c1a7815b0422079c1028507036220a424b82bf0cd21df40b683dd0dba1c343ac87630c4a172c31a421182220d5400f834f0d26044400f81b106aa0d3c1da803f0a02196432985530a5629246c68de911d1056e29d83550a06044400f815b069e0ed40158079095e111c01f86590caa194c3248313061e0c2418082050d3206c436980490f0e035c2a9852b149225843678a39135e07dc44e88690f52125c16c8211051618e43b187650e1a1b841d182b48f0f0c4c2748dd301cd1b4e1848313040a00ac25784470cb2195432484df001200f40a886850f0e227443487a90f8a05b41ee8229092e0b6414582c10dbd18de2d486368d330d54088801f0d260d3a29dc3550222007c1a7853b1a121a4e2a684f28d0b1a1450881f9130d) (ReplayFast.packedGroup 6 0xc3c184830113ce07cc0f686c119ea00ac32c86570a4606dc0d089d480eb01d401580630cb2194c03b8557017202b405586e713ba00ac32c865702ce14841aa833e82cf0c4c18783090602279a055c313061200a410481f313c2000400284df1a0a1bd40f7875b07060a8423083a11b6a053404740778cb2194c6ed4075808200ee1848313005208140f989e1005613a4272801f002e006c67c806314760de44d483b7019e083c18f83a11a1d00a6000802b005200ec00f807700ea065203bc02b0076007c031802900ee196432b818b0a4601d60d480ce807700a403b802b0cb2195c3298313061e0c0411180ab084201d401d85230316018c6d9827d06761c54095c3470aad00ee01586590cae0c4c18781dd0076077a055c075005201dc01586590cae04ac03180ab1a22062a01dc03b0a4104ae1898301044619643298019025602ac2ab834b1afe1a52074c72f06921c7203ac02906260c04111800100561964329830f032a15f4014804186260c041ae402980ee0004002802b0cb2195c32984e509ae006c00e801500c602ac0ca81b70d7a01042908355005210f42e0826700e900a632b8655061e0c046d9827d13de1c144ee83410dd214cc27780290b4a252a055c02b0cb2195c189830f07aa062a020c0ab003a00ac32c8657000a00040ca86bd0a42006c2108db30eba01dc4f086530aae0ed4056840708160c642308091070e1644379804119ea02ec2d681a2817707e44cb40ab803a006c2108db30eba00ac32c8657000a00040ca86bd0a420c3c180827d00ee083c0558407063202442c88251054219740f8407793c20004002802b0cb2195c187830101d206540db857b0036007435e852100ee083c05d80ab03da01c436086c70d8a14ac67a8d270eaa059c2108db304fa1d74203840b0af20c642308091070a09441ed82a11b7e17fc30e837e82cf139432b865309ae059c2e0843d1126223c43785a913dd059e133819f13a901de2bd8015003a139401586590cae001400080e9032a1af42908355061e35cc031801b036e278432985530aae14ac1da80b9015a059c2e085bf04ce01da0b3c4e509ae0c3c180843d04fa059c3ae840b08c20e1c12888d10df1059e32c86570caa194c3fd878511262244447888d0f4e059c16d83df04620a2c6b4862313e515ee015800101d2065432c865306260c3c2bd801f1b5e15f600c81e50a771b2c2ab40e98056196432b80e90a7615ec4d1801f1b5e00640958a0f12de148c10a8a17037e208229dc02b0cb2195c189830f0036007400a806303ba148c50b40e98056196432b8313061e0c2418080e90036007400a806303ba14ea074c02b0cb2195c27484d706260c042bd801f1b5e0064095816301d2148c4b887f50ef6208404d899e8af700ac32c865706260c3c184830100c6033c11181a90a77148c4f34509805635aa283c56d09dd140e6a48dca814b23fc08a87ea8057029401589e08163053404940a589e219643298553041e15441da850310c602941d084ff063e0e0c10886f90cc607c433785f71a61029627f850309e2194c32c8551076a154c107886306260c3c1848301014a1b3c10881ed09f61afc52d8d331b562722052c4fb0ca613c432c8551076a154c10785030a0a13fc05280b113ea28240fb85691159141623682a71aad140e0528d17057613c432c86530aa6154401584e909ae36bc05d83d0896319540c6892b0bda17321adc535088502c6184831309fe081400884f10cb2194c2a985510602368433480b10446005c6d840a589e2194c32c8551076a154c10780a510c6195430982b11a2d063e32c865506b5029627f80a507b613ec0c7837f874a26520c7c4fb0c3a0e941808309061e0c4c50d820d0cb21954132897d04aa21b429a88c8814b0c2418984ff041a00ac27484df0766194c27886590aa20ed432b8655061e0c040c7837f0d9e26640fd83831106220405286f086ff187401584e909be0ecc258418f805613a426f83b3031a0c2418984ff041a13c432c86530aa20ed432a837f031e13dc50b899303f60e0c44184978dea17d21bfc4ff005613a426f83b309620dfc24b44b186120c4c10686550d0a220a1bfc02b09d2137c1d9818d09e219643298553041e15441da85eb0dda0dfc3788d3306120c4c106802b09d2137c1d986590cae2844342887f110214140be44af8bd223a224bc4f10cb2194c2a9820f0aa20ed451c899903f20c7a234c17d0706349c35644478e2610d6699817e8847261c0e0896487fb35244c943919b0a1c1a16cc01f0365056632c86570caa24bc4268505126504ae189830f0032360a015c02b06120c4c27f8204805700ac2788da5145e194c32c8551076a04ac40f8743146e0d0c37482d90ade13ba015c4f11b4a00aa052c57b0cb500ae16c802b025613c432c86530aa6207c51f856f041e1c5c68281ed03ee13fc509402b89e21964329855305b204ac40f802b014a10940fb84ff1431029601584d709ca04ac40f8435072219640fc85330a6e249c05283ad132d029632c84f105b2194c2b786870dca28142a8402b89ae139409584f1103e10d4107839105b219643298551078e0ed42238425084626b40f686c11a0a1a0405283fd02b200aa1fec2d90ca614c40ac818d071222641fe871682b30b6416d863b0ec61a940788158888f))) (q (q (ReplayFast.packedGroup 6 0x1954044890481570c4c184820900561a140cc802904921b640da84f3017615342d4831c80ef0c4c18482090cde118401586570caa0c3c0c685cd0bd6056449988830f56079c0f281990db2092405d85a911ad01d6014807680c7018c2f380350052278426f84d70916124468d8075015615b438b86f5070e0ed41a98dcd074200ac19a801300221a1445640ab93c200a41d282bb132d01d601a8d1b13c20e1437c86631a6215b42b485f714b207bc6db833a80e30e140c684971255018e01a807100c6346c6df80ab054201d2055c31300e20e840558309041219543da835b099902ae01a802b00e20e842d589e90bce00a426f8309002201dc3478db1029a1b346f0824e80ef0c241808db1056501c62f3802906260c241808071031e12c4055820880e327a403b80b30bce00a427484df06120c041d9831900e202ac34740b3805600fc4f08035005219541a7891b076a12ba038c9e1006a00ac189830f0cd60d940f280711a6102ae15d82b280e300ac32b865500e101de01589e9007e278401a86570caa194c189830f0f86063448e831906ca34c40f280718b2e1a8a031c2b5006a00ac1d085ab13d227841d28063081a0cd400980110f561bdc2118685104d018e4f080290056195c32a865306260c3c1848301074a018c4c7807100ea15a46df85e90b8229343f988fe80eb00ec38b407186260c3c1848301054e0aec500406393c200d40148571008334f4200842106a60ed468c403b9ace34140f785370bfd00d601586590cae194c031807700e228ec52b803b041e155c1da80350de61bd43728343084216fc2e18a54806b196401d820f0ca600ac03180710aae0ed44f0803500820e0a01dc03b0056018c038807714ae02ac015806300e228cc03b8a5703e201d42fb8d248157195c32986c10cc633d40d282670b82295403cc56d0d1501d64f0802b00c601c4519807714ae00d40208d5e80e300d403a80770076278401586590cae137c26b85230a4201c40db83550e62124403c820f0156068435a86e9068210846d980b308161b22059cdbf0d6502ae32a8a2f148227ec153846d11fe07c43da86c70a621fc203cc6590ca6376c03c89e100ee00d401586590cae14841aa802914820cfc37386f5070635241ed407993c200ec03b803500ea01c401586590cae14841aa807909be135c24880ab0dce1cc432a865301660a9c23689011a5e23fa059c33f13f502ae4f08077006a01d403880290dea0e0c1c38d49040501e65178a3913f20cfc236882c806b00ec0cd86590ca613a426b8313060200d203ac3130076066c01586590cae0c3c03a80790056018c32c86531466062c6ed802b00c601dc52b8a3313c222b42fb80411a5101e610780770056018c4f080791466062c52b804103da22b436385ef0fe101e6189803b033600ac32c8657061e01d629180750a4101de01d852b00f101c602c80291bad00ee4f086590ca613a426b8313061e0c24180803b076a0f44038852b1bc6154c1d18a1e80e301dc05586570cb200ac0388523036e13a426b803b07a20ed401489e1145a33e450e8d4907b611a203bc0ab0056196432b80710a42148c27484d700760f441da802913c20c4c18485e700ee33e410f8503040a35240598059000e02f419085d313b20c2418982050cb2195427284d7016a0a840968d290db2102421e875d112214c444640b586120c3c42d40b389d2137c1d985e713c2195426b830906020acc24884cd0aba080c221407780e213a426b803b07a200a44f08313061e0c241808a1f00ee35240098007041202cc05a805903d102ae03884e909ae00ec1e8802906260c3c18483010156287c2c8850b00ed02ae67c8d490d0901c6015806302cd010601489e1074a0ff201dc02b00c600ec51380ab00e200ac0318a330052278432c865509d2137c18983090082081444488870a6221e418f83b3041e352406740ab8056018c51d89e10cb2194c1db8557043e26a2020c0710056018c51d8a33005227841898309002602ac6ec8d370412083c6a482bb1352281c1db80408157004c0158063147628cc01489e109d2139426f837906620e841d98d491352033c1db820f063d01c60158063147628cc01489e103f2264c6a482bb1352033c50383b7041e010628280710a56295a01dc02906260c3c18483010076287c05585911a920102055c03b06020c4c1ae803b13c202ac1d2898900523522055c03b0cb20c0418783090626287c03b80130ca601041c589e1005207b43638d27070a01c42958a2d08da36b44fb40778056196432b85210a460c4c187807586ee077201dc02b0cb2195c29083550a4627843298cf90aae01c4295820f043e069c01d8a2f134e0edc1ac8d4c807701d43428211002207dc01489e1007614146d889f480eb0c24189820513c201d432c8655063e221c298888880eb2784014887d0077284c1db89a28053276401586590ca60c4c1878301007601d46d78019003a00a42ab86cb069635fc0f28db304fa01dc10a89a90e2a26b203bca270e2a28aa014c075003236bc01d86590ca60c4c1878029021a289c0f2812b0e5d00a601481f303da1b0467a8075003236bc01d8313061e01dc0f289e901d210840d081a51b6620cc0df85ad12ed01de03a801d1b5e00ac32c86530a7501d601d80290056018c03a820f0626) (ReplayFast.packedGroup 6 0x179c317802b054a136417f86470b460bd4136454f82de05c440381170fb100ae0b7817100550bd60ba817105e2045c16b876d0f920f7c2a487d685e305d40b7877707be0f5c40285470ffd0a960b7817102e61e6c08b87a084db0bc417a846508c60594225870d0e96153a08ac5e709b20bfc05586470b461384183862f02ea05bc0b284eb062205cc1368d970bf20454401878b11fe1eb447e88fb0c9a0b04145844b0462174433686970dc2054c151c0d10276040a08ac17502de059415182a50bda045440888130ef217ac40745f982ea05940b881730faa1fac3f487730f3e1f9c15182a50bd71934145844b04621b842e8c74d0a9f18742e7426d8bce136417f80ab0c8e168c27083070c5e05bc0b885010bd60a8c15285f904da1fa408a881084db17b42d1817502ca05c4327828b089617443a087490e9a1b4446f86e10c420e4434c8115096a12cc3b987e30fca09b4114854f0b7a1f1a34cc17502de1de41158229101e15243fe462182ea05bc31081150ef208ac1eb880f0a8e2032310c17502e21dcc11583d70fce151c3f145f989c20c1c2f3862f02de05c42fc86210fd517e608a849d102517b60b7817102e61e8c08a879e8723193c145844b072217422f5c17502de05940b8817310061e2c47f87d50f5a23f4326849d0516112c2e887490e96237c11588fb0a8e23d425a83d70e19044e27583110a36365a055c16f02e2199c27083070bce18bc05585eb02de200c0b881130fa902ae0b781710bf217b405545eb82de05c42f5802b805620222e9c279049a09e4295863d0ba617046b6829908a213cc2c6881b0bc9174e15585d3059e092a34ac0ed01e22eba252c4a502990b4625282d085530aa4127416d83ea05f20b4c16902da01aa349c22f0c8d1a46262815e8d1f0a642c785e48d0b0d441f183528d030e741f0839e8cdf097c127466b801a0cba334c0110119198638886a88cb70d946cd44cb8996191a32cc4850815195e00888c48cab0eb41cc44d78a5e26821cac39307120e5426b434b85ba06641a5893486330f840ac840b06321022329c4131af51926296839e8c770d8c27b85248c6f18f42a8463586aa06dc29345f784aa16122facd5902f917be30e85690bbf312c29f45418b82150429045d38556184a062c295051a06ca01fc49f097200fa061c0c3000a03122e6c2a90165170e09885b5894a05422d3c36d00320d3a2d2c24d04170b0c1284207840e0c14105459586160c0c1468209032116460268047089e0fc405a422b84620f7c115443f8516112c082869101a510ee21f84d3087515f61478235034e07922bdc73b0b6915e60da81b3049a094416f8235052a0984059420188aa11341a841ff83fe0804059455d86a615542ab852b035115362b2889f1b2d14ee00d88848a6f14b41e3839a8a6b11442ef45318392002c00b84f910c2065c18a851f83660b9414680288a1713fc0cb4509894618ba0c3c001030e06c2281c4bd0c1a191a276c4c705d2191a274c55109cb156411c8d9689bf021c260826b089a02d226bc01309fe215c1ce8d0f08aa12ec24f83e3016913361a78353017712e405d44b194961892257c4ad02a1125e2558150891b066414a819488d3102c204844d0879117e00f834e8887002c0e483da8847006c10f81b487fb129c05a43db832a0b2c0cb43d58396065400081b28747007c1a9438b801623ba1bfc5c10b8e0df622885e486c30c74288435d8906102a1adc1d512e502ee22780ba86b30eac1b080b486970a3c19d434985ce13140b1434785c2058a064c3b50192030219dc23b058a02ca190c0ff09150c7e0ba8173002e002c0e48046863b1ba43914319889a0c5e26080b4862718f42df430f8aa6156445581b08613120c1ce430185c212fc096815e85a30b440a642b58b76248214fc4510bc508be29586fc84230b2c101c2c5049d07c614e851e8353130c0d441e9818a030426282e71ac506a617485bd0c8d067e22f829f1ae5063e12280ea831b06fc2888dc90345062e37e863082f3120c2044167895610220acc4a1094e1022014c029132104ae0148942821b00a44bd40e980522792067c02913d902ee014822e810f00a404340b98052363a05ac02909d902ce014831681570294409402b822e1f6a014c0290056022629684f280ef061412640758cbe0602014c0290a1227ca031c4b705b61d7a01fc403091900d604e809b063d00a6014810d006900a601f8063005215e451a4071837e0682020c013032900fe03180350052346c020802b007e0c4c18485690c3a28dc2e586870e321c4438f8511141606dc129807103261b0c0cb40718cae19541898309040a28440bc88a08083018c519402980e2018c4f08a310ae2119c01a802913c200ac020840d1a620e8419a40718022137c2f384d70916278427483b300ea01c42b889e1006a00a469883a50082103435d8995081e25f2038c65506260c3c1848301131e0e94038407580c627842338a3080c727a44f0806308c217bc337802b007e179c38b86871a0a1bd438881ef00ee004403a868f036e143c29a8d5e80ef27a403184e909be0ecc01a802b0b5601dc189830904120c3c3428013032a07942668313061208240158685033227841be84e909be0ecc33784610052195c32a85eb0112092405581b509e6153449e40898cb2)) (q (ReplayFast.packedGroup 6 0x165606280288b1f0f3410f855d084516262cf859705320a7a15cc52d0571161e29784f28b0730ec2b68c3c8afb31a42b68c6a8acb32fc2b68cc08a9f11942208b66892707dc0f64435836e10d21e5c3cb077e02d20f4c56f0f1d010e42583cd043e108c29d8043092607a2021c84b079a087c211853b03d2010c1a74549874a345433f83848a8f0a4c2f2453f85c2057a299c3b7105a05aa298c18f0882158c2b2451980de19f4356450383f207ba272c4fb09fe324a267c4c902bd133627d84f719c5132e27f8682896f13ec57b44b5837617d46ee44b383f636aa258c21f061d12763a982f683cb07ec586419183ca064224dc489073d12560fb886489270904231446b84a605fa232c4f109d1118e0d881b5051e079a22ec1bb1ba1112e1ba866a88931abc6e84445846e02ca220c4f10c7a13940c7443f85d6057a213c27908450426084810b08ba012a1eec4d109b610da046c08d012212b40a643d78976347a088c355084204421eac93116e5025604688d301290ea6165820487230a642f2437382e205d404641038c3a040a1b6c1d3035d0d6613c81ae869708640d7431783020c2629f871b0d550bde30e85fe84db09b45a642f585ba02ca179c2dd05be3422178c4290402101a177c46d1a610b6e1cf8681062d0b5e31e861085ab10a41b581108583128c31442bd8c7a170215cc3c3073e13341cd42b584f20932152c49f094e0e72151c429080d0a4623080d48517015c1dd83a907350556241815506320e7a143c457080d0a0e24f80b484ff00641b6835084e307dc03a426d81de2cc2117c271049908b616e85cc80f7000403d410d80aa0432114c4fd069508361af835883e3159c50541e38ace160a0f0c28f0b29070e0f1830b03c1063e295863683170dcc329416580ae19520abc29102150556297830882a713e41ea414183f207b209fc0190d3904f617386908277115c347412385de132a090c31f0a61047e22d81f0823b114415a411b87e6063a08cc2e30a05045e27f8d0e822b0f9c0734113895218ba083c0c50499041624a84d10925040e38981018e16161206ac0570739034631e8618819b10cc20540a5878e1922031c41b081100960b78171026a00944e5403989ea1754290402b88ce34c2013c52b0c2d009601381250049009e012816f02e2009c08d87b8804f0484012c16f02e20334401802511f6009c16d82d70cce1524453402782e203343ea816f100613ac188802511f6365c01c80a5058212740b987ad004e23f4225828b01aa05d43c5802b02ca018c33384b70c721d8c3b2870d0dc20f5c11488f50a96229a031c1750f1605bc40181650a92151c45388f5045212d41eb86de80730c1c270862f045e18c2012c173019a1eb401388fd08960a2c06a81710faa05d43c5816f1006059418384e1062208c41ef8039014a18bc31880d100c60ae415e813d0282230443a8757004a33c441f40d182e61eb40ba878b02de200c0b882db02a60b5c16a8667087e229c4678105004600942be883e80c7018c1ef82310dbe0bdc09f8de70205018e1188062807308c4225828b058200e4031c15702aa0bdc3448de7054500e6160849d07be08c4225828b0dbe133c0a9866d01a204ec01c402781aa03340b987ad02e21f540ba878b02de200c01584e7061a059418384e1022a009c143827f050620fc46788c10226041c47d866707be12dc08086310bc207c405285a311da12742248062820305cc3d681710faa05bc40181650ae6163c2c488f7014a126c22284b081ab03340b78803005605c418384eb09c20c44328864b0c9a258c47d8667014a180c0c58d96804f033408e8115022e05cc3d681710faa05d43c5816f100600ac273830d02ca0c1c270831105ee1b5c2d086891bce009c3ac86b911da040441f802505e623dc08c86310bca02942808519038623ec0bb83df0a66035443a806104190406066811d022a045c0158100823b05bc401817105b60b543338107119d04560b880cd0faa05bc401830709c20ae416088c1022a0292080c1730f5a05c43ea81750f1605bc40184e702ca0bdc36b8de70eb2009c47681f1023223dc22281010205009e6f386890892009a08cc5730b0e029424e8624822f05d43c5822d046220fc08988fa822b1624318410789ce136418682ff0b72178c3498920804f009c1ee810702760352066c1190199041630186fc819b05bc0b8811f0f7d02ae12885bd081500ae26c82ff0bce02ac32381150b7216dc01580cd054e275a066c16f02e6138418385e70c5e05d40b2817109d60c44401878b11fe1f543d688f9119e193424e82c1088212cc13f82d50c3a27ac2ea8d9711f608c41ef86de8057179c26c82ff0c8e168c27083070c5e05bc0b2846308d6119408e82a500561934066811705e2200422087070e02109a066c64d02de05d40b281710f721db43e687d304fe0b5422084270e061bfc31186970daa1a340668104823b05bc0b8811c822b02ac27083070bce18bc0b78171022a09b408ec123023a17cc3e0426d8bce136417f86470b4605d40b8854f04da0bd417881170eda0f7c1eb87d70a8e1f4217ac2a508960a2c27083070bce18bc015864d08ca118c0ba816502e213ac18883910e1a14043a58d970b9e187c36f82f5022e1db411887d685eb05d40b7877704622012136c4e1060e) (ReplayFast.packedGroup 6 0x18a21e5c0250d2d0e560128394873f009432a4383804a187a17ac02505e90dce01286ca85d70094175433b804a173a193c0250a3d0c7e01283ca82ab00940aa42b9804a0ae20ffc02503fd08b6012822c863300942c84311804a15e2186c02506310c1e012833a85ff009426f420d804a0832014c025005104ae012812a81d3009407440cf804a033a043c025010d02e601280b8816b009405a40b3804a02ca17bc95b049d0a0e012835309761a1420382f1050505ce012817512d23594002817282eb0d7c1d3839b000a0d3a0b9c61f073d029602d80a4808313fc0204171801a051a0b6c4f1137a106c204860f0c0e05b4128416f8ad20bda0b6c5bb0b2d04be0058692821b120c1e185d30c55024e0db816c810b1abc235406580b614da01acd41120d009601283a1006a1b4c4ef817502e2024c1d2897e804b00944ef803585fe1b6a012c02500ca266c4f5402586f61b4c4eb806513d605bc0b886dd006a04344bf813300060c3401a8025054227c44eb806513d60f64233806313c500d61bd86dd13ae1b4c26c817502de05c4270817308c20e1437886f90cf2198c04281310e3a000c347899d12fe04bc0fa81ed117a01b44b58035013e1fdc3fc85ff050104be032830713d5021636e86d313ae0a84097808503dd0c360fa8307939e13f4470408582ea05c40fc866912fd0196032897f0ae60214183831100aa1b6a183c30d060e2362188c17502e21c3c1b94075854201d2032c065133a1b6c37b871d08c20a8436b89d70cbe12644ef40658db61b5c2b9830700ca01840ba84eb09c2103c37189df13e218b41d983a50c3a1e3217fc40f0dad0196065896b013202142b984e709b20c340ba830709d6138418882ff02e6099418f89d3064e107c2ff89db0db6103c4eb86d30446277c1e88701076e01941c1440f82de05c438a4327819625ac2b9830d010a0c1c13289b102ea05cc2ff884913b60e8436c840f13c61024203846108420c9c36489de8db3276c4d8809909b205c427581730d92277c1e883b70fc203d43d846c993621b6436486d6862f187418b471d82de05c438e465f890a1bda042c08512fe093c15089b1060e0c444eb865f139e13fc00982090331197e6e781f50cbd02164d8817502e2021400886d90da6362238ec05902611c56242805d02651c3e04286d28e1b0e8408b4707837205fa382c00106651bde0b781710ded1c0e0fb85de8dbf1b7c6ae47018de61be467a86ff8cc60e064a989171ab90c9e1db816b1a3a0e02050c3270811026e1b18d7a80d3159c38b4067874a07e42f7406582ea05bc04d806500ce01a43ba80a10f01019e0ba816f02e21dac050876880cb05bc0b88067013a01943db409b8dfe019404d46ff82ea05c43c180690edd1bde02c81328deb072c0d746ed87420f62371c2b1090e0092370c9070dbf33dc4a9409b82de05c43e5809b0f751b4e36f86dd1ad613fc36946dd89b20c1c27082ff0db91b7e36989df13ae07cc0ba816f02e20c1c188801309fe35ac1048055011e043409883a108c20a841ec46dd8566124401244b5842a12d236dc9b10db303b44e5410d804a139c26c816f060e13ac17f810c8beb007c2fa46d7936203bc4f146d3860e0c44102410d821a0aca2e8c4f90ba1051e00a814685370b8c1594033853600ca368c25b04991b3e26e83788d9b13dc29346a3898210e2175c1b3036a0bac059463984c613f42ce423d89fe004c0eb823d009d0b86170863882171a8c08546cb8026142c19d8198841709e410582b48d931214204462b8816102422684c10879178e315863108e2270a1bec29f056a04ec131837d080d0a7e2f1829f050d06ce0d9823503691b0e00f82190362090c2ae46bd85921aee3158509115218ba35cc5530792191a352c29704991a8e2298459080d1a862e0864f0d3b11441c84699848203aa34bc3e3010e0d141bc84fb001a26da349c4f910e11a4622684a901691a3e02a80570921111617284448d1b0b7413e468989fe06520a7c3ed029e0c14073414f8102053a341c2370aad08a613182288d0308ec685423d847a065233fc4ab083d19b6166849685eb0a3417a466789ee0dbc2924655893e12f405a41a19ab20682329c219039e06ba285c0130a151886205843104f90a961528620872b0e241ca8d1f10910e262508389092108be12d822e8ca31284248419384c613f40c9464f84f2171a326c2510e5a093a21dc43b0872113c1a7464b826218e61738250899f02f426780c0895b12ac0a6414f895a053a31bc00104c60934114c229049d18a6203800109f602ea312c1cb09f2065c000854510c1188e0e58545035d17961898d6b1ada0a4c27b85e48c43113416d42d78a560b5a30fc49f089a12e405a40bb86660cd405d84088c0712f420543fd86660cc422683fc8b9f003c2e74233802e08ca0aac52f02a9173627a85cc8b1f006c2c745ff801a1cf224dc05d09350a2e296828a8bf3090c2a645f587860d3a2f6c8a500ce00ba2f5c1bb1af9176e1e183528a3f13e428f45d183b6002c0cb449b8a5e126a2e7c1970332071c0ff45cd8baa165a2b2c5650ae215bc66545bd98ea15bc2be45a18b0615bc624436b86d6176c29044438b9222d2119c31f04650c562ea859c8467110c69b81c9062a06cc0cb823305ca0314059451f90c2072c0cb851f0329))))) (q (q (q (ReplayFast.packedGroup 6 0x13542a745318f2a0f3429847e388de02d22ccc5990b3e115c691472383721c8a3efc5610a451f6e11a81a703b90c7e24f8201063d1dae3b5824e8fb307040bf458d8b1a1a722a0c4f10a811da62b3885e8ea70f0c3b4474d851e1d32350c2790d410c7e00f831e8c970ab4325437d8da20df21cac4bb07290dce27f83728087006c0214629852a18a2347c56b0ea508ce006823289431284347438989760e2218ac4f506291e561e687948a130b24284474189421d02348c4550d211f5e2ea84f50b2e0b3c18a47d58b8a130c2e047d3816607fc0ec80408f0f051c003804900ae34821c1c78707050f762e385c107ba1e1c26287d188a202d23e4c1fb12cd1f161f683b300fa0cca3d0c1f70f4115661e087c9017d039e073804887cb0f942ac462d889e0fc405a4319898218b205fc0bf079e1f12073c0b508a6039c072824106311f362db843c8f970f1c24d459183ee16423e4c3f30aa11f1e067840a8f8b0f0405a47c3966203b45a0460f9712183c5c347918c2e12f4309402985be00a2314c23b1b21187e30f87910c511f066148c33076e2d4a3dfcb910f7703b45f347b988660d32283c9a50a0d1ede3ba847d01691ed637c86630de234cc49147ad856a06d613c81b48f5718f414d47a9897210f426d849084f709ec13980b28f4f097413080b28b27121c53a8751056214ac2c947a38a5e120c1cb47a183f22b42097c05b003a0ae2041c15d01460ddc09785d103b6020c0278297852e26123cfcd6b18211e6e5ef80ed17111e5e39c83a501961bc433c83228f2b00741a7478d89aa14b43c64697834637140bf465d842a197448345d7803e06c21b5c36309ee14841b585d708ae1a5a1a8c36306a110fe05f843f01811e4e001851f89f6147a3c8c1b903822ef23c7cb8d172e10945c8448f872e0e6c02e848e8f1b0f14274461f9512187c53f478b837206ec55c4789962607dc58045098c121422330c1c10cc222e2193c013064d1e1e26a84e3086d1e1604383308f0714bc1cb412b802204aa3c0c3a701691df60dd87228073175427880390a4e1dee12181dc8ef315c438943b9849a06d6062825082eb0ee40ba40c5836606d4062846a8eef016c0aa4775881610243b9c42f0edf105c05a476d8ace340c0f1476b860e0932168c08f05a202423b4c52d0bb600141a68691073516ae20d801109f602ea2bcc01301350d4627b8351069e15e427b85aa8d470d44351834e814313ec20d832d01420cca3b2c4f107351d8e23e86888b7b0f242de475f894e02d236fc24f049a0a8413386de8ebb15a4277475b897212423acc21d061e0ba40da475784f217123a6c27d038a02ca3a4c75319d215b467342ed8da20bb43a4821901660b143a681a700811d4e2b8856f19dd1d363688749043211ac126474b81de2e123a4c2ed0da20864337c66f01651d1607880ed17211b4613786d08e87096c01441d589c63602025c1d500950bd6219828285870b0c17a474189760f8405a46d39546315c1ab8c5a88b7116c2f045ab89820ff213fc4f7001a09fc05185ab0b4e113425384c10af202d205cc36309ee10cc1a8834d0002026c05c840a8d4b015c0aa430785ba06640cb828f060d08ce27f8232809725cc00b8377001a057402583ed0fda029c03986d288b3042c22c81570d491cf62b380968e67159c277449d8ad2127232cc409080e11bc21580b4858f12141d683a70756017420980b5058e131432c42c7827204cc16384ae844708d40ee82fb04451cc62b385cb1add1cbe0fa81ec831f18f4295818f09d2158c529472d96ae2d32018c3550061111e0e084468e47371c0bf434782660d1c09b471d8aaa1b2c2a84673876e20ba330c6610a2119c60fc8cfc8bdb07043388d330bd900be33986e506ae00bc19f409f890a027c205471581b6023a387c61d03e10a0e141840a854b30cc2198c20813f13c4242805d054900be04f802e850312ec0008281065e0f8c1e8840708de021a37bc40b054b0a9420446e3874a17ba36ec243051e02ca36dc63d0a56154a36cc2af0c320ba412846d780320d941a746d3846e039a365c2ed0c8d1b2617e86468d2f13dc04d8d3b0c76000414e893f12991a0e0fc81810d5a1aac6938d050e36197c1c2422b889e02d2069c22b0e66034a012c0250d3d091612286828d2709e408c4691894e0fa405a43df8b6e24fa069c3df01a51a3e1f08d928d1310c4205446b85860b7c059402b8ae200aa172c57108ce346216cc013003e06c416c850b0d120b942354685882602d2334c4f11281197e0fc87dd0be717cc0f746558ade095c45741a5834a33dc0f643d988360f6231bc3e3016918b626185508c532ea40df8bb08c3f06ec540460f837229ea1b3c3670169173e22a89d08b7b0ef405a4595885e02d22c8c1f915b908c60fb8c5c81a708c4069431f87461a1425d80b4817312ec24f8413063e02d405c895c8afb12fc262840a83a307340e880b281a314ac068457987c215ce1b783308a6f130419883e107f90f5e20383d70815147e20d80ba825713dc19883af025513ae2de85710af9139e0788cb6817702ec20344e187c60fbc0c744df88ea02d2114c251049a0bcc16180b2804b009411444d9804a18da05dc025017511ae0128594888b009422243fd804a0ff2207c0250d210a9601282a485b7009416d43d9804a) (q (ReplayFast.packedGroup 6 0x7e40be86ad10e619f46938ac28a2f145c2c645bf81da2f422a3c5bf0a8e171a1e2c9fd0e850eee2498d3f11710e5e32e8cfe85b7196423c840885a3004416841658a5a0e5c1dd83c482270b24089409f80ae105c04f81650d960b441f883e70eca0cc20b2c413082e102c16d8165010e13c4198409f890a027c205878502c911de26884d3083d11be23789c08547105c15180b508ee102a225c41308950e76296839b073a0eec1514705882e1dcc3e387b707ae0d32342c4a70d091bfe205840708fa1a1203ec24107da01f401e80ea8daf030c170815e8d97104c15142cb85960822348c00d0fd91976000894c8c6f003400345f9889a1dba18cc1f906322c0a2fac0111b790376006801506e2037402445db89f6162425180628a1f00341b2850f065e056401b43b1816a168411d84f706f100ce214842f06ca08ec05a80e3006617fa11dc011082e0ec2058c305047602c22d0c4170cad15560fb865c89d30d7c199832d000213a2287c35f003219ac274c3e112d9137e06f80c2891f0dc405a43ab8756105c3d18637066112061b180a087570eac3c04477897213041cb442d86e20cc21fec40d01750c7e203831f08150fbe0668433063e101a1e1cd530dfd0ae60778b8a841b0fd42b885a082eb03bc5cb40e581de2e62069c0d30786192400285db069e14b4382839681a703941e1852d00ba120423b839b078614b40ba80d3041a02d41a6842d0571039608680e4872314742fc431b84a209343d583910b810c660fd81f716290b0625e878c85730c6c1e1852d05720fac34e407180e2219c28742b986360f0c29685550aa20c6436540e581ca04be09783c31a0e1a44002864908f2100c3a9412f86360f0c296812f09aa0ae41a787b9000a1c3c1cd42b989aa0c6c1e1852d07de15542a8840708661b2a097c12f08110a8e23c87e2825f11e423782a281cb0f0c29680e5072e0c6c1cd80050bb612e4247849f00ba015c61e8c1715e62f9c06986d7109207e41538c371532137c5fc40e5878614b407285db069a00141f4864901a6083425e84e881cb0c6c15c83c30a5a04bc61e8b4d02ea034c06b8705186e13a457985f5069e130c1fe8c09000a006427f84fb0c92039454c81c318720b0406581bf0c3a1dfa151c2a301691a461e1852d069e176c21784030d220e5a34ec69d09d11c3e1f5871c8e0b034c10684c30f191a7636586470aaa0bf452944df838221ca18dc4df07860c6c002815509361efa2c3c745173d137e1e1831b000a055424d869c8637034c1e1834f0bb6113c296858702ea0c6c27483970c7e137a35fc0ef17491a7607787451709143e0df850e8d1b1e8456981fb16c10ae6001800105710c661e1852d063212f42ed80050c91034e1e1836309ee034c38289688c730e8403241738a5a24da069c52d078605ca036c6c70d7e19f4393806d01a614f2306c1c5038e02ca021c0430bbb0d8c3ca41118e6204443b4431584c618e434f824f062a177434644b789ea007c188898304de09d405987a7049e0b242cf41b5800a06d21c5c3af002236820f5c42502d506ce2b38748821b03c43a541098d4e36aa005c4f1002e0ee4133827902120d6c0058b1b162e13ec58c81b30c660c3a005c01702120ee413a81d106b6002c13c84fb0716094c0f584b716122c2c5838add0ace025c0778b01021a2c0a25bc017077209e457c8017077209d408481d100160d6c0d881b70716094c0bd86af0d16159c25b41eb877209e40d881b715ea07ac3898d330e1605ec584870f160d05ee0fb817a87170ee413c84fb036206dc133824f11c60a8457a838b16122c2c4018b06871706c40db81c883d715a42b68b2a839307dc439410980162ba457681f7041e042412782a115da07ac10c8017077209e4331827502121fac57c807915f50426129820f00162ba457681f712760602053c0f115cd002e00b83b904de1ff469b81c90016029c1c5825f088a04221c5c38b10aa093a288c251049a183434e85c0863f007c18f4085831a14441338725010a093234bc7130d1634cc6a98696851b093c128864d051a0be4132480b8376085435948098fb2201e41b88f286c307041ab836111e5201600b87ac900713c43ff81b30e1218cc423850c900318f468f461189e21ae430847ff8ad21c4a3fec00b0fd9029e69b81c9014d1fee1338d7c846f10bc20c80b483fb1e9c3f540a7800a000c0268047014e08dc0fe47f983ee210c67b81ee8dbb0be418282ab0a56185a35cc5e3059e238a068c0d105ae0aac2f1435383520d4a276c4f101661b0c10c81b10dba1ae21a9c4ed06a51fde204824f0cda04da3fac09f01111fce0778ae08fe326f403187ef8842090e2308532821b06c408684f10f4615541218a528e5f083c39747e583ea1c82004c0091b790a7e00d80c48527101c126859b052616ec14f47db80b2031a14ac28f052a09322d8c28f0fb503961f680e483a713c40e985d90b8a1f542938437889e10da29fc2fd0fc907460e88972824f34b406180010a7e049c047444189e22682114c4fb09ee110427185e48367172c2b385b0820f007c0d9810704511fae471824d04de02ca30bc2510c2e093c167828d01651fa620a842b08091f9e1d68064878b0f1405a47e58482133a1d8c3b1065d153e210865a88770d3c1a9844f0fca10ec270854e8fcb) (ReplayFast.packedGroup 6 0x341b2800702ae117c024804d048202a40198114872326ec3b980e88637007c18f83b90842099c4a384e906272fb45f4876917d5085e00d8217130109a600f87950b1e0e4429d423784f21eb41058251002e0acc17d82fd05be079c1ac4231803612c20fec48f03fa16f43614227803e22c416a831f046e12da0b7c1ef1b4605ba0c1c227080d008e5ef810d004505ee1ec87930c6d05b626d84d309221fa201fc4e908660334203841305a6347a011c31300462f74118816d007e31940dd8c59010b07dc2f9403f8626008c01f808502f606ec18d82670dde068c13486b103ee1fe4699872903050c6e22185a508560c6a169c4bd0a8d05ee5f28c7118da15a41694085807e0c4c25981bb010a11745568aab0ffe15a469986ef1b8a05ea22ec45d0c1512ce6388c6d155212062b481da810b09a43058aa2807f008c189808509022f9435c81f701a214ac31e845708c211ec2388613007e0dd415086ed0cd512065f28c5701a2118423d847106ea115c210842b007e14cc067866b16b20f040c7445788ae101a15ec701070d0216011831309021ae4068852b0c7a184c150808515461fe41338511088502160dd860b039206ec62e86d3010a17242bb82bd04ce1c8a240c6b9155206e4295863d0c261e1462d42b784ce1dba0b6c4fb09e62f9c27d851f02da018c4de800d014210c4215837909ba1242118c02306262f7424084b318ca319c0dd8231056e1c4c6998dd1173d08c663281bb04622d6c2aa8c58896710cc06684070826151c25e84571a3d12062748be687fb0ebc1984377937205aa189c10d00462f744a3831317c20ddc1fe845d97de15a45f543fd8d0e1c4c34581db19ea34cc331838117d612cc3f64377974e2e8c2b481f703b60ddc2f7431389ee13cc5f3841b00c626f425c85cc852f093412885a5052d0c260fd830902f90ade635856918cd09a6630856918b908c62988d6a844f162c189402397be008c5f640f389f602843ad8063137a0d8c3d44023846203cc5ee8be507fa089c0118bef04d215bc343873b0ef21c24359820f17d22fac5f1850d0b9620e4212855b0b5e0ed4319855684d306ec5f4402397ba0ff45f2823101e6089c0118bef00f21abc15b810586ca0064172402397ba0ff45f2823101e6089c01181c303720fd4082856f17ca2fbc03c84670ef61abc133853502fd089e22e826917de119c113800d0ade1c6437d84fb090210942838925080112063d18c6288bb13ec3d78269044d0ff60798bdd04622f941348bef01de00ac1bbca7d07420572134c56f03b5089e0778a7c81e72f7411880f3044e09a2169c68b0d5e318c5d08c6d05a619cc5ae42d39a262bfc6e78c5a856f2aa4555845d14f909a63f1868b0d5e2fa45f5845d1709089e1188bdd01e61d6c27587a318c9028620d80a1137a0cb425c865081e713dc5f28bef0ada12041fe8c6700f21c6438986af0e3e1c9c30e80f3154e0ddc051815d081a0e842bf85390b92156c29040f3940627fc0dc891f0ef6259c6e8817f05a609a411382b701e61b521fec56d09ee01e438c81db0d5e198c38f83fd0146057420683a10e321c7c2d48c5d173a18742fb43fd955629f425982550c3a298c2c2801107f912062408bef0ada2f9431d8803154e05741d080790cc631642d4c4ef1a4e16a41c248038ada076a31dc56d09ee106c03189bd014612e4210849102b20cb41aa81db0a0e2a92240cbef0ada120405b855b04fe15b403c871303b61abc3938aab14fa1874259853914c60e844e6448184fe0e240ed8aa687130d8c27b83d9083612044b4838906590dae0df86ee816f18ec05b836b14191d6e20d89bd00c6176c3ad423197ba251c1188c6f1002317a3e8c2670fa120060fb87fb8bd601d613380748f5f003400c865b06ca14dc1a74231928e2f745f2899b0f1a159c63681bb046231742f9c7fb00e916b61ab873089d313a44de403786ea00da2d4c1f70be6177a16ec2dd05660c0c13e42e585ca0d3a29ac25304960a843d785a90b5a216429a885085cb0ed417247379ace1cda3fec4090f52101a3f6cb4115ce344c54747e38ace15b463947d98376099c37747d184a61df204bc56f012d1e8e0dd86968f1b025c5f04075849a094412980748f0b0a840e44781849a1dfe1288253054209c23bdc1b90ddd1dbe1298722886f175413c87570faa10dc2a041fd9af207f23b2c7a7049d1d7e2f7861d074225242c2460b83721a2c37786af04ce370c3ec40398baa1bf401c86cd051e150214bc9370c16175414b431d915e0c745424707802600922e8c6a70f910fb627b86cd0ef6148214bc5d904c9077e14781de83b706e4343871319ea34cc041c1a31b8a1c1a027c5d101460a5c0ed815d06ee020c07f868507da013a0c9c1cb04c6009426c8193049e003c42a88608887102c20385c7097a20021b0c361088620223a9c5450a4500a637a802902a51d2e14c82648c6b1b9467a83410c6a068a305c5c10c160a6a2e6c5cd0812128c303849089d310cc217842909f6106c2ed84e90169123e23888a886d3006405a85bd06d20d3a23fc3b500e10e3e006847f08ea0dd41c7866a86eb0dd4247442d885a17e2392c4211379115e31e831308ae151a387c3e10ebd073e05981cf04f91b2e25c87d08cbb12f42e3422b897208aa32ccb4718260edc60a458d874a))) (q (q (ReplayFast.packedGroup 6 0x2fca207c501128e02a2202c5bd0aa10eae006842c8547104c1d5428f88260a8a093c053024d028627d80a0839f0a3c0e740b1848202c204fc011013d0fb620d85da84e71b6430b41d384e6074a1e5c2350a7d0f261d28682878b1344207439788a21f321c3c3c5049d0e0e209877286cf35e43f54345889e0f2a16ac20d0b0506ce2d181b2829f100c1c140818102053a036c17700d9089e2718558834f25346b2839700020f24342809a815302a460c80a908ba300a0b3c01f07720b541f78345063d02a60d38c0b034e2fc41bd81a702ce02a41eb8d64815310a421980a904fe0d8c04983ed052a1b320b3c1a702ce0ed4113840b08c20a763da8386844f069c0b38429053a16f20b3c22706c610cc21784290b4e0d3c0028166844f101c205834d08aa11f42398366834f0dec1df802308ca1a6c18f801f077230041f78353034e0ed4282820f044e10120d3c01f07720fbc1a9831f0852089c04981a688cb0dec1df802308ba310c23283b50f6a1eca232c01f07720efc1bd802308ba0fbc1a9831f085e10a44b687730eea310c05a846508c20a9c32b849915e9103e251840f0811117600f83ef07720d4c18f8429068b089c04981a7068a10142a58528880b0d142eb84050a2a1172202c6690aa5069e00f834f034e144c28e84f30a8a06c20d3c01f0aba15440d384f10a450f362b38c98877f007c18f8429070326ec15bc7b708e61dd214ec4731381077605a8473080a12ac1a3416782ce13d40ee855f016a088e23988a883bb1484292829d04460774364855682cf0adc2af80b508e6059c1a342b78cd21c72114c65b05e2143c4dd877282970154268814b08e60d1a092c3bf12d902662e7837880db0adc1c08947045201d4283802300da12cc076854703762b6c6898d4914f60f640228357172a10843988457172d01b66178c1900da2bd4689843b153501b660c809903ea14bc0928d2700d90ade15b8947045230dc60b81bb09d62bcc0298d47072310ec54c438187020f34114855b003a1e5442585cf0721156e03a8507004608a44a38c25182606ec2c6855b087707dc09243cd845215fc00e8947079a10ec6b5457f856e308a1c0c2b700ea0e040118507185915de06e80b4856f15dc4a3822900ea03c401180591a8e0adc54d457780ea03c401187510fa236e22adcaef1a262a522aac52b0cca309a2a3c1f50ff514e638b87131a0a34cc3f24097812e30a229ac3650f2914ce0778a7a87ff1a1c68c86e507fe0d0a298c0ef171d04960dc85f280db0e940368385024a07ba297c6c70d5a1f92288c1db152d143610d80b287ab198c3f242979526344c57642578b8604e2114c94700ea08a401187511b72141c129826704ae1df41ea425780ea08a4011875104a60a5c03a822900461d441298db904ce1df460c41eb83d615bc12b4507890e164c15886b9004d0a5e6a18296845308a40768b3089632d3c5a9876916a108ee1a7823b0b79126e2de87b8889b03b45c643e58a5618f41f286da870301d40ea4229928e03b45c58289172507560768b8e834314ac6b586650bca075411440ad89ee0cb203ac165034201d405683810f9631320d0c075015a0e042448c4c80eb01d43e580750eee01d40d080ad18b211343f38afc889b14bc0fa89370ff6319203ac44d0d4a06840568489093607dc03a449b89123162226c489015a068424d852f09620596241840b0812113420b84a702c912c657e8b5b02ae24dc632449b83422f8203ac07516b502b6056845f8f961222056c45f1232126c29780ad096212d459944c781a6315a24dc4c70f96126a263c4890937126c22f8918896f0f0c345449b89361f2c08642b78ea20adc6dc449b8912126c22f8ae68937122424d81f500ea2cca24dc4b10913126c02e84890a5e0ac425b84c70c3112de6dc82b1117e04e2258cbe108bf0fd41c0c1a10d290b4635a86c70701068625887e701e212c43528c1703ee117a06ac1b90342259a056c057075a035c06a8d49015a0b42258c4b70a0e12dc078850d096203b40fa87770ff62f4a286c777182d141e07880ed0eee2b7a275c1f50be5135e2418062896f12c425b8b4709ae03b456644d783ea1fec0768b3a896f12cc25ac1f700e912ce0768b8a894f0e9c253848300c60d7424985f8896314bc49b44938986135a22fcb4d00eb01d437043138ad6331a14bc21509250a260dd8554846f06e46ad419d890605e429782d705121ae20abc1f5096901160dd83571012371402241158d4e3742049c5e112420a64126404d8dd2349c0ce4033841e225c4b940238066008c2e98279052e08da019c04d006604541fa84eb0d7e2f94011891917c22f8c277868b0dd21abc0f58b410036352457380930a7504565f6804d022a2f745f087e317d62e140fb8108822b00cc0268be708361ff2019cbed021a0134011831317ba117c08a865b020e1084133803318ce1da4632411582ae04545f5445f8626007c27b80b712d211762a184f2862702a45f3415789d602a43f141158d161abc08a8aa7173e31940e08dd0822b007c18f83b90842099c18940a9871213a2026c04d17ca1afc2b7878c809b2f940268be70152055c08a431b900e22920abcbed0ace2faa08ac78d17d902a627d8665083626f4031847b0c0e10f42288596809b008c18d8be68067007c1dc831f05e2) (ReplayFast.packedGroup 6 0x256c0bf86330af61aa21e1c4ef0a721ba41e18b2911e629aa202c56b188907a6188807d0ba607a21e6c1f719f90f0e2128af8863b0d5c0e0831c86230c4415c8c168623006c3d682c90a7606dc16a884e81d303a41884383971a03bc61140e984ea09bc07441b383661d242b48cea862b0c54292407d80fa239a0d8c4fb036101f602d83c7043e01f4032437781de2e320d8c41d065901f600d80c100fa06c21afc4ad08110d4e00e8bf483d32fdc5ff81e917e5002600b8008869f004405d84130256102c23e83b1069b0ebc2b9412b88620c7c09542bd87860af43758376867f159c642431f86de17e217ac6b704a10bc600d8dac85bb121403142c9970e03bc5fc41dd83ba0942108c21117ed0ade1ab82c884230adc3b08210856f084416e82b717e614b4332807501de2cd45da8bb300ca1f9c30e83a10b22177a16ec405056f01d42b880ef17690a0e225839c84230844648852d081e0a0a108cbf1056e0842164c47f067d0ade03a852d081e325415b8c8305922ac40b884b716c50b26296840f190601d464a82b7125208545b180650fce0e8418c85ef09ca022215bc5691a0101461ab8050842308445ee42838d36313a021c0430929039e00683650032007432d834f09821a8c27180e6807f1a2c41a8663036e00fa073c45309b6039a021cd270e7100fe39785d6803b00fc00e82f50085026e07682a480870adc02184ff002602ec01f801d01360e0c14142b78bba00fa0f1cbf70a22301a021c04303c50a9653d81db170d0a3657a8a6115da22e4574422980da08420f8cb05037e29920f1c03f003a0bc4274809b051a0adc3ba80cf03e1010e021803e83071c6c32f40b7816e2f5a0b3c46d054e1262092c56d079903a611687648153075c6a7409b803a049201fc0d301d202a400984ff0a3e1dac01f80bb1862094c619809b081a1db4617403f81d2060c01f409b81d2004c28f809a825f15b41a640e9825e03a40548bf681d304bc074806d015200fc0b3841500da33842748cdd0ad2076c56081e30451059e074806d007e1054074806d015213a46178c31070206ec3458449171d03a605480e9025e2fda074c12f01520cdc0748167007e32ac152831e82cf04bc07480a905ba04bc00f87ad186503a62d18167082a03a40548167195a15b465382c91952172c30e87190e3e160412a8bba82cf03a405482dc81d3168c00f83b901d20d4c0b3801f0772099c18f8421015213a41af40e9803e03a220ac2c90135103e242805d0ded0e26150885a86bf30bc3b48c30869b159c66f434981a6305218ac45b0a450b765fb806d180d08a600c8228847709441a4813483e30b740eec24d0b4a099417d82b2819b11b4153849c817318c430a403f817200fc21982f5019a101c002847308fa104c0ee835f0935078e00c836505e208ea054c38906f602a40c1834c81530e2446e80a903c62d4c1c4819b06f60c545aa840f16a2187438c871f09fe004c20a876b169e094c0f8442d881e2e0c2b48b7e830714ac55f8182885312cc5f041e383c623741c441e386f6078c1a6c0b90699078e1c480a90336078c18ac3150d3e098c27e85990d7a093a0f1c389015213fc1bd84150026078c60e8c45189215a45ab41e380261dac12980bb081a0e043898b570e16306c0f18c188833159c2174199832e1a040cc43ef89fe004c5ab42c9859213a21c4c3891ad602a403683ef03062ffc21684ca830735ac219818308ad0fbe4a3838987de0e241bd834c87df02e41c4c38909d20b241c4c3ef16860fbc054809b08322dfc5c1838916f510661f780a90136103c5a781bb109e2d1a207c56708b90fbe1f784e905920fbe04d80a908320fbc64b840f19350fbe20c83ef0ace101220cc41918820a2460e441987021a2c35783c3183630640dd8dd11715103e2b4868b0786321a202c68b07862fca1f7cc99190a0efe1e18078871306ec2b48696816f15a45ed409b816e026c49b83630002150c1a741fd83fa0e062b3844e868f0d1c664856719950d1e2b68569198d0b261c483d905e20e020d3c5c90b65026e05b809b034e157c1c141a7816e157c0d3421181da2e1a0fecc490ad23112054c347063e10a400f83b9081e02a40fe83ef003e0ee418f84291a4609bc13a835304220c14130854d049e0b242cc859b09e21064202421187de007c35d80b309da165c36184190b7902a61a3801f01d20d1c00f83b904de09d405488cb0166097c108874e81530efc1bd8347003e0ee41f78267063e1084054802301da2e5c3b48b9488bb15b45c041d1816608640e843bf877e0d1a227c56d188d10be2b68bd8877b09bc13a88cb045a19ba1a3c34706d3141c3cd4347881e0dec1a3834d807e10cc1a64347881e0d1c274827c868f1e6c227840f182213a41a68429085e0adc26e83bd06be25b41b480050002303c22e846108120d1c206846509fe045c3b583af0cd911962328c0d17e209543b64465976e2ea430f884e88bb34c43868d310e2e0a34150849d007632821a6c40b080e0d3424f84130b790d362058407069a127c23e8d0706be02d2227c40f181509f613e8cb10ada32ca13ec5690ace32d20f0c1e104f903a64dd8283070603a2207c0b9081e0dec20ac363002615e422783d903161c142af80b6862b136418a8419082a0a0c4588594889f004c1a8442d8e7a)) (q (ReplayFast.packedGroup 6 0xf841f386ab0122341434681ef168d00ae01f8009012e00ac2838106805700fc5a980971682035c5a581a700562d520d3c99b0e7a2d4206bc00902ca035a083c7f501e610b439a40d78012025c01f801d0a5a0eec216810700ae0a2c06b85f5075a1bdc1478280820f1e8438b87131a0a34cc3f28acf08222b6204bcb47007f00fc13c8781012d039e12887ab01ce170202fccdd0ad2338201fc009007e1fd4283809700be03ce00e8073844616ac03189bd08fa10f4024c4e30b9e0ecc0d8403f812e002401f8073004601240798106809301cc6b5899b128e01240d3846104020edc14e41a7803a11a431f861080e705941dd805f83fa1cd2015c2a7005501264cd86b90a5635e400b8691001a0ee402f826f03a2042c15586dd0f2211c41ba804900e6038c22580ce812f002401f809704f209440d382ad0ba6307c15a880504a61eb41ec817d183615a40f441a7809630542e98c1f04f2094415a825304162f8415983fb043a1bc421a83588277101c09d85c482fb1eb41ec827904160ad449b84f70ca6099413d82950bb21d4a04bc009007e10a428387f5183e307404b8c1482eb106c618411f8ace19ca083c1fd0ce60752073c29907b2099204bc56d0ce500fe004801d1826010c004801d1852304c04b8c2101ce00fc61541058ada14e2073c73d0aa9025e00e8c2902ca0eec1c08734809709e412885d304160ad43fa808905661eac10e864f0b82145c1ac403f8ada1cd2019c27504de06ac3ef80b2805f0074609402b8ada0f32005c56918710026005802b100a0024019899b061e305a004c04b002e002429683bb0eb200bc0d98c17035a2bca017c3bb0a5a003400b83b904de074418282ab11c60b3c139879108ea0e3c1ba841f130a138c3c3402b801600ac19b803f020a00bc5398b6b16e60d5c0fb8661063617242108756805f0cdc082802e808709e4073403f8056002c01f803385aa00ca01fc52b126e2d34017cc17153200bc61b40338e6a305a005c02b007e20140258017020e002c01980970d161abc33180f100460aec346817d036e25cc107811e8067266c1dc826716a61094258400b820e002c00b80f100460aec01985650ae215bc6708043165d00ce0788023002e0aec019833718661f041ff403383d61a2c3578663182a1054019400b802e35ac4cd810d0576002c1b385390571047e0f68b46820f005c0068de50219025e2b8856f170500fe0158337007e025c082c27909ee24dc0e98653086e1eb4000824d04a2169423580b306b20b8c32785c1023e146c29b8556812f09e404b80e78efe0ad204bc5d3056a094c0f48571183d00fe015809716a62d1c0d3803e812f00ac0838105012e266c0738175034f15bc0d340e7841a092c16a80e6812f025c347828d02ea069e21284f70caa0d540d3428d8d1e0834073824b958200bc66d420d83d6080654b802f185d025e29589370402025c2b58734840315bc39a4107820a30740f58c14820b041c1dd852d04f2093412982510542174c1388937020a07a654984471831073e1d68290820f05cc08341a78d161abc0fb83cd109e060415081b704a6092c2938267034d041e08383bb039e1a3c39a41cf8776117c1b3868b0d5e03c454788b917d1041e1dd81cf09de1ba40788107091201740f483b51736330c0288aba83d314b4324839b058204461d3869c820f317c62d8c5d063a2a8a082c5710ad63322073c3b707fd025e6768cc7005e2b1a01fc65514de0d5c5a7402b805600fc6114079897e058a01fc3770057007c3d6802b012e305c61e82d501a6007c01f8af30576008c15383cc805700ac00f83630d460d441b188b101a6136c1008145015900ae08381110056034c03c8571003e3104078802305762be40738339153d01e62b880d3003e03c403c803f00461abc15d8105051900ae00f80d301e2008c15d801f00561de408282e506aa306457685ed15250446083834901a6007c07880230576034c3bc8d33185e2bc407381f5114a2a5a083c09701a6007c1068c1f01e200fc01182bb15f5025e0f481070ba6266c6098097199a334439e8cce820f251c2e9899b020e0c3c1b38734820f174c083899b04ce306460e8c1b02221da42a78a9286cf15ac2b78c4483d3034c2e9899b085e07a4667836719a107a60f48734885f117c27384c685af18f416b8408883b2fdc5488ae917e60edc3cb41ad8d16213c33181b7035a0502151c41709060d7424982a280870edc021441583ea1e221b6c5690ce509ee13d836d0165103e2ea85970fae1aea16bc2d709521102202c80916d90d3e27b834e82df11b4153816e877713ec044402f838222e41dd802f0d510c461ab831087f70edc3d94339838220d2019c03303d908b620683fb06720cd2088c1c1022101ee116807a878700740c583b086230704542426981b202320e6c269039a305c0e6831100fa174c4cd830f861e30ea1b3c5670e690c3e61c873d185907360e68c13062207341874313860a0992187c01b0f5a01f404b41e98ade15ac6694097812e30820e7c56f0625073615c831103d2266c00d87ad039e0c3c202801b0f5a352c10f853b06ce07341e143678036118c3e7810c861f251c18841cf8846099c295821f003615bc21281cf061e18cc39f41cf8a7606dc21182670a56006c3d68d79042e073c1b382ab04a6) (ReplayFast.packedGroup 6 0x4760768bd8820703b45e48ae302ce2f3a045c0d901da2f445e5802715ca07e400984ff0ed6096c12f80bb082600940158b3f0206094413381a5041e022c05981d90fbe1584049811d0b720f5c2ab408b802613fc17e82e90115040e00984ff05660a6c16f82fd0117022c10480408117104c20b808b066203fc342870f0415022e1b7851d011602d206cc569002613fc3b582530176103408140a9963a15a458c409f84360914061407f84121d1c0ca40278336003c013805509fe02ec2d0876b0826097c12d807f01520b84156813908fa0dd41fe80b480ff003c06c800f09fe1dac12d825f00fe1f4c1a681e90365009e2148027001e13fc04f416185660c0c0b0409f813e02ea0b0c2b304be058213dc27704f509a600e844c82572a842b48a9c817312941af40b180a6003c0ff82690165009e007802509fe02ec2d0876b0826097c12d812b004e02c405482af04a20ba405c85a108f6033c1ba83fc804f003c27f876b04b6097c05d8413004a1f4c1a682af0bc6033c01340b18256003c01280b1046b0abc12882e90a560bda058c12b001e141c27f876b04be096c05d84130b4202cc0ff80410c3608d405883af019e1f1c097830d0986155a095c12b009e13fc007876b04be096c09580a91a260a2c05d8025051e017c14a8b5716a10a5627f876b04a602ec206802500be1c4c5ab870b0b0a1874110cb830eda2df2095c00f09fe1dac12d825f0176104c2d0819b025601fc11080b303fe010430d823501b20acc0588251075e04bc3108395073e155a110c19b025601fc14584ff001e1dac17e87470082066c06c81f30176104c00e80211b0e0cc41aa837909aa347c20581ad084209dc1a08251119a1b9a06cc01d004236c203fc00f09fe1dac12d825f0176104c2d0805300fe02cc0ff80d9008202341c58235025e1bfc2be84c1018501fe00784ff0ed6097c05d841305fa1d1c020807f095a07ac0978d97011708841e786450aad01fe170805309fe003c05d84130c960ab40f4807f01160e1c09780c307c60cc20f4c2e1055a11f46da412b89fe003c05d876b04be096c3e9812b0516009400e819b05320a5402f802116ae07a46d880ed16bd0a8e564856d158d0a56007802509fe02ec3b5825f04b61f4c09581fd0532003c0128b950532003c01284ff01761dac12f825b0fa60b8420980ed052a2faa14ec5670ad22b2a14cc4ff001e02ec3b5825f04b61f4c095828b004a0a6414e805f885a00ac02f429d89fe1dac12980bb081a1c4c5ab870b0b0a18745aa4299801e009427f80bb0ed6097c12d87d30256094c2068299016e1c4c38585850c3a2e6214cc00f09fe02ec3b5825f04b61f4c095802503fa003c27f876b04be096c3e982530176104c20687130e161614076861d05c22fbc14ac2ad04a236d4133847d0dde04bc0db82918abe199a147c277027610c41d583af0bf102a605981ff01510a3613b864306fd0a2e00e800f004a13fc05d840d0ed6094c140cc2b184e040630e856902021ffa095c12b04ee190c2e3427b855a0942139c7cf02f62e02125c51f054605e20dfc1bf0b5907a60f48b3c8487214c3ef82ca8283088428640c98002000c0a083a50e72083c06483228323004c28f4155800605520b0c305058a0642023c19507b6058402342278d0e1c246a986e5056d083624280a484170fac2ab420189a612e4169419783e6065a0c1c7171a6234140c141ed83fe06520c7c42b019e0f04270818f065d01c634586871a3234c46a986e50e220ed41d0832f06aa0dd41a08c8b00e22aba0f5c053075e1c520f4c4ff16ad079e65e8569197507565908569163d074e0ea81d28017002c61e41d58ae215ac66f41d399b215a466b41cf96ea15a45bb41cd8bb20f7c2ab41b58c7217ba0cbc6ef19fa099c48a4125836e065c0ca825303e604920d9c011078506c600e834e825f00741d8405f825e017a09dc13b049902de20c80b6835b0074234409f875a027a0d3c01d0c55068634781b282ff13741e2417d89860e5a0b2c1cd001104962b4875e820f137411340978a5a025a021c043168503ce39387dc808722cc0218bf881cf13ec3d740d788ce126204bc6fd0421010e021835280a314b4279805105b6138c1d3839c80a3104c192839c8087010c296837b0012039a021c01d0012010c02881a1128e14ac6b586650842084412182d680a3025c5fb802b0fe232241b68c84808701440218947042200ac64386730fe20cfa021c04301ae3202021c0510056010a073c9370421014663b8c7b0fe2014206bc673191215b4643409780122fc2028c02b0ce631fc2b38c7c808732341df8c8e80570edc15e400980122d0c015800917e60024021805117fe2f7404b8bf70a5a05941dd8c0103fa2ff41538671093a073c574409787ea00fc3f8811f17f9014613c82b50416039c3d6404b824a326c2b48c96808700741fa80090a0e1fd401f8c0117ee0edc02187ad100a0f64548841d17fa0d3c2b4805117f5010e5fb83f5007e141c0798bff070219ca01fc35317f100ae0048bf911660026004802b04f2094402582ad056a094c402803f003a05f409d842100862da42028a70809700fc01585d30012012c13c825105421eb400082b5036a094c402820b003a110c14d82b30862170417d82fd043a0d640db81e70a3608142ab817f07a2)))) (q (q (ReplayFast.packedGroup 6 0x99c2f58d7d03722b1201dc0671a26005406f80710046300401d84f7069a03c42058461054e005424e8bfc80770a9c00a819b04220bbc38b846d007501c66898015033606c404582110d16198c0388413025e07ac06d8149071607cc10281ef06160e22038c0150812101c05d846108e61084278807081bf005460080150ad22ff206ac1c90be20c2204fc21b0ac6037c1234067802a147c03384f7031602ec20b80cd01fa03fc05a857d0c820f3c218809f0dfe03ac01180c3041e03b45c38a7b0b22035207fc4f70abe0dbc1e082910a4216c42dc855681fb057407f813a819b09342d2874b0199019e28f808b020613c4092801500ce056c01180ed0e6a2e1a033c01503360a940f1868b0d5e03f40998aa11886019c61540fd802a03b4011840d01fa1024203846108e6108468680708277116420b84130aed049628f81248207005428f808b0176103422c8417082602d406e81250d16040c15281330d5e2bec6e78c008267005428f819b0206078c09686ef002a1cd408e81f0825b099c12682530201049600a81030ad22bec62185471801040e00a8bfd100230fa078c4310365039627f824a819b24dc2a085c50faa0c7a053c00f03d901fe27c81d9032a08fc18a401589fe35ac00a403199aa00c467140678d16089c38940318dc63392013c56b1701005600a802589fe022200ac025002a0ae2012c031002b009400a80e50ae203bc013405f81de2e4a013c01309fe04341428b57166100960138377002b004c0128027002a017c0098067179a0fbc59c82850b0d019e02f801518461eec00984ff002a0a14396405f802a002a013c0270572009c018c015182d009e0098025004e14c4072801309fe005407784670ae20cdc5ca87190eba127469880f10df6349c15083a1170a08b419883350802115423b867f0f1e046406b402780260094013805f002a2e440538015001630f40338a99002613fc00a8c390e321c7c092868b0cee004c27f80310202094c0cb874e8063103407b80310665019e6898b4c804f004c0128027171603bc00a8027182d017e00a8c2c804f005402f8027002a1f3c03f8015014e013c5a8806716a9029e00984ff009901fe0e9801309fe2d5c5a54027802a009c02fc05f00fe1d145f2407f821a1d14635806718cd017e57880a700bd01be2b585711659017e5938b25019a2bf2015c01309fe0664166806e804f00ac00a84ff002601fc08c819b008e01bc0138251026a0b9c0f04027804e0054150805f0205009e27f8013008e01bc0158015066e066c578804d009e016432581e1049a094c12d80270166103419a833307d2116c1d984db06f207643ef402b802a13fc009807f023200ac023806f01ad04664db848a80570a8400a802b02072e3c0778c2c805700ac02fc01500bd035e1288137026a09dc02c8162809b0134168407f88ee03fc19a402b802613fc3b58253002a009c015840d136e0c8419a406f892e12bc19a405f80be035c072405f8016047461e402b866e004c27f80150ed6094c013840d066a0ccc1f483b309b60de41aa83a10056016402782bf15e1013e56a80ef159900ae00984ff081a0ccc1aa8047066a12bc3b5825b066e005409b864b02660a8412480b307ba0764319804103e607bc36086c50dca1d541a08af307f20fdc3008afa804f059c57b4015804e0054023802b056229d42438ab30fee125c0c6402b89fe004c3b5825301760094015801d081a0a02015c01509fe004c05d84170056121402e82c708160cc40438398805700ac27f80130ed6094c05d840d004a306c0808c1e805700ac0378013004a005401387cf009e017c14a84b716e22b5c08e8272805713fc00980bb0826009403780930ed6096c00a8047004e125c20b819b00fe090c02081d901660b84156813508fa00ac05a407f80de13fc00980bb0826105c3b58015008e009c00e819b00fe046400e843d0205046626a80ff1a89040e17e864d003a102c37f8119025a34d4081802080df005402384ff00261dac12d827b0166089405d8459004e125c2098417004a058404580b507a601bc1b8823c80df094c206813b04ce09240a7840b08c201bc57b8a9d02ea30fc1d288151ae20e12037c167039a060c03383a503f20e140d286f30de2084c67a86790e4e20540d1816900de14f45ea81bd028635a20a7c01d029e1fdc0c6c059047504ee206825102760a84210818d15ee2a7461f88f30dce3414281418d831a07360808c34831b059c0c180670a061b0437288f31885060e0338aa082cf040457d416189fe011c009876b04b609ec05980bb082e00940ec856100821f7c3338d9f0dfe0bfc0e6411d874a060a081c3c1013d03ce2b48c1e81b3024c49f8286808f097c1544015802a00745f18269002b237400a8047002600945f54047802a004c27f876b04a602ec206804681170804344404782022fba015c55f06de148200ac8dd09fe02240098025002a047400a8027002600940814015811603cc06c85bf002613fc3b5825b04be094c05d840d004a009c0768bcb17aa00ac3b68b3f17b60054146810b0166075c02341398ed6094c05d840d020103ce0458027002613fc3b5825f04a602ec206819b00fe0bf40b0825104ce04040768bcb151a2f545728bd106ae20541b5818d0d6215d4079408b804e004c012808b0206) (q (ReplayFast.packedGroup 6 0xd403980450742106c53a801d019a009a022c03500e6135c20d8a75003a29b44de8063109200442108461004600246038045076e20b419e40cd92ea0edc37986e50e4a0cf2064cc07010f064400440358b56106c53a879307b2018c203848f08f600d404380ad8c5a10fa022cb0f1772152463c403589f61e4c3bb841b065a123c3e283d900c6128453a847b087d002e27d8d6b003a002c00c8cb88017011420d84070812108401a86eb06820d5405683a100160e34332400b806a1be420d840908c200740058385197900d60bd8019019200d455e40c98032005464440359aa61abc01a4045808a13ec20d801d080e102425c80678b1210f420d840709f611442ce82610d7501160bd801d00ce002c00a841b080e108455e8cc5008a3222057c0af00dd023e1d7808f07e2045a05fc29f0011029624380d0810b003404281470085028e0fb81e4810b159c34586af010a060439a81e4810b159c12a8735176d020e009813880f304dc03c813080ff006415c407d8b6e11440be801d087101d627c807f062a08e40c3405b84be098c03a86a100fa0942019c03301062d42019c093006602145a28015008600640398b6f0ad2076c53880a3166e103402d4085801201d60e580748067024c019808502420022019c033014a2d1205bc41b137a018c1b7859702fe08aa019c09300121b4404181cb157e13e418a80d90c4a188c193825f0065029603980150032010c041842d03b629c2049c093168a0054021801900e6020c5b68b6f166e2d440dd809b8ad20452049c0090106004c27f876b04be024c03a86a10c861832049c009002613fc3b580bb081a094c0418b5100e60404110408380e6020c042cb4500322d1a041c009032613f4131837d049e244c089859c80fb0bb4171860d06b101d636887ad04f20ad41ac84d904a20bb401486a080e7141c3e1406f802a01b4021405782aa0392027c07d001101362118008807f109c0044031802a002c5d54027977203b46284019801600fc018802700da006404d4027801600fc01880a50a6a013429c806d003a039c25a8026809b14d413f806d003a01343f9880b009d0136073806e8063002c01f804d006201b400cc27f0032096400a819b01ce196c0ee810f0bfe04fc07081de809b10ec026403180ae01cc0368075010607d4069801d01ce09fc0184083803a09fc591407580da007457981570a72039c01340738f2a0d9402bc04d003a06e42758af2809b007454c403f80e6002c00a8337007d009e0e78571004d00d60dc8082801700d400a800b008612d40268015008601b45aa404d809a01d2028c3ad00ae0a0a026c569002a010c0fb8015008614b40b986650ff62de201ac00b009a0e0c5a484b7002a010c03686df04a600d42d58c2b0ad2309a01ac215046e01b401a81f514d205ec0ea404d8016014402684b704d9013600a804300da021400a80430ae215a405b801101260a24266804d185902de2b880150086024c36f8253063200d2049c571169901460288075802a1cd4021405180a216ac03a8015008601b4042c1f70f02099c3708b5480eb00540218569096a2d42028c051002a010c03681f70f0202143fd8267036e06e43708a7916fa05741488159076501462b4856d002a010c03681f70f02021413381b90dc22d444de806302f6106c27d80cd14ed00ee10283a90405002e01d805101261f9c1dd8171014a002a028c03b00a201d46898391013700540cd808501de183a03ac07501360296077806d15b629ec5cc85710ba1026e052809b185902960368c3c8137005418c809b15e62a641e483a50f9203e428c409b950e2b7c0dc83a501aa174203ac7cf009501ce00a88b280a30054164404b821a1efa005c06d1532002c0ed403b809600ec02883bb00da26f4039806280a326f4031805100ea01ce03987a880eb1e4c27d83d9083616ac0bd8063137a123c28389470b12189c302860904a2093c09e825d0092033c05f83c1023611142ab404b809600ec0b98074812f104c0564075802a01d429680a5078e019423c811081270dec00a819b02e60842025c03b002a024c01180971a2608a400a802300961cd407680b680970054011804b002a03b43458663176a16442084097802a00ec0498023012e01b404d8bff17fa01b44a380ed002a2eb40df8bb0813701b40644097802a024c01180df012e005402580150135037e06f80c88127024c0758507012d03ae3e785070126037e39a829d0545025e0fe81da81271f3c2838097002a03241fa803f00220054283804b17fa30045ff81bf17f613dc0c5834d0b4202ec04986ff081a1a1c210812d0c69032600a8a90812f032400a804b17ee0474600405186f600540cd80968077014401d405b84aa0402028c05b00a100ee01d80af8a5635ac4a3863d0cca0b5c0458457090e100c215818f019e000c00083c107ca041c057843e80cf13ec20d840e807700ec0088067137a106c27d8063019b11842078071054214242cf825304e200540cd82110932032600a8ae880e3094412785bb04c21aec2cb4067801a019c39a843b0255019e00880df002a13bc345867d1a4e198c57480c917ed00ee03385ab00ce344c01d8735002a01c427b81b10176008c0668267002a066c0fb8d7d01da183a038c0710ad207dc3c082670bd6310a038c1f70f02) (ReplayFast.packedGroup 6 0x44051800b181a14ac11a873d128e00d401b847b0072006c014863d02be000c0008107019d00e65888ab7195e07042c64037800a007420580d10842329455b831b195d00d64a380050016303400b873d001a006c6074025802200140058c0d0a0e304430e8aeb0fba1cac35783d4802f004c27f876b002e004c27f8005001630341298025128e02ec20680390a0e03b4074402589fe004c05d800b081a001460882530202303200bc011002613fc0318005001630346b580bb182200ac2068417082615a43b5825304be050400b80b5078200d405980250ac6155c31980370542035c230861d0b0a1cdc2fd4037800a002c606861d0ad2161439b85fc806b190c03c855f0aad0096059815f09bd005e27f80130ed6002c050808b04ee00d2008c00b002e00140088025002a13fc60680bb0ed610341298c0f0eda302c041832b18210096002802517e2002c0028025002e00c41b4827d0e6900c60028c02804b00645f980170032002c030806d068e076c14b40179a26014c00b800f001613fc2d0876b005208bc12f8025025e01f406d8073029a0e2c03c81fe804b005c00784ff0ed6097c1178763014209dc05840179a26001400b80250ec61e6a012c0291a26009409740298856104c20340258022014c1e080db00e20ebc048803b043608fc06186d7024e155c09480aa8037002c068803108ad005e057801900162fcc2148c1b001206c43c5809b183d00265e584811505001e05f8005800a09d4137800700120ef402381ab002e092400d81ff0081005e0038009000a0ef40d5850a8013001c283800504de016c00480450a76087c02c82f1002e048c01280c10aae00f41f98d4b0d310096003800900b21a4402d800504de001c00480450a76087c178801701be093c005831300b6001413780070012011429d821f05e2005c2be81ad08e60f0405a85cf0fea051404b8086802f01643ed80bd078200f4120807b0d31001e002827500b6032400b804f0012011429d821f000e0334061824101e6031c1ad8d970aae06a43018646800f14ac6b580170012087c027800b000a09bc02d810b09ee039c0038231000618fc0d684710d26093c1328305010e037409d8036802f00141378275002e0dcc1274017804a001413a826f04be02cc10c818700b61d34131807503a2237427f80bb014e03aa002c05b0846094412685a5077200240028001002e096c01480f105fa35e406c821d017206bc0c481850112025404c80f389ba135424881ac81e3108c004860d069602ca063c0c3018e014c34c40eb8132135468f81ac813313fc00980bb082e02641d98116819b03341eb40e998aa1db462940e79a960022072c0ed18b903860798c1a81bf15f418081ac81b30ab46bb405b8f5a09e415a805b0089026600e809881ab183405340d3980e1ddc60840cd803a1ea40d340c98afa057a05fc0bf0f35001e02284230a76087c00382750796133c01e8086817f006421440b7876e1bac37c8a2102d502b6161830681431a24218865c813f152430f409d83f60c5a049c00b181a023e5a2802706da304203ac1cb00e9021e022846280fb0044047407985f60a3201fc2fb007d01ce008834c80e300440f54067806609b2031c30b06060824246404d899213141d140498016303200dc0050036095c03c816309a20542022c01b001100fe17c82e705d500e60058c0d09fe020c6b58bc0806b004c0c584ff04be02ec059841703b2065411f87430cce02d434484bd08f611f41ca85568063100c0c74027801630345a28027023e03b4018850718a900c6052879a804f002c6068b45023e2efc4a38d6b08ae1fbc16b400b806a106c01c8261080e002c2f384fb07b2009c3d6858907da18ba013c035032205ec0e18027083610242d5803904c216d4203800b0bce1e4c27d801d0d76081c2cb8589033e11440388301077600c4111864b0d961e9c04f8093008613ec022832d0f8a1d0401f4045868a0fc401fc03f008a03ec3cc879d013a1d9a022c7b10f4a07dc32c403f81ee03d43de8771013a1f82018c0350836102420384b902f6002c2f3801d0eb60284248816d0d9d009e01380308073106c20484fb0b3e14241274035806a064420d8409080e002c2f383d9003a1eb4004821701d20eec3d4403182f616ac52f819114fe002c1ec80310f5a2a2c0828a82806305ec54080191505009e0c8801d004e099c01c803f008a01240188ba88093106c203842109f60d845de8019178d011600e8bb900322f0a01fc191009900e61338251049a064405f8034804f106c20484070972064400585e707b2007401380350f5a002437e8217087a03a42e7852d014100d620d8409080e12e428f84fb003a00d421e84db09c6173c1968089028900d60c8817b09f600e42ea80b6804f0eec0c8817b004e070c30f841b0812101c25c85ab001613ec00e8035087a102420384b90bce081c03885090526165c124807d1076208c41e85910bd22eac0ed8bb6806b16ac26d8048804f106c20484070972002c2f384fb07b200743d680668017106c00e8027001600d403184070b56064425c803f0f5210f41118048806b199416e846f00161e4c27d841b07b2018c2038191071a11e41c98009015a0cb2005c00b1822009e005841b14ea00d4013835504d600243cd4027806a135c0648035010e))) (q (q (ReplayFast.packedGroup 5 0x2c000800702ca13fc02d827500ce1c1c00680170042008e0008015187630dc54c8b9118722bcc03483570e66032c0fc867b0cea00b407a806a80430004003836709de1ba400e801f01de1e3c479401f8002017c61b401d800214cc54c401b85b2071c0e2801f00260bcc05680c506e5006600f804d007e058a00bc00102ca072c27c801307b6142c02086d100b61c1c00180750411005615c8001182d002642e800880230004025400f89fe003413a82fd05f2352c007821d035e18a404a80d9001e0234256808110910036368833b04be0352001c00f09f2072c1ed86d10006029a005c23302c900260008c08800f00041c140058002006403f8c16800709d400081650dea087407840018016001c0088009000201bc0018177001a1fd4002817303ba1f645e34005800e0014008800302120392006c017002a000c0038673000a004400681091975001e0088001001201bc00580e0800b0014003400d80222f12002c00303f600140f980170022002400a800100de002c0068673068e02a40148763029602d4071838a801b1fd40088c14800b004400480030002001400e800b00420aec0064017800200ca00ac02f00230064004c0050016303400484f71ad630442b48003003a00c400a8c07002207dc0848bb8802b05cc0044011800a00040494009800a300c0048011000a000400e800b181a15a4608819d180e009c6024011803a00140088c9d194a002c606856700110046002800302ee00040088c9f194601242b387130e120c4455a808f180e01440424011800607dc0028001168a1cd400886eb016e301c00a848302f20d742108343076a129c3c14015800a002c13e401180061abc331872080131cd4001c00100860054002800b09fe303400185690f3d000e0008043002a00140018c07168a00743398c04800700040218005001613fc00a80571822020c60640018012000c000801517e500260048003085100260058001000600443e78009001b01b405481db14cd002600087cf001601b4106800303f6306c004800d03ce0422006c1fb000201b400186e3183d000e00c8001802e0044002800b181a000463b80a30006001400b800118ee0044586800b181a0e940068c11013a09545db400d80220014000801718ee028c0058c0d001a328c2b38109176d00364a38011000a000458683a506f6005c63b80a30016081c6b5801b01a20294011800d0652118404f81c31049000600b8001000a2fc2001cc07036a034a000c005001630340008c0701a601942b4861d07421c0a000c0050022028c0058c0d002e0dec0128023000205bc6084001802e0dec0128023000a) (ReplayFast.packedGroup 2 0x402d8db90341001e000816500260bc400680111a12001c277801d003e1ba4479805b00ce1e3c077802280230054006820f05e900360008165001a004c1788010801b00040b284ff002e0b640e281c704ea00340598019005626cc008800102ca004c6ba84ff0036017409a8119097212ec1d140178002)) (q (ReplayFast.packedGroup 1 0x340b2850b00ee1d3a008c001000e0154025400b8002002a003c00102ca08cc000800d02ca004c27f80070396054c5b286f4800f0004025800d000e) (ReplayFast.packedGroup 0 0xa002400081650e0e00040b28011000e002c001800f0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25033 : (runProg 6 (evenMask 217) (s25033,get4 s25033 0) p25033).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h11 h50 h51 h53 h54 h74 h75 h85 h89 h98 h115 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s25033 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z5262,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1138,Z6322,Z1138,Z1138⟩,⟨(R Z2104 u33 33),(R (R Z7319 u11 11) u75 75),(R Z2104 u33 33),(R Z2104 u33 33)⟩,(R Z3131 u53 53)⟩,⟨⟨Z288,Z5478,Z288,Z288⟩,⟨(R u32 Z1420 32),(R Z6751 u74 74),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2336,(R Z7504 u85 85),Z2336,Z2336⟩,Z3384⟩,⟨⟨Z472,Z5746,Z472,Z472⟩,⟨(R u96 Z1647 96),Z6951,(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z2628,Z3719⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R Z6040 u11 11) u75 75),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1893 u5 5) u33 33),Z7171,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,(R Z2968 u50 50),Z4799⟩⟩,⟨⟨⟨(R Z139 u75 75),Z5313,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R u119 Z1194 119),(R Z6404 u85 85),(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z2189,(R (R Z7362 u11 11) u75 75),Z2189,Z2189⟩,(R u54 Z3166 54)⟩,⟨⟨Z320,Z5506,Z320,Z320⟩,⟨Z1466,(R (R Z6778 u11 11) u75 75),Z1466,Z1466⟩,⟨(R u112 Z2376 112),(R Z7575 u85 85),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3460⟩,⟨⟨(R u9 Z631 9),Z5785,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u98 Z1753 98),Z7008,(R u98 Z1753 98),(R u98 Z1753 98)⟩,(R Z2675 u115 115),Z3794⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z6114,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1924,(R Z7196 u74 74),Z1924,Z1924⟩,Z2998,Z4926⟩⟩,⟨⟨⟨Z185,Z5371,Z185,Z185⟩,⟨(R u96 Z1244 96),Z6600,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2249 48),(R (R Z7386 u11 11) u75 75),(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u119 Z3254 119)⟩,⟨⟨Z349,Z5603,Z349,Z349⟩,⟨(R u32 Z1535 32),Z6861,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2432 112),(R Z7672 u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3519⟩,⟨⟨Z679,Z5849,Z679,Z679⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z7053 u11 11) u75 75),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R u119 Z2815 119),Z3858⟩,⟨⟨Z1005,(R Z6208 u74 74),Z1005,Z1005⟩,⟨(R u119 Z2013 119),(R Z7226 u74 74),(R u119 Z2013 119),(R u119 Z2013 119)⟩,(R (R Z3047 u115 115) u121 121),Z5071⟩⟩,⟨⟨⟨Z247,Z5414,Z247,Z247⟩,⟨(R u89 Z1340 89),(R (R Z6715 u11 11) u75 75),(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2295,(R Z7433 u85 85),Z2295,Z2295⟩,Z3326⟩,⟨⟨Z391,Z5694,Z391,Z391⟩,⟨(R u96 Z1601 96),(R Z6911 u74 74),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2480 112),Z7817,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3620⟩,⟨⟨Z774,Z5950,Z774,Z774⟩,⟨(R u98 Z1846 98),(R Z7083 u85 85),(R u98 Z1846 98),(R u98 Z1846 98)⟩,(R u119 Z2873 119),Z3881⟩,⟨⟨Z1038,(R (R Z6264 u11 11) u75 75),Z1038,Z1038⟩,⟨(R u112 Z2058 112),(R (R (R Z7295 u11 11) u75 75) u85 85),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3101,Z5165⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5266,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1145 u85 85) u118 118),Z6340,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R Z7325 u11 11) u75 75),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,Z3141⟩,⟨⟨Z292,Z5486,Z292,Z292⟩,⟨(R u32 Z1431 32),(R Z6758 u74 74),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2341,(R Z7511 u85 85),Z2341,Z2341⟩,Z3397⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z5750,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R u96 Z1651 96),Z6957,(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z2648,Z3759⟩,⟨⟨Z924,Z6052,Z924,Z924⟩,⟨Z1899,(R (R (R Z7175 u11 11) u74 74) u75 75),Z1899,Z1899⟩,Z2985,Z4848⟩⟩,⟨⟨⟨Z160,Z5323,Z160,Z160⟩,⟨(R u32 Z1209 32),Z6440,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2217,(R (R Z7368 u11 11) u75 75),Z2217,Z2217⟩,(R Z3205 u118 118)⟩,⟨⟨Z330,Z5547,Z330,Z330⟩,⟨(R u89 Z1498 89),Z6787,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u112 Z2386 112),Z7609,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3489⟩,⟨⟨Z648,Z5807,Z648,Z648⟩,⟨(R u98 Z1757 98),Z7025,(R u98 Z1757 98),(R u98 Z1757 98)⟩,(R Z2679 u115 115),Z3813⟩,⟨⟨Z968,Z6148,Z968,Z968⟩,⟨Z1954,(R Z7202 u74 74),Z1954,Z1954⟩,Z3006,Z4962⟩⟩,⟨⟨⟨Z189,Z5377,Z189,Z189⟩,⟨(R u89 Z1281 89),Z6628,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2260 48),(R (R Z7397 u11 11) u75 75),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3264⟩,⟨⟨Z353,Z5648,Z353,Z353⟩,⟨(R u96 Z1549 96),Z6882,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2436 112),(R Z7686 u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3525⟩,⟨⟨Z705,Z5859,Z705,Z705⟩,⟨Z1800,(R (R Z7059 u11 11) u75 75),Z1800,Z1800⟩,(R u119 Z2822 119),Z3862⟩,⟨⟨Z1018,(R Z6232 u74 74),Z1018,Z1018⟩,⟨(R u119 Z2020 119),(R (R Z7235 u74 74) u85 85),(R u119 Z2020 119),(R u119 Z2020 119)⟩,Z3052,Z5104⟩⟩,⟨⟨⟨Z267,Z5427,Z267,Z267⟩,⟨Z1369,Z6722,Z1369,Z1369⟩,⟨Z2313,Z7472,Z2313,Z2313⟩,Z3335⟩,⟨⟨Z404,Z5706,Z404,Z404⟩,⟨(R u96 Z1605 96),(R (R Z6918 u11 11) u75 75),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2484 112),Z7831,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3649⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z5964 u74 74),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1851,(R Z7109 u85 85),Z1851,Z1851⟩,(R u49 Z2898 49),Z4751⟩,⟨⟨Z1044,(R (R Z6272 u11 11) u75 75),Z1044,Z1044⟩,⟨(R u112 Z2067 112),(R (R Z7301 u11 11) u75 75),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3106,Z5184⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z5304,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1151,(R Z6356 u85 85),Z1151,Z1151⟩,⟨(R Z2162 u34 34),(R (R Z7331 u11 11) u75 75),(R Z2162 u34 34),(R Z2162 u34 34)⟩,(R Z3152 u121 121)⟩,⟨⟨Z296,Z5497,Z296,Z296⟩,⟨(R u96 Z1445 96),(R (R Z6765 u11 11) u75 75),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2345,Z7546,Z2345,Z2345⟩,Z3434⟩,⟨⟨Z618,Z5759,Z618,Z618⟩,⟨(R u96 Z1655 96),Z6969,(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R (R Z2652 u50 50) u51 51),Z3764⟩,⟨⟨(R Z930 u81 81),Z6076,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1907,(R (R (R Z7181 u11 11) u74 74) u75 75),Z1907,Z1907⟩,Z2989,Z4899⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5337,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1221 32),(R Z6468 u85 85),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2227,(R (R Z7374 u11 11) u75 75),Z2227,Z2227⟩,(R Z3210 u118 118)⟩,⟨⟨Z336,Z5573,Z336,Z336⟩,⟨(R u89 Z1511 89),Z6799,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u48 Z2405 48),Z7630,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3498⟩,⟨⟨(R Z665 u73 73),Z5813,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u98 (R Z1761 u97 97) 98),(R (R (R Z7037 u11 11) u74 74) u75 75),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,(R u54 Z2748 54),Z3830⟩,⟨⟨(R (R Z985 u81 81) u115 115),(R (R (R Z6170 u11 11) u74 74) u75 75),(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨(R u98 Z1968 98),(R Z7209 u74 74),(R u98 Z1968 98),(R u98 Z1968 98)⟩,(R Z3021 u51 51),Z5029⟩⟩,⟨⟨⟨Z193,Z5403,Z193,Z193⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z6652,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2274 112),Z7414,(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z377,Z5668,Z377,Z377⟩,⟨(R u96 Z1559 96),Z6887,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2472 112),Z7780,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3572⟩,⟨⟨(R Z723 u74 74),Z5864,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R (R Z1815 u97 97) u115 115),(R (R Z7065 u11 11) u75 75),(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,(R u119 (R Z2834 u115 115) 119),Z3868⟩,⟨⟨Z1023,(R (R Z6240 u11 11) u75 75),Z1023,Z1023⟩,⟨Z2025,(R Z7271 u74 74),Z2025,Z2025⟩,Z3077,Z5140⟩⟩,⟨⟨⟨Z276,Z5453,Z276,Z276⟩,⟨(R u89 Z1390 89),(R Z6736 u85 85),(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2327,Z7478,Z2327,Z2327⟩,Z3351⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z5721,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u32 Z1628 32),(R (R Z6924 u11 11) u75 75),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u113 Z2507 113),Z3661⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5980,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u98 Z1857 98),Z7149,(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R u49 Z2910 49),Z4761⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R Z6290 u11 11) u75 75),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u112 Z2074 112),(R (R Z7307 u11 11) u75 75),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3112,Z5189⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z5308,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u119 Z1181 119),Z6396,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z2168,(R (R (R Z7337 u11 11) u75 75) u85 85),Z2168,Z2168⟩,(R Z3157 u121 121)⟩,⟨⟨Z300,Z5502,Z300,Z300⟩,⟨(R u96 Z1452 96),(R (R Z6772 u11 11) u75 75),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2360 48),Z7565,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3451⟩,⟨⟨(R u9 Z624 9),Z5779,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u98 Z1749 98),(R Z6979 u85 85),(R u98 Z1749 98),(R u98 Z1749 98)⟩,Z2671,Z3771⟩,⟨⟨(R Z934 u81 81),Z6100,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1919 u97 97),(R (R (R Z7187 u11 11) u74 74) u75 75),(R Z1919 u97 97),(R Z1919 u97 97)⟩,(R Z2994 u121 121),Z4904⟩⟩,⟨⟨⟨Z176,Z5360,Z176,Z176⟩,⟨(R u96 Z1236 96),(R Z6492 u85 85),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2238 u75 75),(R (R Z7380 u11 11) u75 75),(R Z2238 u75 75),(R Z2238 u75 75)⟩,(R Z3235 u55 55)⟩,⟨⟨Z344,Z5583,Z344,Z344⟩,⟨(R u32 Z1531 32),(R Z6823 u85 85),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2428 112),(R Z7659 u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3510⟩,⟨⟨(R Z670 u73 73),Z5832,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1770,(R Z7046 u74 74),Z1770,Z1770⟩,(R u54 (R (R Z2755 u50 50) u53 53) 54),Z3847⟩,⟨⟨Z992,(R Z6184 u74 74),Z992,Z992⟩,⟨Z2004,(R Z7218 u74 74),Z2004,Z2004⟩,Z3032,Z5062⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5409,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1333,Z6704,Z1333,Z1333⟩,⟨(R u112 Z2281 112),(R Z7427 u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z382,Z5679,Z382,Z382⟩,⟨(R u32 Z1581 32),Z6900,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2476 112),Z7802,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3616⟩,⟨⟨(R Z747 u11 11),Z5869,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1837,(R Z7070 u85 85),Z1837,Z1837⟩,(R u119 (R Z2839 u115 115) 119),Z3874⟩,⟨⟨Z1028,(R (R (R Z6248 u11 11) u75 75) u85 85),Z1028,Z1028⟩,⟨(R u48 Z2045 48),(R Z7291 u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3087,Z5145⟩⟩,⟨⟨⟨Z283,Z5473,Z283,Z283⟩,⟨(R u89 Z1401 89),Z6747,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2332,Z7492,Z2332,Z2332⟩,Z3372⟩,⟨⟨(R u9 Z465 9),Z5738,(R u9 Z465 9),(R u9 Z465 9)⟩,⟨(R u96 Z1643 96),(R (R Z6930 u11 11) u75 75),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u113 Z2552 113),Z3670⟩,⟨⟨Z894,Z6028,Z894,Z894⟩,⟨Z1869,Z7160,Z1869,Z1869⟩,Z2958,Z4779⟩,⟨⟨(R u54 Z1105 54),(R Z6304 u85 85),(R u54 Z1105 54),(R u54 Z1105 54)⟩,⟨Z2086,(R (R Z7313 u11 11) u75 75),Z2086,Z2086⟩,Z3121,Z5214⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5263,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1142 u85 85),Z6323,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2110,(R (R (R Z7320 u11 11) u75 75) u85 85),Z2110,Z2110⟩,Z3133⟩,⟨⟨Z289,Z5479,Z289,Z289⟩,⟨(R u32 Z1425 32),(R (R Z6752 u74 74) u85 85),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2338,(R Z7505 u85 85),Z2338,Z2338⟩,Z3385⟩,⟨⟨(R Z588 u11 11),Z5747,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1648 96),Z6952,(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2645,Z3724⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z6044,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z7172,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R Z2970 u50 50),Z4805⟩⟩,⟨⟨⟨Z141,Z5315,Z141,Z141⟩,⟨(R Z1195 u85 85),Z6420,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2200,(R (R Z7363 u11 11) u75 75),Z2200,Z2200⟩,(R u54 Z3167 54)⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z5507,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1476,(R Z6781 u85 85),Z1476,Z1476⟩,⟨(R u112 Z2377 112),(R Z7576 u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3464⟩,⟨⟨Z634,Z5787,Z634,Z634⟩,⟨(R u98 Z1754 98),Z7016,(R u98 Z1754 98),(R u98 Z1754 98)⟩,(R Z2676 u115 115),Z3799⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z6116,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u54 Z1927 54),(R Z7199 u74 74),(R u54 Z1927 54),(R u54 Z1927 54)⟩,Z2999,Z4932⟩⟩,⟨⟨⟨Z186,Z5372,Z186,Z186⟩,⟨(R u96 Z1245 96),Z6604,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2254 48),(R (R Z7387 u11 11) u75 75),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u119 Z3255 119)⟩,⟨⟨Z350,Z5608,Z350,Z350⟩,⟨(R u96 Z1546 96),Z6866,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2433 112),(R Z7676 u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3521⟩,⟨⟨Z688,Z5852,Z688,Z688⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z7054 u11 11) u75 75),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R u119 Z2816 119),Z3859⟩,⟨⟨Z1015,(R Z6212 u74 74),Z1015,Z1015⟩,⟨(R u119 Z2015 119),(R (R Z7229 u74 74) u85 85),(R u119 Z2015 119),(R u119 Z2015 119)⟩,(R Z3048 u121 121),Z5072⟩⟩,⟨⟨⟨Z261,Z5415,Z261,Z261⟩,⟨(R u89 Z1342 89),Z6716,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2305,Z7455,Z2305,Z2305⟩,Z3328⟩,⟨⟨Z392,Z5702,Z392,Z392⟩,⟨(R u96 Z1602 96),(R Z6914 u74 74),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2481 112),Z7820,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3642⟩,⟨⟨(R Z775 u75 75),Z5951,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u98 Z1847 98),Z7088,(R u98 Z1847 98),(R u98 Z1847 98)⟩,(R u119 Z2876 119),Z3885⟩,⟨⟨Z1039,(R (R Z6266 u11 11) u75 75),Z1039,Z1039⟩,⟨(R u112 Z2061 112),(R (R Z7298 u11 11) u75 75),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3103,Z5167⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5267,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1146 u85 85) u118 118),Z6344,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R Z7326 u11 11) u75 75),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,Z3146⟩,⟨⟨Z293,Z5494,Z293,Z293⟩,⟨(R u32 Z1432 32),(R Z6762 u74 74),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2342,Z7533,Z2342,Z2342⟩,Z3399⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z5751,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u96 Z1652 96),Z6958,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R (R Z2649 u50 50) u51 51),Z3760⟩,⟨⟨Z926,(R Z6056 u85 85),Z926,Z926⟩,⟨Z1901,(R (R (R (R Z7176 u11 11) u74 74) u75 75) u85 85),Z1901,Z1901⟩,Z2986,Z4854⟩⟩,⟨⟨⟨Z161,Z5330,Z161,Z161⟩,⟨(R u32 Z1215 32),Z6444,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2218,(R (R Z7369 u11 11) u75 75),Z2218,Z2218⟩,(R Z3206 u118 118)⟩,⟨⟨Z332,Z5548,Z332,Z332⟩,⟨(R u89 Z1499 89),Z6790,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2387 112),Z7610,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3491⟩,⟨⟨Z654,Z5809,Z654,Z654⟩,⟨(R u98 Z1758 98),Z7034,(R u98 Z1758 98),(R u98 Z1758 98)⟩,(R u119 (R u113 Z2718 113) 119),Z3817⟩,⟨⟨Z970,Z6160,Z970,Z970⟩,⟨(R u98 Z1955 98),(R (R Z7203 u74 74) u85 85),(R u98 Z1955 98),(R u98 Z1955 98)⟩,Z3009,Z5001⟩⟩,⟨⟨⟨Z190,Z5381,Z190,Z190⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z6632,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u48 Z2261 48),Z7402,(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z354,Z5649,Z354,Z354⟩,⟨(R u96 Z1556 96),Z6883,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2437 112),(R Z7687 u85 85),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3528⟩,⟨⟨Z706,Z5860,Z706,Z706⟩,⟨Z1809,(R (R Z7060 u11 11) u75 75),Z1809,Z1809⟩,(R u119 Z2823 119),Z3863⟩,⟨⟨Z1019,(R (R Z6234 u11 11) u75 75),Z1019,Z1019⟩,⟨Z2021,(R (R Z7237 u74 74) u85 85),Z2021,Z2021⟩,Z3054,Z5107⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5429,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R (R Z1381 u11 11) u25 25),Z6729,(R (R Z1381 u11 11) u25 25),(R (R Z1381 u11 11) u25 25)⟩,⟨Z2314,Z7473,Z2314,Z2314⟩,Z3337⟩,⟨⟨Z405,Z5707,Z405,Z405⟩,⟨(R u96 Z1606 96),(R (R Z6919 u11 11) u75 75),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2485 112),Z7832,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3651⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z5966 u11 11) u75 75),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1852,(R Z7111 u85 85),Z1852,Z1852⟩,(R u49 Z2901 49),Z4754⟩,⟨⟨(R (R Z1064 u17 17) u53 53),(R (R Z6282 u11 11) u75 75),(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R u112 Z2070 112),(R (R Z7304 u11 11) u75 75),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3108,Z5185⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z5305,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1159,Z6368,Z1159,Z1159⟩,⟨(R u98 Z2164 98),(R (R (R Z7334 u11 11) u75 75) u85 85),(R u98 Z2164 98),(R u98 Z2164 98)⟩,(R Z3153 u121 121)⟩,⟨⟨Z297,Z5498,Z297,Z297⟩,⟨(R u96 Z1446 96),(R (R (R Z6767 u11 11) u75 75) u85 85),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2346,Z7549,Z2346,Z2346⟩,Z3436⟩,⟨⟨(R u9 Z619 9),Z5760,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1656 96),(R Z6974 u85 85),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z2666,Z3765⟩,⟨⟨(R Z931 u81 81),Z6080,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1911,(R (R (R Z7182 u11 11) u74 74) u75 75),Z1911,Z1911⟩,Z2991,Z4900⟩⟩,⟨⟨⟨Z173,Z5339,Z173,Z173⟩,⟨(R u96 Z1229 96),(R Z6472 u85 85),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2229,(R (R Z7375 u11 11) u75 75),Z2229,Z2229⟩,Z3211⟩,⟨⟨Z341,Z5574,Z341,Z341⟩,⟨(R Z1516 u85 85),Z6803,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2408 48),Z7631,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3500⟩,⟨⟨(R Z666 u73 73),Z5814,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u98 (R Z1762 u97 97) 98),(R Z7038 u74 74),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,(R u54 Z2749 54),Z3831⟩,⟨⟨(R (R Z986 u81 81) u115 115),(R (R (R Z6172 u11 11) u74 74) u75 75),(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨(R Z1974 u118 118),(R Z7212 u74 74),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R Z3023 u51 51),Z5053⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5404,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1307,Z6664,Z1307,Z1307⟩,⟨(R u112 Z2275 112),Z7417,(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z378,Z5669,Z378,Z378⟩,⟨(R u32 Z1577 32),(R Z6889 u85 85),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2473 112),Z7794,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3613⟩,⟨⟨Z738,Z5865,Z738,Z738⟩,⟨(R (R Z1817 u97 97) u115 115),(R (R Z7066 u11 11) u75 75),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,(R u119 (R Z2835 u115 115) 119),Z3869⟩,⟨⟨Z1024,(R (R Z6242 u11 11) u75 75),Z1024,Z1024⟩,⟨Z2030,(R Z7272 u74 74),Z2030,Z2030⟩,Z3078,Z5142⟩⟩,⟨⟨⟨Z277,Z5455,Z277,Z277⟩,⟨Z1395,Z6741,Z1395,Z1395⟩,⟨Z2328,Z7487,Z2328,Z2328⟩,Z3352⟩,⟨⟨(R (R (R u9 Z429 9) u11 11) u25 25),Z5723,(R (R (R u9 Z429 9) u11 11) u25 25),(R (R (R u9 Z429 9) u11 11) u25 25)⟩,⟨(R u32 Z1629 32),(R (R Z6925 u11 11) u75 75),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121),Z3663⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6008,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u98 Z1858 98),Z7152,(R u98 Z1858 98),(R u98 Z1858 98)⟩,Z2946,Z4763⟩,⟨⟨Z1095,(R (R Z6292 u11 11) u75 75),Z1095,Z1095⟩,⟨(R u112 Z2076 112),(R (R (R Z7308 u11 11) u75 75) u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3115,Z5192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z5309,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u119 Z1184 119),Z6398,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u98 Z2170 98),(R (R (R Z7340 u11 11) u75 75) u85 85),(R u98 Z2170 98),(R u98 Z2170 98)⟩,Z3158⟩,⟨⟨Z308,Z5503,Z308,Z308⟩,⟨(R u96 Z1456 96),(R (R Z6773 u11 11) u75 75),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2361 48),Z7566,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3452⟩,⟨⟨(R u9 Z625 9),Z5781,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u98 Z1750 98),(R Z6980 u85 85),(R u98 Z1750 98),(R u98 Z1750 98)⟩,Z2672,Z3773⟩,⟨⟨Z936,(R Z6104 u74 74),Z936,Z936⟩,⟨(R Z1920 u97 97),(R Z7188 u74 74),(R Z1920 u97 97),(R Z1920 u97 97)⟩,(R Z2995 u121 121),Z4910⟩⟩,⟨⟨⟨Z177,Z5361,Z177,Z177⟩,⟨(R u96 Z1238 96),Z6580,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2239 u75 75),(R (R Z7381 u11 11) u75 75),(R Z2239 u75 75),(R Z2239 u75 75)⟩,(R Z3236 u55 55)⟩,⟨⟨Z345,Z5585,Z345,Z345⟩,⟨(R u32 Z1532 32),(R Z6827 u85 85),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2429 112),(R Z7664 u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3512⟩,⟨⟨Z676,Z5834,Z676,Z676⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z7047 u74 74),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,(R u54 (R (R Z2756 u50 50) u53 53) 54),Z3852⟩,⟨⟨Z993,(R (R Z6188 u74 74) u85 85),Z993,Z993⟩,⟨(R u119 Z2006 119),(R Z7219 u74 74),(R u119 Z2006 119),(R u119 Z2006 119)⟩,Z3035,Z5065⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5410,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u89 Z1335 89),Z6708,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u112 Z2285 112),(R Z7428 u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3318⟩,⟨⟨Z383,Z5682,Z383,Z383⟩,⟨(R u32 Z1582 32),(R (R (R Z6901 u11 11) u74 74) u75 75),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2477 112),Z7806,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3617⟩,⟨⟨Z748,Z5870,Z748,Z748⟩,⟨Z1843,Z7075,Z1843,Z1843⟩,Z2840,Z3875⟩,⟨⟨Z1031,(R (R Z6258 u11 11) u75 75),Z1031,Z1031⟩,⟨(R u48 Z2047 48),(R Z7292 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3092,Z5146⟩⟩,⟨⟨⟨Z284,Z5475,Z284,Z284⟩,⟨Z1404,(R (R (R Z6748 u11 11) u74 74) u75 75),Z1404,Z1404⟩,⟨Z2333,Z7493,Z2333,Z2333⟩,Z3375⟩,⟨⟨(R u9 Z466 9),Z5743,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨(R u96 Z1644 96),(R (R Z6931 u11 11) u75 75),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u113 (R u98 Z2556 98) 113),Z3703⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z6032,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1871,Z7161,Z1871,Z1871⟩,Z2959,Z4784⟩,⟨⟨(R u54 Z1114 54),Z6316,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R u9 Z2090 9),(R (R Z7314 u11 11) u75 75),(R u9 Z2090 9),(R u9 Z2090 9)⟩,(R Z3126 u53 53),Z5216⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z5264,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1143 u85 85) u118 118),Z6324,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R Z7323 u11 11) u75 75),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3134⟩,⟨⟨Z290,Z5480,Z290,Z290⟩,⟨(R u32 Z1426 32),(R Z6755 u74 74),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2339,(R Z7509 u85 85),Z2339,Z2339⟩,Z3394⟩,⟨⟨(R Z590 u11 11),Z5748,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1649 96),Z6953,(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2646,Z3756⟩,⟨⟨Z920,Z6046,Z920,Z920⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z7173 u11 11) u74 74) u75 75),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R Z2971 u50 50),Z4807⟩⟩,⟨⟨⟨Z158,Z5318,Z158,Z158⟩,⟨Z1201,Z6424,Z1201,Z1201⟩,⟨Z2203,(R (R Z7364 u11 11) u75 75),Z2203,Z2203⟩,Z3181⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z5508,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1482,Z6784,Z1482,Z1482⟩,⟨(R u112 Z2378 112),Z7603,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3465⟩,⟨⟨(R u9 Z637 9),Z5788,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u98 Z1755 98),Z7019,(R u98 Z1755 98),(R u98 Z1755 98)⟩,(R Z2677 u115 115),Z3800⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z6120,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u54 Z1934 54),(R Z7200 u74 74),(R u54 Z1934 54),(R u54 Z1934 54)⟩,Z3000,Z4959⟩⟩,⟨⟨⟨Z187,Z5373,Z187,Z187⟩,⟨(R u96 Z1247 96),Z6620,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2255 48),(R (R Z7395 u11 11) u75 75),(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R u119 Z3257 119)⟩,⟨⟨Z351,Z5624,Z351,Z351⟩,⟨(R u96 Z1547 96),Z6871,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2434 112),(R Z7677 u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3522⟩,⟨⟨Z695,Z5853,Z695,Z695⟩,⟨Z1796,(R (R Z7055 u11 11) u75 75),Z1796,Z1796⟩,(R u119 Z2817 119),Z3860⟩,⟨⟨Z1016,(R Z6224 u74 74),Z1016,Z1016⟩,⟨(R u119 Z2017 119),(R (R Z7230 u74 74) u85 85),(R u119 Z2017 119),(R u119 Z2017 119)⟩,(R (R Z3049 u115 115) u121 121),Z5098⟩⟩,⟨⟨⟨Z262,Z5416,Z262,Z262⟩,⟨(R Z1359 u74 74),Z6717,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2311,Z7468,Z2311,Z2311⟩,Z3331⟩,⟨⟨Z401,Z5703,Z401,Z401⟩,⟨(R u96 Z1603 96),(R Z6916 u74 74),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2482 112),Z7822,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3644⟩,⟨⟨Z777,Z5956,Z777,Z777⟩,⟨(R u98 Z1848 98),Z7089,(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R Z2892 u118 118),Z3886⟩,⟨⟨Z1040,(R (R Z6268 u11 11) u75 75),Z1040,Z1040⟩,⟨(R u112 Z2064 112),(R (R Z7299 u11 11) u75 75),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3104,Z5178⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z5287,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z1147 u118 118),Z6348,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2136,(R (R Z7329 u11 11) u75 75),Z2136,Z2136⟩,Z3147⟩,⟨⟨Z294,Z5495,Z294,Z294⟩,⟨(R u96 Z1440 96),(R Z6763 u74 74),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2343,Z7544,Z2343,Z2343⟩,Z3401⟩,⟨⟨(R Z616 u75 75),Z5757,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1653 96),(R Z6959 u85 85),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R (R Z2650 u50 50) u51 51),Z3762⟩,⟨⟨Z927,Z6068,Z927,Z927⟩,⟨Z1905,(R (R (R Z7179 u11 11) u74 74) u75 75),Z1905,Z1905⟩,Z2987,Z4874⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z5334,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u32 Z1218 32),Z6448,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2223,(R (R Z7370 u11 11) u75 75),Z2223,Z2223⟩,Z3207⟩,⟨⟨Z333,Z5550,Z333,Z333⟩,⟨(R u89 Z1504 89),Z6792,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u112 Z2389 112),Z7611,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3495⟩,⟨⟨Z660,Z5811,Z660,Z660⟩,⟨(R u98 (R Z1759 u97 97) 98),Z7035,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,(R u119 (R u113 Z2719 113) 119),Z3823⟩,⟨⟨Z979,Z6164,Z979,Z979⟩,⟨(R u98 Z1957 98),(R Z7206 u74 74),(R u98 Z1957 98),(R u98 Z1957 98)⟩,Z3018,Z5007⟩⟩,⟨⟨⟨Z191,Z5388,Z191,Z191⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z6644,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2269 112),Z7404,(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z372,Z5652,Z372,Z372⟩,⟨(R u96 Z1557 96),(R Z6884 u74 74),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2458 48),Z7769,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3564⟩,⟨⟨(R Z720 u74 74),Z5862,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R Z7061 u11 11) u75 75),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,(R u119 Z2829 119),Z3864⟩,⟨⟨Z1021,(R (R Z6236 u11 11) u75 75),Z1021,Z1021⟩,⟨(R u119 Z2022 119),(R Z7258 u74 74),(R u119 Z2022 119),(R u119 Z2022 119)⟩,Z3074,Z5127⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5441,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R (R Z1383 u11 11) u25 25),(R Z6731 u74 74),(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,⟨Z2315,Z7476,Z2315,Z2315⟩,Z3339⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z5712,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u96 Z1607 96),(R (R (R Z6920 u11 11) u75 75) u85 85),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2487 112),Z7840,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3656⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z5968 u11 11) u75 75),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1854,(R Z7112 u85 85),Z1854,Z1854⟩,(R u49 Z2904 49),Z4757⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R Z6284 u11 11) u75 75),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R u112 Z2071 112),(R (R Z7305 u11 11) u75 75),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3109,Z5186⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z5306,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1160,Z6376,Z1160,Z1160⟩,⟨Z2165,(R (R (R Z7335 u11 11) u75 75) u85 85),Z2165,Z2165⟩,(R Z3154 u121 121)⟩,⟨⟨Z298,Z5500,Z298,Z298⟩,⟨(R u96 Z1450 96),(R (R Z6770 u11 11) u75 75),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2347,Z7551,Z2347,Z2347⟩,Z3437⟩,⟨⟨Z621,Z5775,Z621,Z621⟩,⟨(R u96 Z1657 96),(R Z6975 u85 85),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2667,Z3767⟩,⟨⟨(R Z932 u81 81),Z6092,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1912,(R (R (R Z7185 u11 11) u74 74) u75 75),Z1912,Z1912⟩,Z2992,Z4902⟩⟩,⟨⟨⟨Z174,Z5353,Z174,Z174⟩,⟨(R u96 Z1232 96),(R Z6484 u85 85),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2236,(R (R Z7376 u11 11) u75 75),Z2236,Z2236⟩,(R Z3232 u55 55)⟩,⟨⟨Z342,Z5581,Z342,Z342⟩,⟨(R u32 Z1523 32),(R Z6806 u85 85),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2410 48),Z7632,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3505⟩,⟨⟨(R Z667 u73 73),Z5815,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u98 (R Z1763 u97 97) 98),(R Z7039 u74 74),(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,(R u54 Z2750 54),Z3842⟩,⟨⟨(R (R Z988 u81 81) u115 115),(R Z6178 u74 74),(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨Z1977,(R Z7214 u74 74),Z1977,Z1977⟩,(R Z3025 u51 51),Z5056⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5405,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1327,Z6668,Z1327,Z1327⟩,⟨(R u112 Z2279 112),Z7421,(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z379,Z5671,Z379,Z379⟩,⟨(R u32 Z1578 32),Z6894,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2474 112),Z7797,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3614⟩,⟨⟨Z739,Z5866,Z739,Z739⟩,⟨Z1818,(R (R Z7067 u11 11) u75 75),Z1818,Z1818⟩,(R u119 (R Z2836 u115 115) 119),Z3870⟩,⟨⟨Z1025,(R (R Z6244 u11 11) u75 75),Z1025,Z1025⟩,⟨(R u48 Z2038 48),(R Z7282 u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3080,Z5143⟩⟩,⟨⟨⟨Z281,Z5459,Z281,Z281⟩,⟨(R u89 Z1397 89),Z6745,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2329,Z7488,Z2329,Z2329⟩,Z3357⟩,⟨⟨(R u9 Z460 9),Z5727,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R u32 Z1631 32),(R (R Z6926 u11 11) u75 75),(R u32 Z1631 32),(R u32 Z1631 32)⟩,(R u113 Z2550 113),Z3665⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6020,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u98 Z1859 98),Z7155,(R u98 Z1859 98),(R u98 Z1859 98)⟩,Z2947,Z4769⟩,⟨⟨Z1101,Z6296,Z1101,Z1101⟩,⟨Z2083,(R (R Z7311 u11 11) u75 75),Z2083,Z2083⟩,Z3117,Z5193⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z5311,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u119 Z1192 119),Z6400,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u98 Z2176 98),(R (R (R Z7341 u11 11) u75 75) u85 85),(R u98 Z2176 98),(R u98 Z2176 98)⟩,(R u54 Z3163 54)⟩,⟨⟨Z309,Z5504,Z309,Z309⟩,⟨(R u96 Z1457 96),(R (R Z6776 u11 11) u75 75),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2364 48),(R Z7569 u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3454⟩,⟨⟨Z628,Z5782,Z628,Z628⟩,⟨(R u98 Z1751 98),(R Z6981 u85 85),(R u98 Z1751 98),(R u98 Z1751 98)⟩,Z2673,Z3774⟩,⟨⟨Z941,(R (R Z6106 u11 11) u75 75),Z941,Z941⟩,⟨(R Z1922 u97 97),(R (R Z7190 u74 74) u85 85),(R Z1922 u97 97),(R Z1922 u97 97)⟩,(R Z2996 u121 121),Z4913⟩⟩,⟨⟨⟨Z179,Z5362,Z179,Z179⟩,⟨(R u96 Z1241 96),Z6592,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2240 u75 75),(R (R Z7382 u11 11) u75 75),(R Z2240 u75 75),(R Z2240 u75 75)⟩,(R u119 Z3248 119)⟩,⟨⟨Z347,Z5586,Z347,Z347⟩,⟨(R u32 Z1533 32),(R Z6828 u85 85),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2430 112),(R Z7666 u85 85),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3515⟩,⟨⟨Z677,Z5835,Z677,Z677⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z7050 u74 74),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,(R u54 (R (R Z2757 u50 50) u53 53) 54),Z3854⟩,⟨⟨Z997,(R Z6200 u74 74),Z997,Z997⟩,⟨(R u119 Z2009 119),(R Z7221 u74 74),(R u119 Z2009 119),(R u119 Z2009 119)⟩,Z3044,Z5066⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5411,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u89 Z1337 89),Z6712,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u112 Z2286 112),(R Z7431 u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3320⟩,⟨⟨Z386,Z5685,Z386,Z386⟩,⟨(R u96 Z1599 96),(R Z6903 u74 74),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2478 112),Z7815,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3618⟩,⟨⟨(R Z749 u11 11),Z5871,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R Z1844 u34 34),Z7076,(R Z1844 u34 34),(R Z1844 u34 34)⟩,(R Z2865 u55 55),Z3878⟩,⟨⟨Z1036,(R (R Z6260 u11 11) u75 75),Z1036,Z1036⟩,⟨(R u48 Z2048 48),(R (R Z7293 u11 11) u75 75),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3093,Z5147⟩⟩,⟨⟨⟨Z286,Z5476,Z286,Z286⟩,⟨(R Z1411 u75 75),(R Z6749 u74 74),(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2334,Z7498,Z2334,Z2334⟩,Z3378⟩,⟨⟨(R u9 Z469 9),Z5744,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u96 Z1645 96),Z6939,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u113 Z2557 113),Z3708⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z6036 u74 74),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1873,Z7162,Z1873,Z1873⟩,Z2962,Z4795⟩,⟨⟨Z1116,Z6320,Z1116,Z1116⟩,⟨Z2095,(R (R Z7317 u11 11) u75 75),Z2095,Z2095⟩,(R Z3127 u53 53),Z5230⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z5265,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R (R Z1144 u85 85) u118 118),Z6328,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R Z7324 u11 11) u75 75),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,Z3139⟩,⟨⟨Z291,Z5484,Z291,Z291⟩,⟨(R u32 Z1430 32),(R Z6757 u74 74),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2340,(R Z7510 u85 85),Z2340,Z2340⟩,Z3395⟩,⟨⟨Z591,Z5749,Z591,Z591⟩,⟨(R u96 Z1650 96),Z6956,(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2647,Z3758⟩,⟨⟨Z923,Z6048,Z923,Z923⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z7174 u11 11) u74 74) u75 75),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,Z2984,Z4809⟩⟩,⟨⟨⟨Z159,Z5322,Z159,Z159⟩,⟨(R u32 Z1203 32),Z6428,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2212 u11 11),(R (R Z7367 u11 11) u75 75),(R Z2212 u11 11),(R Z2212 u11 11)⟩,Z3191⟩,⟨⟨Z329,Z5537,Z329,Z329⟩,⟨Z1486,Z6786,Z1486,Z1486⟩,⟨(R u112 Z2385 112),Z7606,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3488⟩,⟨⟨Z647,Z5803,Z647,Z647⟩,⟨(R u98 Z1756 98),Z7021,(R u98 Z1756 98),(R u98 Z1756 98)⟩,(R Z2678 u115 115),Z3810⟩,⟨⟨Z967,(R Z6124 u85 85),Z967,Z967⟩,⟨(R u98 Z1951 98),(R Z7201 u74 74),(R u98 Z1951 98),(R u98 Z1951 98)⟩,Z3005,Z4960⟩⟩,⟨⟨⟨Z188,Z5376,Z188,Z188⟩,⟨Z1250,Z6624,Z1250,Z1250⟩,⟨(R u48 Z2259 48),(R (R Z7396 u11 11) u75 75),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3260⟩,⟨⟨Z352,Z5643,Z352,Z352⟩,⟨(R u96 Z1548 96),Z6881,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2435 112),(R Z7685 u85 85),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3524⟩,⟨⟨Z697,Z5857,Z697,Z697⟩,⟨Z1798,(R (R (R Z7056 u11 11) u75 75) u85 85),Z1798,Z1798⟩,(R u119 Z2821 119),Z3861⟩,⟨⟨Z1017,(R Z6228 u74 74),Z1017,Z1017⟩,⟨(R u119 Z2019 119),(R (R Z7232 u74 74) u85 85),(R u119 Z2019 119),(R u119 Z2019 119)⟩,(R (R Z3051 u115 115) u121 121),Z5103⟩⟩,⟨⟨⟨Z263,Z5417,Z263,Z263⟩,⟨Z1360,(R Z6719 u85 85),Z1360,Z1360⟩,⟨Z2312,Z7471,Z2312,Z2312⟩,Z3333⟩,⟨⟨Z403,Z5704,Z403,Z403⟩,⟨(R u96 Z1604 96),(R (R Z6917 u11 11) u75 75),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2483 112),Z7830,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3645⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5960,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1850,Z7092,Z1850,Z1850⟩,(R u49 Z2895 49),Z4733⟩,⟨⟨Z1041,(R (R Z6270 u11 11) u75 75),Z1041,Z1041⟩,⟨(R u112 Z2065 112),(R (R Z7300 u11 11) u75 75),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3105,Z5183⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5303,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1148,Z6352,Z1148,Z1148⟩,⟨Z2146,(R (R Z7330 u11 11) u75 75),Z2146,Z2146⟩,Z3151⟩,⟨⟨Z295,Z5496,Z295,Z295⟩,⟨(R u96 Z1444 96),(R (R Z6764 u11 11) u75 75),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2344,Z7545,Z2344,Z2344⟩,Z3433⟩,⟨⟨(R Z617 u74 74),Z5758,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1654 96),Z6962,(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R (R Z2651 u50 50) u51 51),Z3763⟩,⟨⟨Z929,Z6074,Z929,Z929⟩,⟨Z1906,(R (R (R Z7180 u11 11) u74 74) u75 75),Z1906,Z1906⟩,Z2988,Z4875⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5336,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u32 Z1219 32),(R Z6460 u85 85),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2226,(R (R Z7371 u11 11) u75 75),Z2226,Z2226⟩,(R Z3208 u118 118)⟩,⟨⟨Z334,Z5557,Z334,Z334⟩,⟨(R u89 Z1505 89),Z6797,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u48 Z2404 48),Z7621,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3496⟩,⟨⟨Z664,Z5812,Z664,Z664⟩,⟨(R u98 (R Z1760 u97 97) 98),Z7036,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,(R u113 Z2724 113),Z3829⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z6168,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u98 Z1963 98),(R Z7208 u74 74),(R u98 Z1963 98),(R u98 Z1963 98)⟩,(R Z3020 u51 51),Z5028⟩⟩,⟨⟨⟨Z192,Z5389,Z192,Z192⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z6648,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2273 112),Z7405,(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z374,Z5658,Z374,Z374⟩,⟨(R u96 Z1558 96),Z6886,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2471 48),Z7779,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3566⟩,⟨⟨Z721,Z5863,Z721,Z721⟩,⟨(R (R Z1814 u97 97) u115 115),(R (R Z7062 u11 11) u75 75),(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,(R u119 Z2833 119),Z3866⟩,⟨⟨Z1022,(R (R Z6238 u11 11) u75 75),Z1022,Z1022⟩,⟨(R u119 Z2023 119),(R Z7269 u74 74),(R u119 Z2023 119),(R u119 Z2023 119)⟩,Z3075,Z5137⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5448,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u89 Z1388 89),(R (R Z6732 u11 11) u75 75),(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2326,Z7477,Z2326,Z2326⟩,Z3341⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z5720,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u96 Z1608 96),(R (R Z6923 u11 11) u75 75),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),Z7852,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53)⟩,Z3660⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5976,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u98 Z1856 98),(R Z7117 u85 85),(R u98 Z1856 98),(R u98 Z1856 98)⟩,(R u49 Z2907 49),Z4760⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R Z6288 u11 11) u75 75),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u112 Z2073 112),(R (R Z7306 u11 11) u75 75),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3111,Z5187⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z5307,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1180,Z6380,Z1180,Z1180⟩,⟨(R u98 Z2167 98),(R (R (R Z7336 u11 11) u75 75) u85 85),(R u98 Z2167 98),(R u98 Z2167 98)⟩,(R Z3156 u121 121)⟩,⟨⟨Z299,Z5501,Z299,Z299⟩,⟨(R u96 Z1451 96),(R (R Z6771 u11 11) u75 75),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2351 48),Z7564,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3439⟩,⟨⟨Z622,Z5776,Z622,Z622⟩,⟨(R u96 Z1658 96),(R Z6976 u85 85),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2669,Z3769⟩,⟨⟨(R Z933 u81 81),Z6096,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R Z1918 u97 97),(R (R (R Z7186 u11 11) u74 74) u75 75),(R Z1918 u97 97),(R Z1918 u97 97)⟩,(R Z2993 u121 121),Z4903⟩⟩,⟨⟨⟨Z175,Z5359,Z175,Z175⟩,⟨(R u96 Z1235 96),(R Z6488 u85 85),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2237 u75 75),(R (R Z7377 u11 11) u75 75),(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3234⟩,⟨⟨Z343,Z5582,Z343,Z343⟩,⟨(R u32 Z1530 32),Z6816,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2411 48),(R Z7653 u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3506⟩,⟨⟨(R Z669 u73 73),Z5816,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1765,(R (R Z7041 u74 74) u85 85),Z1765,Z1765⟩,(R u54 Z2754 54),Z3845⟩,⟨⟨Z989,(R Z6180 u74 74),Z989,Z989⟩,⟨Z1990,(R (R Z7215 u74 74) u85 85),Z1990,Z1990⟩,Z3031,Z5058⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5408,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1329 u25 25),Z6672,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u112 Z2280 112),(R Z7425 u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z380,Z5678,Z380,Z380⟩,⟨(R u32 Z1580 32),Z6898,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2475 112),Z7800,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3615⟩,⟨⟨Z740,Z5867,Z740,Z740⟩,⟨Z1828,Z7068,Z1828,Z1828⟩,(R u119 (R Z2838 u115 115) 119),Z3873⟩,⟨⟨Z1027,(R (R (R Z6246 u11 11) u75 75) u85 85),Z1027,Z1027⟩,⟨(R u48 Z2039 48),(R Z7290 u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3086,Z5144⟩⟩,⟨⟨⟨Z282,Z5464,Z282,Z282⟩,⟨(R u89 Z1399 89),Z6746,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2330,(R Z7489 u85 85),Z2330,Z2330⟩,Z3359⟩,⟨⟨(R u9 Z463 9),Z5733,(R u9 Z463 9),(R u9 Z463 9)⟩,⟨(R u32 Z1642 32),(R (R Z6929 u11 11) u75 75),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u113 (R u98 Z2551 98) 113),Z3668⟩,⟨⟨Z883,Z6024,Z883,Z883⟩,⟨(R u98 Z1860 98),Z7157,(R u98 Z1860 98),(R u98 Z1860 98)⟩,Z2950,Z4773⟩,⟨⟨(R u54 Z1102 54),Z6300,(R u54 Z1102 54),(R u54 Z1102 54)⟩,⟨Z2084,(R (R Z7312 u11 11) u75 75),Z2084,Z2084⟩,Z3118,Z5213⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z5312,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u119 Z1193 119),(R Z6402 u85 85),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R Z2185 u74 74),(R (R (R Z7342 u11 11) u75 75) u85 85),(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3165⟩,⟨⟨Z310,Z5505,Z310,Z310⟩,⟨(R u96 Z1458 96),(R (R Z6777 u11 11) u75 75),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2375 112),(R Z7572 u85 85),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3456⟩,⟨⟨(R u9 Z630 9),Z5784,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u98 Z1752 98),Z7006,(R u98 Z1752 98),(R u98 Z1752 98)⟩,Z2674,Z3793⟩,⟨⟨(R (R Z957 u3 3) u17 17),(R (R Z6108 u11 11) u75 75),(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R Z1923 u97 97),(R Z7195 u74 74),(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R Z2997 u121 121),Z4916⟩⟩,⟨⟨⟨Z183,Z5368,Z183,Z183⟩,⟨(R u96 Z1242 96),Z6596,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2241 u75 75),(R (R Z7385 u11 11) u75 75),(R Z2241 u75 75),(R Z2241 u75 75)⟩,(R u119 Z3251 119)⟩,⟨⟨Z348,Z5597,Z348,Z348⟩,⟨(R u32 Z1534 32),Z6853,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2431 112),(R Z7671 u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3517⟩,⟨⟨Z678,Z5837,Z678,Z678⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7052 u74 74),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R u54 (R (R Z2759 u50 50) u53 53) 54),Z3855⟩,⟨⟨Z999,(R Z6204 u74 74),Z999,Z999⟩,⟨Z2010,(R Z7225 u74 74),Z2010,Z2010⟩,(R (R Z3046 u115 115) u121 121),Z5068⟩⟩,⟨⟨⟨(R Z244 u85 85),Z5413,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u89 Z1338 89),(R Z6714 u74 74),(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u112 Z2287 112),(R Z7432 u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3322⟩,⟨⟨Z389,Z5692,Z389,Z389⟩,⟨(R u96 Z1600 96),(R Z6910 u74 74),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2479 112),Z7816,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3619⟩,⟨⟨(R Z773 u75 75),Z5872,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u98 Z1845 98),Z7079,(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R u119 Z2872 119),Z3880⟩,⟨⟨Z1037,(R (R Z6262 u11 11) u75 75),Z1037,Z1037⟩,⟨(R u48 Z2050 48),(R (R Z7294 u11 11) u75 75),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3099,Z5164⟩⟩,⟨⟨⟨Z287,Z5477,Z287,Z287⟩,⟨(R u32 Z1419 32),(R Z6750 u74 74),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2335,Z7499,Z2335,Z2335⟩,Z3380⟩,⟨⟨Z471,Z5745,Z471,Z471⟩,⟨(R u96 Z1646 96),Z6940,(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u113 (R u98 Z2558 98) 113),Z3716⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R Z6038 u11 11) u75 75),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1892 u33 33) u53 53),Z7170,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,(R Z2967 u50 50),Z4797⟩,⟨⟨Z1133,Z6321,Z1133,Z1133⟩,⟨(R u9 Z2096 9),(R (R Z7318 u11 11) u75 75),(R u9 Z2096 9),(R u9 Z2096 9)⟩,(R Z3130 u53 53),Z5260⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25033 ok25033)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s19995 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 6346391615862070296604) (lf 2113540) (lf 2113540)) (node (lf 134702591025317) (lf 801730903155294222) (lf 134702591025317) (lf 134702591025317)) (lf 5973286937) (lf 3506497)) (node (node (lf 82209907429036952849072136) (lf 111061479538708) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094124085) (lf 945866977925742612) (lf 4094124085) (lf 4094124085)) (lf 8523604059) (lf 3539327)) (node (node (lf 981886983952629915) (lf 137455329353850) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 630789) (lf 9224317877447106904090) (lf 630789) (lf 630789)) (lf 138554908508340) (lf 918823944785068062)) (node (node (lf 101716168335497) (lf 7453124193896525578252) (lf 101716168335497) (lf 101716168335497)) (node (lf 1712209) (lf 7748524321546269409330) (lf 1712209) (lf 1712209)) (lf 3162371) (lf 1144024267454660680))) (node (node (node (lf 40133852274697) (lf 7600977378459460927516) (lf 40133852274697) (lf 40133852274697)) (node (lf 105015642841255) (lf 1125977980355821582) (lf 105015642841255) (lf 105015642841255)) (lf 67626206978123) (lf 3227987)) (node (node (lf 46732801187861) (lf 891801247240732698) (lf 46732801187861) (lf 46732801187861)) (node (lf 16980091037) (lf 134151425671190) (lf 16980091037) (lf 16980091037)) (lf 14966972575) (lf 981891930814890000)) (node (node (lf 17044242358287) (lf 693629111150739464) (lf 17044242358287) (lf 17044242358287)) (node (lf 48933166964745) (lf 945853789289201714) (lf 48933166964745) (lf 48933166964745)) (lf 2039993) (lf 1144006675268616232)) (node (node (lf 1417261) (lf 9224065668171392303116) (lf 1417261) (lf 1417261)) (node (lf 50033618231379) (lf 1126034060818202698) (lf 50033618231379) (lf 50033618231379)) (lf 3375377) (lf 1144030864524427348))) (node (node (node (lf 24740957921293) (lf 909815644542287880) (lf 24740957921293) (lf 24740957921293)) (node (lf 8120639529) (lf 84665214124052) (lf 8120639529) (lf 8120639529)) (lf 138003676356763) (lf 3490145)) (node (node (lf 100066162573463) (lf 91270269976614) (lf 100066162573463) (lf 100066162573463)) (node (lf 12819292335) (lf 9224281846451064619030) (lf 12819292335) (lf 12819292335)) (lf 2105553) (lf 954852741401444376)) (node (node (lf 1318945) (lf 7453178234893030866952) (lf 1318945) (lf 1318945)) (node (lf 119860593516738) (lf 134151559004198) (lf 119860593516738) (lf 119860593516738)) (lf 1144052860663316666) (lf 1116988376039227438)) (node (node (lf 11879702695) (lf 1125976880844193804) (lf 11879702695) (lf 11879702695)) (lf 120960776315090) (lf 3391773) (lf 8043465042451602014224))) (node (node (node (lf 43433863667727) (lf 88520215658510) (lf 43433863667727) (lf 43433863667727)) (node (lf 67623924883483) (lf 945847186716147732) (lf 67623924883483) (lf 67623924883483)) (lf 8389369941) (lf 3219847)) (node (node (lf 972878685320454280) (lf 1125997774183022642) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1548449) (lf 7748380193164053757978) (lf 1548449) (lf 1548449)) (lf 17114456239) (lf 927831143905607708)) (node (node (lf 810740302977712260) (lf 134149545738248) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 12322848423588720623630) (lf 891810587452260394) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 2089087) (lf 981884785264377910)) (node (node (lf 11879653521) (lf 747675606019375118) (lf 11879653521) (lf 11879653521)) (lf 14564384919) (lf 3457325) (lf 9297996761853464100880)))) (node (node (node (node (lf 1089541) (lf 9150296715071022415900) (lf 1089541) (lf 1089541)) (node (lf 1098981675520925874) (lf 134151425605646) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 16711885015) (lf 3211591)) (node (node (lf 114908697059465) (lf 137447141023764) (lf 114908697059465) (lf 114908697059465)) (node (lf 8389107765) (lf 1126015363751493652) (lf 8389107765) (lf 8389107765)) (lf 6376054815) (lf 756694357259911184)) (node (node (lf 15944730714125) (lf 738667313829609480) (lf 15944730714125) (lf 15944730714125)) (node (lf 47834058006599) (lf 909818395200405542) (lf 47834058006599) (lf 47834058006599)) (lf 17114521783) (lf 963859941058854942)) (node (node (lf 11879653541) (lf 801717702841499660) (lf 11879653541) (lf 11879653541)) (node (lf 5436465169) (lf 1098989371698790450) (lf 5436465169) (lf 5436465169)) (lf 3260675) (lf 1144026466477916236))) (node (node (node (lf 9740205152083120300036) (lf 9150422816960100646942) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 12282388631) (lf 7748542316153569624078) (lf 12282388631) (lf 12282388631)) (lf 50033349713947) (lf 3424597)) (node (node (lf 10182981059645553156100) (lf 134151224377370) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 4228341791) (lf 1098969578610147350) (lf 4228341791) (lf 4228341791)) (lf 106390194915959185433296928) (lf 734172511369134104)) (node (node (lf 87421577519247) (lf 801715503818244104) (lf 87421577519247) (lf 87421577519247)) (node (lf 13490512009) (lf 945864784405479494) (lf 13490512009) (lf 13490512009)) (lf 69827377979483) (lf 918828892922937388)) (node (node (lf 11879686309) (lf 945846091097194508) (lf 11879686309) (lf 11879686309)) (lf 185823505596499) (lf 3178773) (lf 1135024764781297750))) (node (node (node (lf 112709673787525) (lf 76974471151628) (lf 112709673787525) (lf 112709673787525)) (node (lf 12416639129) (lf 91270471270420) (lf 12416639129) (lf 12416639129)) (lf 138003407790235) (lf 3408241)) (node (node (lf 13745439023113) (lf 945847192018108454) (lf 13745439023113) (lf 13745439023113)) (node (lf 17114325167) (lf 747687708432056346) (lf 17114325167) (lf 17114325167)) (lf 1589410) (lf 89620399128600)) (node (node (lf 270353) (lf 891802895300214792) (lf 270353) (lf 270353)) (node (lf 6241755149) (lf 7748434242956652068902) (lf 6241755149) (lf 6241755149)) (lf 14020102025499227422780) (lf 927840490224205876)) (node (node (lf 12819226767) (lf 1098976175008923660) (lf 12819226767) (lf 12819226767)) (lf 134155184308437) (lf 3440927) (lf 7600761199080276983824))) (node (node (node (lf 96217938927759) (lf 88520215838734) (lf 96217938927759) (lf 96217938927759)) (node (lf 138001394393243) (lf 111055640805396) (lf 138001394393243) (lf 138001394393243)) (lf 14832853205) (lf 3342715)) (node (node (lf 50031738724379) (lf 1126008766681628705) (lf 50031738724379) (lf 50031738724379)) (node (lf 2105521) (lf 945840589646413850) (lf 2105521) (lf 2105521)) (lf 17047339182) (lf 981891931620196380)) (node (node (lf 161631296618535) (lf 9224173752363426136072) (lf 161631296618535) (lf 161631296618535)) (node (lf 114912858300559) (lf 1125997771565187114) (lf 114912858300559) (lf 114912858300559)) (lf 2089211) (lf 927843788759089210)) (node (node (lf 168229171789875) (lf 6567716508253387145230) (lf 168229171789875) (lf 168229171789875)) (lf 14430134423) (lf 3227955) (lf 9298140877041540218896)))) (node (node (node (node (lf 1409392645) (lf 6862999529118679597084) (lf 1409392645) (lf 1409392645)) (node (lf 1499191) (lf 7305658328797149446158) (lf 1499191) (lf 1499191)) (lf 14564368537) (lf 3195211)) (node (node (lf 114910844559501) (lf 747686058896179222) (lf 114910844559501) (lf 114910844559501)) (node (lf 12685107373) (lf 7453178242589612261398) (lf 12685107373) (lf 12685107373)) (lf 14967070935) (lf 819744752043212816)) (node (node (lf 85837127663781805736230924) (lf 7305541231908302716936) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 113263121064130) (lf 97867541135402) (lf 113263121064130) (lf 113263121064130)) (lf 17047404726) (lf 1134996726899245086)) (node (node (lf 11879653513) (lf 134149813993484) (lf 11879653513) (lf 11879653513)) (node (lf 14027448525) (lf 7748542346939895201862) (lf 14027448525) (lf 14027448525)) (lf 3350935) (lf 1135020366734786638))) (node (node (node (lf 110511187435657) (lf 7600977387255553949740) (lf 110511187435657) (lf 110511187435657)) (node (lf 7010591510958326464662) (lf 9224317870850037137422) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 104576584825608357357895706) (lf 3539287)) (node (node (lf 47832447000599) (lf 11007172650) (lf 47832447000599) (lf 47832447000599)) (node (lf 8523341879) (lf 945838390623158294) (lf 8523341879) (lf 8523341879)) (lf 2105567) (lf 878296495538143256)) (node (node (lf 122606218076303) (lf 134149545558024) (lf 122606218076303) (lf 122606218076303)) (node (lf 1663051) (lf 134153975922762) (lf 1663051) (lf 1663051)) (lf 1702429936701104186) (lf 819750800632234030)) (node (node (lf 12684992653) (lf 7305658327697637818380) (lf 12684992653) (lf 12684992653)) (lf 119861130453186) (lf 3326231) (lf 1135026965952036954))) (node (node (node (lf 918820095555379332) (lf 747686058225090572) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16711622837) (lf 111061680865300) (lf 16711622837) (lf 16711622837)) (lf 9224371956933029609626) (lf 3506545)) (node (node (lf 84628054252200188107194376) (lf 111061479538730) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 96718788214909369626001440) (lf 909817295017689114) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1638568) (lf 774708756574732316)) (node (node (lf 1319057) (lf 747672307753074696) (lf 1319057) (lf 1319057)) (node (lf 13758980237) (lf 1098987171870195750) (lf 13758980237) (lf 13758980237)) (lf 139105067245757) (lf 1116991674574110772)) (node (node (lf 3288702993) (lf 1098987170125365260) (lf 3288702993) (lf 3288702993)) (lf 47834326425623) (lf 3211559) (lf 7526983229984559317008))) (node (node (node (lf 95668115996815) (lf 134151224279054) (lf 95668115996815) (lf 95668115996815)) (node (lf 138001260109979) (lf 891810587452260372) (lf 138001260109979) (lf 138001260109979)) (lf 14832804045) (lf 3506557)) (node (node (lf 1270064576834273307) (lf 134153975636042) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1728707) (lf 7748434236359582302234) (lf 1728707) (lf 1728707)) (lf 1657395039200477232) (lf 756694358199435294)) (node (node (lf 95668787273890) (lf 9224263824355973709832) (lf 95668787273890) (lf 95668787273890)) (node (lf 113813078204559) (lf 1126008766681628714) (lf 113813078204559) (lf 113813078204559)) (lf 2089151) (lf 981891933633462330)) (node (node (lf 102266796662946) (lf 738675010813771790) (lf 102266796662946) (lf 102266796662946)) (lf 8191327264458147414166) (lf 3391797) (lf 6862891440528599253016)))) (node (node (node (node (lf 11074084997) (lf 837755300114546716) (lf 11074084997) (lf 11074084997)) (node (lf 101717107957927) (lf 9224119712466432475150) (lf 101717107957927) (lf 101717107957927)) (lf 9150562459341049888920) (lf 3342667)) (node (node (lf 7674638256168252833928) (lf 90170759266330) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12685058205) (lf 90170020151318) (lf 12685058205) (lf 12685058205)) (lf 14967038159) (lf 927831143100301328)) (node (node (lf 990895282853224602) (lf 738668413341253640) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 5436416071) (lf 16375906346) (lf 5436416071) (lf 5436416071)) (lf 1693423836756377656) (lf 837761900606865448)) (node (node (lf 1342104577880981547) (lf 7453160222693544607756) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 14027432081) (lf 9224317901636362715206) (lf 14027432081) (lf 14027432081)) (lf 3547567) (lf 116559172206676))) (node (node (node (lf 900803498022609028) (lf 630578723279699976) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 8120639543) (lf 134150485098516) (lf 8120639543) (lf 8120639543)) (lf 138003542139083) (lf 3375457)) (node (node (lf 100615985504407) (lf 111061681578058) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819325111) (lf 1098976175680012310) (lf 12819325111) (lf 12819325111)) (lf 1810593) (lf 819744752580083736)) (node (node (lf 8191075032088930599054) (lf 675614713715015688) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 181425459019851) (lf 137455329378426) (lf 181425459019851) (lf 181425459019851)) (lf 140204713140411) (lf 963865988708352046)) (node (node (lf 34637770743847) (lf 891789696731267084) (lf 34637770743847) (lf 34637770743847)) (lf 6241820693) (lf 3244315) (lf 139648916504688))) (node (node (node (lf 1171471) (lf 945844441829752844) (lf 1171471) (lf 1171471)) (node (lf 1531963) (lf 91262283989012) (lf 1531963) (lf 1531963)) (lf 6241869909) (lf 3449251)) (node (node (lf 828750302635278472) (lf 16375881770) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1564833) (lf 747682203357724698) (lf 1564833) (lf 1564833)) (lf 2064556) (lf 837759151358033948)) (node (node (lf 99517413531813) (lf 801715503818424328) (lf 99517413531813) (lf 99517413531813)) (node (lf 1695823) (lf 9224281855247157641254) (lf 1695823) (lf 1695823)) (lf 16980549853) (lf 900819991971561526)) (node (node (lf 11879702697) (lf 1098993767195230220) (lf 11879702697) (lf 11879702697)) (lf 14564384979) (lf 3244331) (lf 6862999522521609830416))) (node (node (node (lf 113261375897743) (lf 2818842644) (lf 113261375897743) (lf 113261375897743)) (node (lf 1126004373065261210) (lf 909835981346619412) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 14832738461) (lf 3408255)) (node (node (lf 120409073885339) (lf 134154512506962) (lf 120409073885339) (lf 120409073885339)) (node (lf 5704851461) (lf 7748542322750639390746) (lf 5704851461) (lf 5704851461)) (lf 139104664330421) (lf 837759151492251678)) (node (node (lf 101716168335525) (lf 1098993766926794760) (lf 101716168335525) (lf 101716168335525)) (node (lf 14966972615) (lf 134154512121898) (lf 14966972615) (lf 14966972615)) (lf 1056881) (lf 918844286085726280)) (node (node (lf 1387141674337476628) (lf 7748326143371455447054) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 8120901719) (lf 3375425) (lf 7896026202248525037592))))) (node (node (node (node (node (lf 1335429) (lf 7526983236581629083676) (lf 1335429) (lf 1335429)) (node (lf 134702859460773) (lf 891802895702867982) (lf 134702859460773) (lf 134702859460773)) (lf 8120901657) (lf 3522881)) (node (node (lf 82209907429036952849055752) (lf 115454224113684) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094124077) (lf 134153975185428) (lf 4094124077) (lf 4094124077)) (lf 6376087583) (lf 734170311808974864)) (node (node (lf 119859250954395) (lf 137455329091706) (lf 119859250954395) (lf 119859250954395)) (node (lf 696325) (lf 91270471303206) (lf 696325) (lf 696325)) (lf 17114800343) (lf 927831144039825438)) (node (node (lf 12416524455) (lf 90169348882444) (lf 12416524455) (lf 12416524455)) (node (lf 5436465229) (lf 1098987172675502130) (lf 5436465229) (lf 5436465229)) (lf 3195139) (lf 954875282128011340))) (node (node (node (lf 40134926016521) (lf 6862963501421172195358) (lf 40134926016521) (lf 40134926016521)) (node (lf 105015642841239) (lf 7748434229762512535566) (lf 105015642841239) (lf 105015642841239)) (lf 51133398212635) (lf 3277139)) (node (node (lf 10182836931263069331460) (lf 909815645750247450) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1564735) (lf 747680004334469142) (lf 1564735) (lf 1564735)) (lf 17114587295) (lf 89619862257680)) (node (node (lf 86441664369572614550798358) (lf 90169080446984) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 5436416009) (lf 134152365310002) (lf 5436416009) (lf 5436416009)) (lf 16711884985) (lf 810742501865848876)) (node (node (lf 26941055131661) (lf 90169349062668) (lf 26941055131661) (lf 26941055131661)) (node (lf 1522266157846528083) (lf 1126034061355073618) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 3440913) (lf 1144030866671910996))) (node (node (node (lf 42333143965709) (lf 945844441561317384) (lf 42333143965709) (lf 42333143965709)) (node (lf 8120639513) (lf 801725399422943252) (lf 8120639513) (lf 8120639513)) (lf 138003407855819) (lf 3514795)) (node (node (lf 117658348617879) (lf 141298384584742) (lf 117658348617879) (lf 117658348617879)) (node (lf 12819292319) (lf 1098993767866318870) (lf 12819292319) (lf 12819292319)) (lf 1712289) (lf 963859940656201752)) (node (node (lf 270367) (lf 9224065665972369047560) (lf 270367) (lf 270367)) (node (lf 1679437) (lf 1125991174495354918) (lf 1679437) (lf 1679437)) (lf 138555311210682) (lf 819754099167117364)) (node (node (lf 11879702671) (lf 7305712370893166362636) (lf 11879702671) (lf 11879702671)) (lf 1098999269854716114) (lf 3473693) (lf 5829873768000938803216))) (node (node (node (lf 1216014782356914191) (lf 725164211931660302) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 94905178124558541550665754) (lf 134151558971412) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 6241820701) (lf 3244411)) (node (node (lf 1269787) (lf 909835987185123398) (lf 1269787) (lf 1269787)) (node (lf 1515697) (lf 9224119719063502241818) (lf 1515697) (lf 1515697)) (lf 2080974) (lf 954852741669879836)) (node (node (lf 810742502000967812) (lf 1125974681820938248) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12322848423588720590862) (lf 909824986230177834) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 14093889002893577273406) (lf 1144014371850010678)) (node (node (lf 1466419) (lf 801718802353127438) (lf 1466419) (lf 1466419)) (lf 122609976631495) (lf 3457327) (lf 9371783738148436525072)))) (node (node (node (node (lf 872488965) (lf 6862963500321660567580) (lf 872488965) (lf 872488965)) (node (lf 1098979476296319140) (lf 1125990076326559758) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 14564384921) (lf 3260743)) (node (node (lf 114910844559503) (lf 137449758998548) (lf 114910844559503) (lf 114910844559503)) (node (lf 4094009373) (lf 137455329034260) (lf 4094009373) (lf 4094009373)) (lf 8523604047) (lf 774708755769425936)) (node (node (lf 85835946946058649289785356) (lf 6124949611188743929864) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 179225630408775) (lf 945847192219435046) (lf 179225630408775) (lf 179225630408775)) (lf 17047683286) (lf 981874339568369694)) (node (node (lf 101716168319113) (lf 891789696731086860) (lf 101716168319113) (lf 101716168319113)) (node (lf 7583965257) (lf 9224281861844227407922) (lf 7583965257) (lf 7583965257)) (lf 3293443) (lf 963883580894396494))) (node (node (node (lf 9740205152083657170948) (lf 7600977379558972555294) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 12819292327) (lf 1098989369282871310) (lf 12819292327) (lf 12819292327)) (lf 67626072694811) (lf 3359063)) (node (node (lf 1237015) (lf 1125988427864424474) (lf 1237015) (lf 1237015)) (node (lf 8523341883) (lf 801723200399818774) (lf 8523341883) (lf 8523341883)) (lf 1827037) (lf 734173610880778264)) (node (node (lf 105014032031895) (lf 891787497707831304) (lf 105014032031895) (lf 105014032031895)) (node (lf 14027399305) (lf 134153707487302) (lf 14027399305) (lf 14027399305)) (lf 69827377979451) (lf 954857689941966892)) (node (node (lf 11879686285) (lf 134151425589260) (lf 11879686285) (lf 11879686285)) (lf 120410953392339) (lf 3195157) (lf 1144031964036055126))) (node (node (node (lf 112710479126669) (lf 725164211797442572) (lf 112710479126669) (lf 112710479126669)) (node (lf 16711622839) (lf 11006197780) (lf 16711622839) (lf 16711622839)) (lf 9224371956933029675210) (lf 3441009)) (node (node (lf 31337759301653) (lf 97867339808810) (lf 31337759301653) (lf 31337759301653)) (node (lf 17114325151) (lf 90170288586778) (lf 17114325151) (lf 17114325151)) (lf 16711753897) (lf 1116982327987077144)) (node (node (lf 1319071) (lf 909817293809729544) (lf 1319071) (lf 1319071)) (node (lf 14027432139) (lf 1098976176753754150) (lf 14027432139) (lf 14027432139)) (lf 1711438235534327868) (lf 954862087988478004)) (node (node (lf 855780697969049742) (lf 9224173754562449391628) (lf 855780697969049742) (lf 855780697969049742)) (lf 1761367) (lf 3473695) (lf 8043483056850111528976))) (node (node (node (lf 113810124972175) (lf 891801246435426318) (lf 113810124972175) (lf 113810124972175)) (node (lf 105015911276699) (lf 115454224187412) (lf 105015911276699) (lf 105015911276699)) (lf 14832853197) (lf 3391869)) (node (node (lf 50031738740763) (lf 1126008767151816774) (lf 50031738740763) (lf 50031738740763)) (node (lf 9445588753034933305504) (lf 134150753697818) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 17047339182) (lf 89620667564060)) (node (node (lf 161631833489447) (lf 7453376393276635529224) (lf 161631833489447) (lf 161631833489447)) (node (lf 14027448519) (lf 909835981346619434) (lf 14027448519) (lf 14027448519)) (lf 17114816703) (lf 954865386523361338)) (node (node (lf 168229171806259) (lf 7453160223793056235534) (lf 168229171806259) (lf 168229171806259)) (lf 14967038151) (lf 3277107) (lf 9371927853336512643088)))) (node (node (node (node (lf 106501) (lf 7527109337371195686940) (lf 106501) (lf 106501)) (node (lf 31339772796967) (lf 7453232281387094294542) (lf 31339772796967) (lf 31339772796967)) (lf 16711885001) (lf 3244363)) (node (node (lf 7674566190327676371080) (lf 88520752709654) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12685107357) (lf 7748326147769501958166) (lf 12685107357) (lf 12685107357)) (lf 14967070927) (lf 837759150552727568)) (node (node (lf 103914386186381) (lf 7453115184498247565320) (lf 103914386186381) (lf 103914386186381)) (node (lf 117661167575234) (lf 108862657577002) (lf 117661167575234) (lf 117661167575234)) (lf 2039929) (lf 1144003926154002462)) (node (node (lf 12416524425) (lf 1125976880844013580) (lf 12416524425) (lf 12416524425)) (node (lf 14027448521) (lf 1098989373040967750) (lf 14027448521) (lf 14027448521)) (lf 3449251) (lf 1144027565989544014))) (node (node (node (lf 110512261177481) (lf 981886980865081402) (lf 110512261177481) (lf 110512261177481)) (node (lf 1515577) (lf 747680004065902612) (lf 1515577) (lf 1515577)) (lf 121510733439179) (lf 3391835)) (node (node (lf 47832447049751) (lf 97867542044722) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228243487) (lf 134150485262358) (lf 4228243487) (lf 4228243487)) (lf 1826977) (lf 783715955561054232)) (node (node (lf 122608365592731) (lf 1125974681820758024) (lf 122608365592731) (lf 122608365592731)) (node (lf 50033081294923) (lf 1126010968523882570) (lf 50033081294923) (lf 50033081294923)) (lf 1702428837122097210) (lf 837765199141748782)) (node (node (lf 846773498580074636) (lf 1098969577939058700) (lf 846773498580074636) (lf 846773498580074636)) (lf 1744981) (lf 3408153) (lf 1144034163059310682))) (node (node (node (lf 918828891648401540) (lf 88520081621004) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12416524441) (lf 115459727441940) (lf 12416524441) (lf 12416524441)) (lf 9224362949183415074970) (lf 3252619)) (node (node (lf 101715094462601) (lf 111059332055082) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564861) (lf 945846092036718618) (lf 1564861) (lf 1564861)) (lf 16644636840) (lf 783715955829489692)) (node (node (lf 1351843) (lf 7453232278088559411208) (lf 1351843) (lf 1351843)) (node (lf 14027432077) (lf 9224263840848648126502) (lf 14027432077) (lf 14027432077)) (lf 16980599005) (lf 1135006073083625524)) (node (node (lf 7583703081) (lf 9224263826554996965388) (lf 7583703081) (lf 7583703081)) (lf 12617996333166656897046) (lf 3309863) (lf 6420241635954756255760))) (node (node (node (lf 113260302041231) (lf 88521021014036) (lf 113260302041231) (lf 113260302041231)) (node (lf 855787295844221082) (lf 909824986230177812) (lf 855787295844221082) (lf 855787295844221082)) (lf 16980353237) (lf 3539325)) (node (node (lf 1270064576834289691) (lf 1126010966175072330) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 5704884297) (lf 9224173762259030786074) (lf 5704884297) (lf 5704884297)) (lf 139104933028053) (lf 783715955963707422)) (node (node (lf 100066833784994) (lf 7748542312855034740744) (lf 100066833784994) (lf 100066833784994)) (node (lf 14966972619) (lf 945866977925742634) (lf 14966972619) (lf 14966972619)) (lf 1056895) (lf 102265521045562)) (node (node (lf 1482805) (lf 693632410759413774) (lf 1482805) (lf 1482805)) (lf 1777753) (lf 3424565) (lf 7526974227183351070744)))) (node (node (node (node (lf 11074117765) (lf 9150422815860589019164) (lf 11074117765) (lf 11074117765)) (node (lf 12416639155) (lf 801718802353307662) (lf 12416639155) (lf 12416639155)) (lf 1794139) (lf 3359055)) (node (node (lf 29139004497941) (lf 747686059164614682) (lf 29139004497941) (lf 29139004497941)) (node (lf 16980091061) (lf 801730903692165142) (lf 16980091061) (lf 16980091061)) (lf 17114587351) (lf 954852740864573456)) (node (node (lf 8117414157133615939724) (lf 6124958618387998687240) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 5973286983) (lf 137449960325162) (lf 5973286983) (lf 5973286983)) (lf 2040053) (lf 900812295390167080)) (node (node (lf 163830319906859) (lf 9224047653772882788364) (lf 163830319906859) (lf 163830319906859)) (node (lf 14027399313) (lf 1126034060549767238) (lf 14027399313) (lf 14027399313)) (lf 3211529) (lf 116561319690324))) (node (node (node (lf 900812294115631236) (lf 88519813005320) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 3825639465) (lf 1125982378402168852) (lf 3825639465) (lf 3825639465)) (lf 122610245066955) (lf 3408225)) (node (node (lf 118208171548823) (lf 16375906337) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819325103) (lf 1098987170796453910) (lf 12819325103) (lf 12819325103)) (lf 1777873) (lf 837759151089598488)) (node (node (lf 8191210140627843104918) (lf 7453160220494521352200) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 120410416455883) (lf 891803990382428198) (lf 120410416455883) (lf 120410416455883)) (lf 139105067032763) (lf 981880387217866798)) (node (node (lf 25841409253391) (lf 909804095509184524) (lf 25841409253391) (lf 25841409253391)) (lf 12544200349672429731860) (lf 3277083) (lf 1144052854756982908))) (node (node (node (lf 25840603766799) (lf 1157540562351046668) (lf 25840603766799) (lf 25840603766799)) (node (lf 32439015923739) (lf 801731996492808212) (lf 32439015923739) (lf 32439015923739)) (lf 6241869901) (lf 3473785)) (node (node (lf 972865490711134344) (lf 137449758998570) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 2105535) (lf 6567788572444494970906) (lf 2105535) (lf 2105535)) (lf 1671340) (lf 878304192388087836)) (node (node (lf 99517145063557) (lf 891787497708011528) (lf 99517145063557) (lf 99517145063557)) (node (lf 44535523139655) (lf 1098993768940060710) (lf 44535523139655) (lf 44535523139655)) (lf 16980549821) (lf 918834390481076278)) (node (node (lf 11879702673) (lf 9224317869750525509644) (lf 11879702673) (lf 11879702673)) (lf 119311441748119) (lf 3260715) (lf 8043591143241168617488))) (node (node (node (lf 1187857) (lf 10804871188) (lf 1187857) (lf 1187857)) (node (lf 1126003273486450842) (lf 945864778902454292) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 16980353181) (lf 3441023)) (node (node (lf 120409073901723) (lf 1126015363751493665) (lf 120409073901723) (lf 120409073901723)) (node (lf 598021) (lf 1098989370088177690) (lf 598021) (lf 598021)) (lf 138555110105300) (lf 878304192522305566)) (node (node (lf 92919941079177) (lf 9224317867551502254088) (lf 92919941079177) (lf 92919941079177)) (node (lf 13893165199) (lf 1126015363751493674) (lf 13893165199) (lf 13893165199)) (lf 2105599) (lf 963880282359513160)) (node (node (lf 101716973740197) (lf 9224065669270903930894) (lf 101716973740197) (lf 101716973740197)) (lf 5973401625) (lf 3408193) (lf 7527109335172172431384))))) (node (node (node (node (node (lf 1597573) (lf 7600770212876601507868) (lf 1597573) (lf 1597573)) (node (lf 846777897163571364) (lf 909817294212382734) (lf 846777897163571364) (lf 846777897163571364)) (lf 14564384981) (lf 3547567)) (node (node (lf 79724190736521) (lf 115457378631700) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094074925) (lf 1126010965704917012) (lf 4094074925) (lf 4094074925)) (lf 6376054863) (lf 734172510832263184)) (node (node (lf 119859250970779) (lf 5239505895649074839560) (lf 119859250970779) (lf 119859250970779)) (node (lf 1459212463857270788) (lf 801732004143317030) (lf 1459212463857270788) (lf 1459212463857270788)) (lf 17114800311) (lf 954852741804097566)) (node (node (lf 11342766217) (lf 747674506507747340) (lf 11342766217) (lf 11342766217)) (node (lf 5436465225) (lf 9224263847445717893170) (lf 5436465225) (lf 5436465225)) (lf 3219847) (lf 981896879892283468))) (node (node (node (lf 40134926082057) (lf 7527046288075924013086) (lf 40134926082057) (lf 40134926082057)) (node (lf 12819292339) (lf 1098976175143141390) (lf 12819292339) (lf 12819292339)) (lf 67626341195851) (lf 3293523)) (node (node (lf 10182981046451145187332) (lf 945844442769276954) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 4228341815) (lf 7305658333195195957270) (lf 4228341815) (lf 4228341815)) (lf 778333) (lf 1116982327450206224)) (node (node (lf 86441664369572614550798350) (lf 747672307484491784) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 5973286921) (lf 1125997774384349234) (lf 5973286921) (lf 5973286921)) (lf 16712114361) (lf 837764099630121004)) (node (node (lf 33538124898317) (lf 891802895568650252) (lf 33538124898317) (lf 33538124898317)) (lf 185823237144659) (lf 3457297) (lf 981902377450422358))) (node (node (node (lf 42334217707533) (lf 725157614727577612) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416639157) (lf 909811792090447892) (lf 12416639157) (lf 12416639157)) (lf 120410684874907) (lf 3539297)) (node (node (lf 117659959230615) (lf 891803996489564198) (lf 117659959230615) (lf 117659959230615)) (node (lf 17114325175) (lf 9224317875248083648534) (lf 17114325175) (lf 17114325175)) (lf 9445732885817342951584) (lf 981874339165716504)) (node (node (lf 270365) (lf 747687707224096776) (lf 270365) (lf 270365)) (node (lf 5167996941) (lf 7305712385186817523750) (lf 5167996941) (lf 5167996941)) (lf 139654822838458) (lf 837768497676632116)) (node (node (lf 12819226791) (lf 7453286323483111211020) (lf 12819226791) (lf 12819226791)) (lf 134154915848402) (lf 3490077) (lf 6420169578360718196752))) (node (node (node (lf 1216014783430656015) (lf 693632416597884942) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 103916399648923) (lf 97859890659348) (lf 103916399648923) (lf 103916399648923)) (lf 6241755165) (lf 3277179)) (node (node (lf 32437673631771) (lf 945864784204152902) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515681) (lf 891797393312661530) (lf 1515681) (lf 1515681)) (lf 2080942) (lf 963859940924637212)) (node (node (lf 1368103) (lf 7453286321284087955464) (lf 1368103) (lf 1368103)) (node (lf 114912858300615) (lf 945853783786012714) (lf 114912858300615) (lf 114912858300615)) (lf 14093889002893577273406) (lf 900822190994817082)) (node (node (lf 32439284441139) (lf 5682272792713718054926) (lf 32439284441139) (lf 32439284441139)) (lf 14967038163) (lf 3162419) (lf 7600977371862391160848)))) (node (node (node (node (lf 1409359877) (lf 7527055294175667142684) (lf 1409359877) (lf 1409359877)) (node (lf 1098981675319574692) (lf 747675606287958030) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 14564368585) (lf 3293511)) (node (node (lf 97316510998665) (lf 137447611514900) (lf 97316510998665) (lf 97316510998665)) (node (lf 8389107741) (lf 693636808805924886) (lf 8389107741) (lf 8389107741)) (lf 6375989279) (lf 783715955024183312)) (node (node (lf 85837127663781805736280084) (lf 630578717441228808) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 179226167279687) (lf 134151560003622) (lf 179226167279687) (lf 179226167279687)) (lf 17047683254) (lf 981891931754414110)) (node (node (lf 12416524453) (lf 909804095509004300) (lf 12416524453) (lf 12416524453)) (node (lf 5436416017) (lf 1098993769745367090) (lf 5436416017) (lf 5436416017)) (lf 3318163) (lf 981897979403911246))) (node (node (node (lf 92918464454789) (lf 7527055302971760164908) (lf 92918464454789) (lf 92918464454789)) (node (lf 12819292311) (lf 9224281842053018107918) (lf 12819292311) (lf 12819292311)) (lf 67626072629275) (lf 3424599)) (node (node (lf 30238650343447) (lf 91270472278054) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228309039) (lf 891795194289405974) (lf 4228309039) (lf 4228309039)) (lf 1827033) (lf 756694357796782104)) (node (node (lf 122606218076311) (lf 909801896485748744) (lf 122606218076311) (lf 122606218076311)) (node (lf 14564270217) (lf 1126008769500627014) (lf 14564270217) (lf 14564270217)) (lf 68727731871803) (lf 1116987276527599660)) (node (node (lf 12684992677) (lf 1125990076192342028) (lf 12684992677) (lf 12684992677)) (lf 117661972979906) (lf 3277077) (lf 119857707090010))) (node (node (node (lf 112711552966797) (lf 90170759151628) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416622761) (lf 97867541135380) (lf 12416622761) (lf 12416622761)) (lf 8191345281055680184474) (lf 3457393)) (node (node (lf 84628054252200188107210772) (lf 97865192325162) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 516145) (lf 801730903960600602) (lf 516145) (lf 516145)) (lf 2031816) (lf 734173611149213724)) (node (node (lf 1319069) (lf 945846090828759048) (lf 1319069) (lf 1319069)) (node (lf 114912724082829) (lf 7453376409769309945894) (lf 114912724082829) (lf 114912724082829)) (lf 16980599029) (lf 963869287243235380)) (node (node (lf 1450033) (lf 7453376395475658784780) (lf 1450033) (lf 1450033)) (lf 48934106587207) (lf 3490079) (lf 6346391609265000529936))) (node (node (node (lf 113811198713999) (lf 909815644944941070) (lf 113811198713999) (lf 113811198713999)) (node (lf 138001528610995) (lf 16374906900) (lf 138001528610995) (lf 138001528610995)) (lf 16980353243) (lf 3416479)) (node (node (lf 1270046982769180699) (lf 945866983227408458) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1630403) (lf 1125984577425588250) (lf 1630403) (lf 1630403)) (lf 202318730371152) (lf 1116982328255512604)) (node (node (lf 161631833538599) (lf 7748524298456525225992) (lf 161631833538599) (lf 161631833538599)) (node (lf 14027448463) (lf 945864778902454314) (lf 14027448463) (lf 14027448463)) (lf 17114816703) (lf 963872585778118714)) (node (node (lf 100067639189666) (lf 1098960781980123150) (lf 100067639189666) (lf 100067639189666)) (lf 14967038103) (lf 3309875) (lf 9372080975723843518480)))) (node (node (node (node (lf 172037) (lf 7822257242551085383708) (lf 172037) (lf 172037)) (node (lf 34638307680295) (lf 7748380186566983991310) (lf 34638307680295) (lf 34638307680295)) (lf 14564270233) (lf 3260747)) (node (node (lf 7674638256168252850316) (lf 909815645481811990) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16980091067) (lf 9224065673668950442006) (lf 16980091067) (lf 16980091067)) (lf 17114587355) (lf 900809545336029200)) (node (node (lf 121506572230797) (lf 9224002615577585745928) (lf 121506572230797) (lf 121506572230797)) (node (lf 117661570228418) (lf 111061680865322) (lf 117661570228418) (lf 117661570228418)) (lf 1693423836756377656) (lf 783718705078321192)) (node (node (lf 6789194545579406164104) (lf 6124994649384040972300) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027448465) (lf 9224281872839343685702) (lf 14027448465) (lf 14027448465)) (lf 3482023) (lf 981901277938794580))) (node (node (node (lf 110512261243017) (lf 9298140900131284402234) (lf 110512261243017) (lf 110512261243017)) (node (lf 3825655861) (lf 82466190835732) (lf 3825655861) (lf 3825655861)) (lf 138003542139091) (lf 3440987)) (node (node (lf 1252047979033067543) (lf 108862658322502) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8523341871) (lf 1125982378402332694) (lf 8523341871) (lf 8523341871)) (lf 1810649) (lf 878297595049787416)) (node (node (lf 122606218043535) (lf 5682272789415183171592) (lf 122606218043535) (lf 122606218043535)) (node (lf 181424653697099) (lf 134154512793682) (lf 181424653697099) (lf 181424653697099)) (lf 1702429936633724986) (lf 927837191689322542)) (node (node (lf 1433647) (lf 9224119711366920847372) (lf 1433647) (lf 1433647)) (lf 5704933397) (lf 3424537) (lf 1144034165206794330))) (node (node (node (lf 918828892453732493) (lf 801729253753634828) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16711622825) (lf 16375906324) (lf 16711622825) (lf 16711622825)) (lf 9224371956382669815962) (lf 3375481)) (node (node (lf 119307280507017) (lf 115454224187425) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564857) (lf 134151425703962) (lf 1564857) (lf 1564857)) (lf 16980222125) (lf 810737553593761820)) (node (node (lf 1368227) (lf 1098969577670623240) (lf 1368227) (lf 1368227)) (node (lf 14832738445) (lf 7748542329347709157414) (lf 14832738445) (lf 14832738445)) (lf 16980598973) (lf 1144013272338382900)) (node (node (lf 7583703057) (lf 7748542315054057996300) (lf 7583703057) (lf 7583703057)) (lf 12617996333166656798742) (lf 3326247) (lf 7600833256674315042832))) (node (node (node (lf 113261375783055) (lf 91270269943828) (lf 113261375783055) (lf 113261375783055)) (node (lf 1126004373065261234) (lf 134152364376084) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 14832803997) (lf 3359103)) (node (node (lf 102815008792731) (lf 134154512121889) (lf 102815008792731) (lf 102815008792731)) (node (lf 630857) (lf 7453376403172240179226) (lf 630857) (lf 630857)) (lf 139104933028021) (lf 810737553727979550)) (node (node (lf 100067236438178) (lf 1098989368880218120) (lf 100067236438178) (lf 100067236438178)) (node (lf 122609439694991) (lf 134153975185450) (lf 122609439694991) (lf 122609439694991)) (lf 1056893) (lf 1116994973108994106)) (node (node (lf 31339638579221) (lf 7305604285601620901902) (lf 31339638579221) (lf 31339638579221)) (lf 5973401685) (lf 3391803) (lf 6862900447727854010392)))) (node (node (node (node (lf 1122313) (lf 9297996768450533867548) (lf 1122313) (lf 1122313)) (node (lf 12416639143) (lf 909805195020812302) (lf 12416639143) (lf 12416639143)) (lf 51133398278219) (lf 3457359)) (node (node (lf 46731190542357) (lf 88521021145114) (lf 46731190542357) (lf 46731190542357)) (node (lf 12684992669) (lf 891802896239738902) (lf 12684992669) (lf 12684992669)) (lf 14967038111) (lf 954870333050617872)) (node (node (lf 990895282853224588) (lf 7453124191697502322696) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 4899528713) (lf 891810593760657458) (lf 4899528713) (lf 4899528713)) (lf 16712114393) (lf 918826693899681832)) (node (node (lf 163831125213227) (lf 6567734521552385032204) (lf 163831125213227) (lf 163831125213227)) (node (lf 941365585509941392) (lf 1098993771355979850) (lf 941365585509941392) (lf 941365585509941392)) (lf 3211535) (lf 1117009266760155220))) (node (node (node (lf 900812294652502148) (lf 725164211529007112) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 3825639449) (lf 90170288455700) (lf 3825639449) (lf 3825639449)) (lf 138003676356819) (lf 3440993)) (node (node (lf 118209782161559) (lf 16375906465) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819325087) (lf 7748542320551616135190) (lf 12819325087) (lf 12819325087)) (lf 2105561) (lf 878304192119652376)) (node (node (lf 8191210140627843104910) (lf 9224047651573859532808) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 113263389532354) (lf 909818389160345638) (lf 113263389532354) (lf 113263389532354)) (lf 139654890217690) (lf 981891932828155950)) (node (node (lf 34637770711055) (lf 945832893065019404) (lf 34637770711055) (lf 34637770711055)) (lf 134704738771155) (lf 3293467) (lf 6862873421732043227152))) (node (node (node (lf 43432789811215) (lf 134151224262668) (lf 43432789811215) (lf 43432789811215)) (node (lf 67623924949035) (lf 891803990382395412) (lf 67623924949035) (lf 67623924949035)) (lf 6241869853) (lf 3506553)) (node (node (lf 972878685320454294) (lf 945853789087875122) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1548473) (lf 7305658335394219212826) (lf 1548473) (lf 1548473)) (lf 16913105068) (lf 900809546141335580)) (node (node (lf 810742502202319010) (lf 909801896485928968) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 52232104534087) (lf 9224317884044176670758) (lf 52232104534087) (lf 52232104534087)) (lf 139104664395965) (lf 927841589735833654)) (node (node (lf 11879686313) (lf 1126034056657453068) (lf 11879686313) (lf 11879686313)) (lf 14564384967) (lf 3309867) (lf 7822257235954015617040))) (node (node (node (lf 9346855575561) (lf 97867339808788) (lf 9346855575561) (lf 9346855575561)) (node (lf 1126004372998078618) (lf 134153706717204) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 6376087639) (lf 3473791)) (node (node (lf 102265185861787) (lf 1126015364221583442) (lf 102265185861787) (lf 102265185861787)) (node (lf 696397) (lf 9224281848650087874586) (lf 696397) (lf 696397)) (lf 138555110105268) (lf 900809546275553310)) (node (node (lf 11342766245) (lf 738668413609689100) (lf 11342766245) (lf 11342766245)) (node (lf 14966972559) (lf 137455329034282) (lf 14966972559) (lf 14966972559)) (lf 2105597) (lf 109962102440008)) (node (node (lf 103915996995749) (lf 747687707626749966) (lf 103915996995749) (lf 103915996995749)) (lf 8120901717) (lf 3440961) (lf 7822257240352062128152))))) (node (node (node (node (node (lf 13020446852) (lf 711654510547943452) (lf 13020446852) (lf 13020446852)) (node (lf 9002857885867424759972) (lf 945846091231412238) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 14564384969) (lf 3342661)) (node (node (lf 97316511015053) (lf 16375881748) (lf 97316511015053) (lf 97316511015053)) (node (lf 4094074909) (lf 134154512121876) (lf 4094074909) (lf 4094074909)) (lf 8523604055) (lf 734173610343907344)) (node (node (lf 1286173) (lf 630578715964833800) (lf 1286173) (lf 1286173)) (node (lf 1630279) (lf 891803996690890790) (lf 1630279) (lf 1630279)) (lf 16711868599) (lf 954870333990141982)) (node (node (lf 97318121808009) (lf 76968632680460) (lf 97318121808009) (lf 97318121808009)) (node (lf 7583965263) (lf 7748542335944778924082) (lf 7583965263) (lf 7583965263)) (lf 3227907) (lf 112161125695564))) (node (node (node (lf 9740205143287027277828) (lf 837756399626174494) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 12282388647) (lf 1098987170259582990) (lf 12282388647) (lf 12282388647)) (lf 67626072694859) (lf 3342675)) (node (node (lf 10182981059645284720644) (lf 1157540563290570778) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 4228341807) (lf 7453232285785140805654) (lf 4228341807) (lf 4228341807)) (lf 778321) (lf 1144003925214478352)) (node (node (lf 86441664369572614550765582) (lf 74769609424904) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 14564270279) (lf 909835987386449990) (lf 14564270279) (lf 14564270279)) (lf 2056315) (lf 900814494413422636)) (node (node (lf 1351112876781576204) (lf 909817294078165004) (lf 1351112876781576204) (lf 1351112876781576204)) (lf 185823505580115) (lf 3490065) (lf 1117010366271782998))) (node (node (node (lf 42334217805837) (lf 88520081440780) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416639145) (lf 1125984577425457172) (lf 12416639145) (lf 12416639145)) (lf 138003407855771) (lf 3285391)) (node (node (lf 117659959279767) (lf 909818394999078950) (lf 117659959279767) (lf 117659959279767)) (node (lf 12819226783) (lf 1126034057328541718) (lf 12819226783) (lf 12819226783)) (lf 1597603) (lf 981891931351760920)) (node (node (lf 270361) (lf 801730902752641032) (lf 270361) (lf 270361)) (node (lf 5436448781) (lf 7453286337776762372134) (lf 5436448781) (lf 5436448781)) (lf 2072701) (lf 900818892459933748)) (node (node (lf 11745419407) (lf 7748434228663000907788) (lf 11745419407) (lf 11745419407)) (lf 134155184283858) (lf 3359007) (lf 6862891436130552741904))) (node (node (node (lf 1216014783430770703) (lf 90170759168014) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 138001394393267) (lf 108856349114388) (lf 138001394393267) (lf 138001394393267)) (lf 8389369885) (lf 3309947)) (node (node (lf 50029859676187) (lf 134153707462726) (lf 50029859676187) (lf 50029859676187)) (node (lf 1450145) (lf 909811792090578970) (lf 1450145) (lf 1450145)) (lf 1687726) (lf 981874339434151964)) (node (node (lf 30239724216359) (lf 7748434226463977652232) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027448523) (lf 134152364376106) (lf 14027448523) (lf 14027448523)) (lf 1720445434923302974) (lf 918836589504331834)) (node (node (lf 168228903354419) (lf 675618012249899022) (lf 168228903354419) (lf 168228903354419)) (lf 14430134471) (lf 3195187) (lf 8043735258429244735504)))) (node (node (node (node (lf 73733) (lf 7600842270470639566876) (lf 73733) (lf 73733)) (node (lf 1098981675520925860) (lf 6567788565847425204238) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 16711885013) (lf 3342663)) (node (node (lf 114908697043081) (lf 90170759233558) (lf 114908697043081) (lf 114908697043081)) (node (lf 12685107381) (lf 7305604289999667413014) (lf 12685107381) (lf 12685107381)) (lf 8523603999) (lf 810737552788455440)) (node (node (lf 85837127663781805736280076) (lf 6567671468958578475016) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 179226167328839) (lf 1125991177314582566) (lf 179226167328839) (lf 179226167328839)) (lf 16644751542) (lf 89620801781790)) (node (node (lf 11342749833) (lf 945832893064839180) (lf 11342749833) (lf 11342749833)) (node (lf 7583965201) (lf 9224317890641246437426) (lf 7583965201) (lf 7583965201)) (lf 3326211) (lf 113260637323342))) (node (node (node (lf 92919001391241) (lf 9371783753541599313964) (lf 92919001391241) (lf 92919001391241)) (node (lf 12282290327) (lf 1098993767329447950) (lf 12282290327) (lf 12282290327)) (lf 104576584825608357357961242) (lf 3473751)) (node (node (lf 47830836387863) (lf 141298385584166) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228309023) (lf 909809593067323414) (lf 4228309023) (lf 4228309023)) (lf 1827025) (lf 774708756306296856)) (node (node (lf 105014032031887) (lf 945830694041583624) (lf 105014032031887) (lf 105014032031887)) (node (lf 972891882211819656) (lf 945866983428735050) (lf 972891882211819656) (lf 972891882211819656)) (lf 69827243499579) (lf 810743601377476654)) (node (node (lf 11611185293) (lf 747674506776330252) (lf 11611185293) (lf 11611185293)) (lf 119860996235458) (lf 3277079) (lf 1117012565295038554))) (node (node (node (lf 774704907479523460) (lf 141298251169804) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12416622745) (lf 108862657576980) (lf 12416622745) (lf 12416622745)) (lf 9224371956933029675162) (lf 3482023)) (node (node (lf 84628054252200188107210760) (lf 108862456250410) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 499761) (lf 891802896508174362) (lf 499761) (lf 499761)) (lf 2031784) (lf 756694358065217564)) (node (node (lf 1319065) (lf 134151425556488) (lf 1319065) (lf 1319065)) (node (lf 14832738507) (lf 7748524314949199642662) (lf 14832738507) (lf 14832738507)) (lf 139105067245789) (lf 981883685752750132)) (node (node (lf 7583703087) (lf 7748524300655548481548) (lf 7583703087) (lf 7583703087)) (lf 52232641470535) (lf 3522847) (lf 6862900443329807499280))) (node (node (node (lf 113811198828687) (lf 945844441963970574) (lf 113811198828687) (lf 113811198828687)) (node (lf 138001528610971) (lf 137447141097492) (lf 138001528610971) (lf 138001528610971)) (lf 14832853149) (lf 3441021)) (node (node (lf 1270064574955225115) (lf 134153975898186) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1663171) (lf 7305712378589747757082) (lf 1663171) (lf 1663171)) (lf 1657395039200477232) (lf 1144003926019784732)) (node (node (lf 100617059377319) (lf 1098987169856929800) (lf 100617059377319) (lf 100617059377319)) (node (lf 13893198023) (lf 134153706717226) (lf 13893198023) (lf 13893198023)) (lf 2089183) (lf 981886984287633466)) (node (node (lf 102266662445218) (lf 9224047654872394416142) (lf 102266662445218) (lf 102266662445218)) (lf 14430036119) (lf 3326259) (lf 5829873772398985314328)))) (node (node (node (node (lf 9463472261) (lf 8043618171436002656284) (lf 9463472261) (lf 9463472261)) (node (lf 30239992635415) (lf 1098969578073276430) (lf 30239992635415) (lf 30239992635415)) (lf 16711884953) (lf 3293515)) (node (node (lf 7674638256168252850312) (lf 134151224344598) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12685058221) (lf 747687708163620886) (lf 12685058221) (lf 12685058221)) (lf 14967070879) (lf 918823943845543952)) (node (node (lf 121508719730829) (lf 639585915219591176) (lf 121508719730829) (lf 121508719730829)) (node (lf 1646665) (lf 115459727441962) (lf 1646665) (lf 1646665)) (lf 1693423836756377656) (lf 810740302842593320)) (node (node (lf 32438747504683) (lf 675616912738271244) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027432137) (lf 1098993771087544390) (lf 14027432137) (lf 14027432137)) (lf 3514795) (lf 981901280086278228))) (node (node (node (lf 756688309946753156) (lf 88520216551438) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 3825655833) (lf 801723200399654932) (lf 3825655833) (lf 3825655833)) (lf 121510733439131) (lf 3318163)) (node (node (lf 1252047979033116695) (lf 141300533067846) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8523341855) (lf 7453286328980669349910) (lf 8523341855) (lf 8523341855)) (lf 1810641) (lf 810737553325326360)) (node (node (lf 7010483411371519295630) (lf 6124994647185017716744) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 181425459003467) (lf 1126015366570393682) (lf 181425459003467) (lf 181425459003467)) (lf 140204713140443) (lf 954858789453594670)) (node (node (lf 26941189349415) (lf 801717702841679884) (lf 26941189349415) (lf 26941189349415)) (lf 5973385237) (lf 3490073) (lf 136350381572208))) (node (node (node (lf 918828892453707908) (lf 909815644810723340) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16711622809) (lf 137449960325140) (lf 16711622809) (lf 16711622809)) (lf 1810525) (lf 3424633)) (node (node (lf 119309428007049) (lf 115459526115370) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564849) (lf 1125990077131866138) (lf 1564849) (lf 1564849)) (lf 2064588) (lf 819744752848519196)) (node (node (lf 1466531) (lf 9224119709167897591816) (lf 1466531) (lf 1466531)) (node (lf 990906280989769868) (lf 1098989370893484070) (lf 990906280989769868) (lf 990906280989769868)) (lf 139105067049149) (lf 837769597188259894)) (node (node (lf 11879702701) (lf 1098989369148653580) (lf 11879702701) (lf 11879702701)) (lf 119311441748167) (lf 3195179) (lf 7527055287578597376016))) (node (node (node (lf 927837191354318991) (lf 141298384551956) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 9224227824150620029082) (lf 1125997771565187092) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16980353229) (lf 3383707)) (node (node (lf 120407194837147) (lf 134154512769106) (lf 120407194837147) (lf 120407194837147)) (node (lf 696393) (lf 9224263834251578359834) (lf 696393) (lf 696393)) (lf 136905641074869) (lf 819744752982736926)) (node (node (lf 1384489) (lf 9224281838754483224584) (lf 1384489) (lf 1384489)) (node (lf 13893197967) (lf 1126010965704917034) (lf 13893197967) (lf 13893197967)) (lf 1056889) (lf 1144016570873266234)) (node (node (lf 33538661834773) (lf 7453178238191565750286) (lf 33538661834773) (lf 33538661834773)) (lf 5973401673) (lf 3350935) (lf 7527046284777389129752)))) (node (node (node (node (lf 22541666230281) (lf 9371783744745506291740) (lf 22541666230281) (lf 22541666230281)) (node (lf 12416639127) (lf 134149948391438) (lf 12416639127) (lf 12416639127)) (lf 67626206978131) (lf 3195219)) (node (node (lf 46732801155093) (lf 801729254693158938) (lf 46732801155093) (lf 46732801155093)) (node (lf 16980091053) (lf 909817294749253654) (lf 16980091053) (lf 16980091053)) (lf 17114587343) (lf 981874338628845584)) (node (node (lf 1302559) (lf 675614712372822024) (lf 1302559) (lf 1302559)) (node (lf 44535120453641) (lf 909824992270172210) (lf 44535120453641) (lf 44535120453641)) (lf 2040025) (lf 92369916395560)) (node (node (lf 163831125229611) (lf 7305604284502109274124) (lf 163831125229611) (lf 163831125229611)) (node (lf 1728595) (lf 9224317903835385970762) (lf 1728595) (lf 1728595)) (lf 3244303) (lf 1135023665269669972))) (node (node (node (lf 1155085) (lf 801729253485199368) (lf 1155085) (lf 1155085)) (node (lf 8120639541) (lf 747682203089190932) (lf 8120639541) (lf 8120639541)) (lf 122610245066907) (lf 3473761)) (node (node (lf 118209782210711) (lf 16375906433) (lf 118209782210711) (lf 118209782210711)) (node (lf 17114325179) (lf 1098989369819742230) (lf 17114325179) (lf 17114325179)) (lf 1777825) (lf 900809545872900120)) (node (node (lf 8191210140627843072142) (lf 6125012661583527231496) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 119860459299010) (lf 945847186716180518) (lf 119860459299010) (lf 119860459299010)) (lf 139654890217658) (lf 95668451278894)) (node (node (lf 11142112670088899641358) (lf 134149814173708) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 1098999269854716114) (lf 3375389) (lf 7526956208386795044880))) (node (node (node (lf 43433863553039) (lf 1125988426924900364) (lf 43433863553039) (lf 43433863553039)) (node (lf 67623924949019) (lf 909818389160312852) (lf 67623924949019) (lf 67623924949019)) (lf 6241820749) (lf 3187075)) (node (node (lf 7969822190145161576584) (lf 134152365285426) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1548465) (lf 7453232287984164061210) (lf 1548465) (lf 1548465)) (lf 16913105068) (lf 918823944650850332)) (node (node (lf 774711505958748292) (lf 945830694041763848) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 43435743043599) (lf 1126034058402283558) (lf 43435743043599) (lf 43435743043599)) (lf 9445872513900345000124) (lf 963870386754863158)) (node (node (lf 11879686289) (lf 90169483100174) (lf 11879686289) (lf 11879686289)) (lf 119311441649815) (lf 3326251) (lf 8043618164838932889616))) (node (node (node (lf 82209907429036952849072140) (lf 108862456250388) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1548349) (lf 1126008766681628692) (lf 1548349) (lf 1548349)) (lf 6376087631) (lf 3506559)) (node (node (lf 119857371906203) (lf 137455329034273) (lf 119857371906203) (lf 119857371906203)) (node (lf 5704884229) (lf 1098993768134754330) (lf 5704884229) (lf 5704884229)) (lf 136355885252788) (lf 900827138461597726)) (node (node (lf 11879653543) (lf 6124958620587021942796) (lf 11879653543) (lf 11879653543)) (node (lf 8191291231262545068174) (lf 7453376416366379712562) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2105593) (lf 1135017068199903304)) (node (node (lf 134702322573477) (lf 90169483280398) (lf 134702322573477) (lf 134702322573477)) (lf 8120901705) (lf 3473729) (lf 7896044216647034552344))))))
set_option maxRecDepth 524288 in
private def p19995 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c2133c26703dd09be134826e8aa315142a1856d0aa20baa625c1e7013e0e92614c399012d09be13782ea8a9319ac2a44c23801a162a601c3b303e613fa5dfc21102e919b60da819a8cc307a40ce81f30342058a32cc2ed0c79169615985a48c9f07fc321464785da19160a98c228c8709c40f7463f977e13e231ec153099118ee214825b067207ac2f78618871b10a41d442cf828a0b3a085c145021503461c680d08223051408845198aee146231cc157000d18de0a38c288bef0934601410f828a043a086c145021915962b985648a2b15dc28a40838292020a03fc14900fd13b62bc84ec819b051c06640cf828e033a2a5c5750a9515262ba85488b9b190c2e6457d8bee15f22f7c5f70bdd16c62fb85b08b7b18dc2de461d8c9e18722f1c64f0bc5178632785e08c5b196431646298cb218a2319c66d0c6517d633685f48b77191c2dd45ad8c8e16b22cdc6610b3512a632284a88c0318fc25445ff8c7a12a22c7c63b0951160e31c84a885a3180416845818bfe0b42000c581000115f62c7800089f3160c00041238286048a092c143024902060a48080824f050c09344618afa13e2144c28908c117160a485c489e315e42784675881a19d204cc1510131024e0a88092812f054404b409582a2025208dc14d02350cf6177833c827f052c09f413b829604ea1d6c2f107590c4e176831286230bb418843af85e20eba1d8c2f107610d06177834081c3053c07040db829e036a06ec14f01b905c60aa8170867f0bbc19f417382aa05ca0bac15502e9057e0a9815e82bb054c0ae416382a6058a0f6c15703d904e60a58138827b052c09e455f8afa157a32bc1eb0bd60672301c2d10952195c30145f98bf20b42302c2d10c0a180a5fec1eb033e17ae5fe85ea989304a40394c4786f60c52622c08500a5310e19c8bf7075117062bf84c1097a13342e0832e8b1316240004c418012001a61fc2591799019603e8064987b005c0034c3b88560e9a61cc211079619da2c3c587000118be30e864f0c5d199632386648c1b18340b64c37884e2f065e08338986b05b4619c58b0ba530c6000819f0bb2161a617c129018d304e09481048bbf177c29a85f70cd12fa61878609800218243308582977f198460947d7825201e233bcbdd02d9171e1e5830e8b7f2fa40ce45a18fae1f9403087d08b3f0ecc60e40678242019c0008bbf0b3d034601081d100820342167c1250b8e19dc2d085bf00fe0b3c0874c2d872e11ac26244ef8af213ba27cc4f908e6157a08ec14d023930ae2038499072613122d2c1430706018425485a5024d30a61fd80af019911862ba846097c700045f180ec8bab17540b546718ca2169e32185a68b8b07541c7807e8223119c08885c50a9514660a382430806146406645c58ce2190c2e245cf85da13222ccc5990b9d16de1ab84de8b6b09840ce45a38cb216d22cbc37b09c514662db85970cba1462068c14701a2020c2da86590b4502f605e80de82230a3408845a5984e18e22cac5950b49309e33b85c697970e945e581e682c3054c0b045c18afe061426745b38b8219b42d9464d8b2a1932612c57f0af61432611c01b000d13c60ea838f09e119ae336866a88c311842a541f182ae09c40f84c218752188e00086230c8e16225edc27101f917562ea8bdb0619307e10b85d0983b109c1d34c1b84ba07a260cc57b093e1312608cc0f18210c5617683148ceb0e5c19745fd853204660a681188ac712a42b186750c71145e16885170bf9305e0a6829305720baa60ac3ad08992e9617182d51749304e304830c975706ec5d544b1896212cc17545fb8bf60b42608c1750329303e0a98155032907be0ab81ee981b09740f546578b32191228bc5170b27164c32b487789521704336863a821721dc08546418b2e19042544c0b895a0dfa604c2d117e217e433ac6770ce9301e19d844c8ca72cdc2148b328be319b42f845b98ca616e2427c84f109a0baa602c1dd052e05640d945f38cb217ca601c29703ba0baa06cc14f01b104de0a5813690ef171416885970c0121d643a887705d530062b684e49187230446182ea97ff0ae41394bfd8c8e176a5fdc343066d2fe61a1833497670cd45d9819c81bf053c06f4bf78c2618825eac3d117aa0c325fac6530b3d159e2b984870acd161618586090b0a184419a4bf38ad214425f8c5730acd2fbe27782d10c9a193c2ff4bed8c42198e32986628c5719dc315461b8cee186a5f5c15703e12fa65d9833697572eac5f345af8c8e16ba306c60d06152f9e0dd819e97cb00445e9cbd300022f8e5df85b88b2316442ef458d8bba162e000858d0b152f8619c8bdf9766067a5eec5d5061e2f6e2c8860e8b3b19842ce45d18ba205b25ecc57f099a133c18b8177061605a4306c60d0c6e174a5ebc30f17ab0ea432fc6090cc2187a309c6530c2516a632f85a897a704240784bd183d22f2c1d346258c6e18925e7c6470c452f361d481eb1797189431b85ec9793042400880a88ba317442c285e703d52f1e0f385e70b0a17440b54bc58c8e17aa5e1c337178300043098bbf8ca6161a5dec08500e92eee0d084d89773185c19c4bb782ae2ed617884c89767177430bc6370c2d2ec619c830f175218425d7c25b03d52eb60d0819a9757175c2c285d102d12ea633086088bb3194c2ec4ba78cc217425d2c1550395) (ReplayFast.packedGroup 6 0x1ed426443898ede1dc426441a785ca0b8417382d905de0bc46aa410f82960534080810f113e07bc0ff8898821f052c0a6810111561ef412e810f034e06742ec88730022161a0d3c25d02960534080884b034e06bc44c42cf86a20cfa0d3c84b02a2052c0a6882f1016208c02a848f056e11741a1835111462ecc6578389059d043e0a5814d020222ac12e87bd034207443e086db10960d4445184210a520a2c08785c30bc2069a294c14b029a0404455881f0a5220743f188988db7053402086d90db613223e0c1a102a2053402a884b008a010440947bd8296053408088ab0f821ef40f7889e8f7b05440a5814d0202053c12e87bd0f8e35443ec47c185c2052c0a68101115605443e087e1029e11843ed889f04ba1ef43e38d530fb91f6e170814b029a040445581510f821f8417282e705b2055c6ae88a5084e228c3e5c2ef09911f060a5814d020222ac0a882e1029e1f2c3e087df0fd614ac3f487db08c2354c3f347db829e05443e0814d0f96052c0808d510fb535760f78461075d1fb6177863c8fc70b840a5814d020222ac172815105ce0b6402a8d0f06a211844518427075e22923f0c7e10a5a14a43f147e18fc214bc3f64d5b831e057a6acc51b0999315628d84ce861f31541874d5783760ba228bc2430806145a6aac8a5084e228a6a9c09d10e5354604d8872905317fc40dc62d07a51fd60a5814d1052039c40d4595829605340a787f101ce1fd22c0c5950b01353e1138bea9a9b0ed452a4d4b84ca07ba6a4c49107e1351e05f849d027531de04a8c77012d33b60268cec9a8b0c4c1c983149a870a7c0eb81b29a830cfc1c883409a7f15342a14d3d85e218f269dc1ff0a0134e627d82510a0134de0f7824517d5335e15c816319ae058269ac3b5074d34ce136822517d52fb621383a717da14ca698c151029a006c0284d2f8296053c1f780c29a5b15a42714d2b8796030a694c14b029e08bc0604d2787a2085c5e64d2582ee134a691c151029601ca690c15102960dc40394d1f8a3613f268ec2e505c20b9c16c83b510b5346e28d84d29a33001468bc0030991345603888449a27166c27c4d11849a09140b94d0f803606bc0b14c138252304c686c0fd1a1711bc08e4d0986520c42683c35f17d1341601e8037080e0e6c13e4d0383c2076403a4d0185da0bbc1c9837e99ff128c09f4cfd881a101418941ad835a06a413d4cfb86e20cf267cc31509d314242744cf786ee0cf225ec3d1074905ee0bd80191906058425e8cf582e60b0412282da99e70b2c251813c99e30c4418a8cdd89223372677c49d193531ae2138c6a99db11e408e447588ea0472675c163049a057a674c1c702e9339e0af829702c133961f780c499c705f40b943a9884e0ea2621c4271885338624984990761337e0c2817099bb101c60b4cd7848e335a66dc2c3017e336624e813e99af0774148827a99ab05440a7801902f600da669c27501f9334626c84db053611dc2af45b1893a04e205bc0b7061e16c43074ccf893209f2666c5690a15332e221833e9993021400b859700a2331e14e8118819b026c1fd80cc998b0a9411a85fa847f08fc28a4cc3882e095c0704cc1880e10540624cbf882e037265ec0dd078a0f241f48469076132ee26684f509b132e62738c658592138a616c46b08e20eba453c183043a05ca16dc2db114d154616d855098570b6c632443d85b610f2137c2db04dd305e16d8c2c8bef0b6c61544c585b617da175c2db182d09f616d84c484f70b6c175420d84f60b4c13e420b841a0b741054cb782ae132265acc7903d532ce24782b70ac532c622380fe995f017402d82e8994314f407d853e990f021401c4c61821e17142ca85c2988b06d45fe4c258486100c28a8bd989de193432d48b7802e321a457c11900a1170612e8bfc8b2f005c622457f88520e9a2bdc35f0b0912f600c84bc8983048c254c599095112f60bd815e85b732840da857f098212f426784cd05b61704197818f0af60d644578bd9116d0b6e16d857f099e32840b78c248af715ec27142e998c20cd216dcca10af60ba416d85970395177e2ef819e995b0bb4655c15509912ee65dc85dc99530cec225416b986605aa653c00b0af93296005858a8cfb193433e4ca386a20cf2650c57b09c9327e2348450993b10242664c9b858e04f264cc03504a60382304c6090615325e18b84d0992b076c04c4bbf836a2efa649c15f02c206840f985ea9923031c647c0c108160382636c21118d932362c6819c8ba306ec2e84c8b857a09ca644c28f04e5321e178800681df16242dd80ee914f0a5c0eb82ea90b7216c42c82ea914b229c45282ea98030714600426783fa099a642c1a102bd320e0be8170990307fc0f64c7f831a31f6100816098c3318430c4c7b801e161a63ccbc50b11248e0078015124531de00b803c8bd706742f581e898eb00545264bfb88362fea639c41b07960ec221ec435087a1312638c11301f931be006858898db07cc0f34c6b867231a65fb83a698cf00344a7417f838205fc0b84c6581fe053408a84c498c7188c1d24c618b22066a168c5cd05a1317e2c9867a8cd706ec0b646018c3a1802324c66b0c91317612c821117d5316e0ab85ce98b306ec0cd455184de154262bc30d18ab197c1d24c538b1617b40f34c518afa313e30c8334989b00342be456d8252)) (q (ReplayFast.packedGroup 6 0x2dac12d8da70012003c642896a9bb7146c6664dd982a6375e45887ea99db362c6c081f30a8e07a467685329bab05546e9c2ef000d37462a684dc9b9f06142684dcd86060bec62b4dcb8a9a136232fc65f061936ae5d48ba7061636ac0b44dc58a9a13f26decdc507a236f46314dc9836e180a052c145028e02926e3c4050a1d239e5a88b2b11ce33d2298c5730aea14c26e2c30305f612f26e1c42b022336fc215825f02220e9c1d983030cca16226e0c1f30a8e347a088c25f0c42189c2dc86631b4a14cc2ba811101e136fe00a87da990b195c0c78c849b03146c27d4abb96de2aec6d38b508ccb2f1433281e91b0214ca6dec2f719a9268e65189a29b77063c1074db988522dda6dbc42b08522e526dac54d09ad025e0f080969b670d0c1824db1884e34d26d7c1ff1a1d36b60d08c8c9b2315346c84dab82ee325a6d4cd0f041e2f1e0f98177178d369e12d8cb49b23140427e87e71b213696009857c9b4714f42a182bf04e5368600a857c9b3f06d42734d9d889a04026cdc17d02bd35be007858a98d3048407947ef885231a43f74cb5842e32d263dcc7b0b1230842dc8bc51add31160c28c449b330f2c6104d9784ba32d2315c62b07a9163612e858c9b2b109c3edc6231a6909de16c84b905c209dc3ed4d9388522d626c8c40f0781363e28d8d8b09fa11cc1e04d6d824235b42c44d8d8026162a6a7c5d90342353a340cbf1024e16662cc86809b17146c27f4d898a36142a6c3c4ff09fa153c1e04cf984ba2b8a67acc8302fa058467a815e86f70dec0e38cf919d1361610181629b03151c6c04d8384b6097c58d4d8183e614026bfc5d918f530d610b8c349afb0fbc623458d8b1a2f9a6bdc25903d535e610b8c52990f004c4d4435386a6321a336c1a10cd935de214833917ee34d26bac107015135ce224833e98b3162c62c4d71810a01426b7c0f3016607aa6b6c5bb01e535ae16081ca8fb334843ec4cfb84be2dc23ecccfb06e20c443ec83149ad311342a24bb186be2ec22cbc3430b2d359e12e819e814705140a380a29acb02cc07946298b2619221ddc6290775269e00989a69307004c4c14d63894204ea2e3c3590b8d260e00a8982897b32bc32f84bc8bcb16a42f24d538b16096c6a94d61802600544c9459d876a29b2031c59d00c5357e20684110e19357600a8a489aab005452a4d538bba067262cc5dd18b13546042804e9a9f096c0ce4c4582e605c41088c449a8f084467fc41b179933c618e830a99db17bc3344cd587a218fa667c4290f791186230803a998b036401b4cbf83b609ea65ec429196715f431383a2995f0f4418640d981b2037420a803a993f10141e044ab895612d41f84c99809e014c23c8118896309ec25884bf07e1321e1aa827c9853124c64f4bb398d20cda4f4c341067a1244235844e9203013c6148056914705340a8804e905f0a6414b882f05be0a6414b8097009d20d6195803a90670b24286482f80ae0e640274827857209ea411c31d0619207e1498118903b0d046a08cce90330aec0ba4817896e12ec1e448138ad214f20c0c18102e5202e24b8138901327a44f3825b13c9201e028829d00a506c6163813e835706c40d5827a8feb10a412d8bd08fdf10a419b47eb86de0d04678833c8fd3089c0f647e788d211c419f434d86ce0d3419e47e386520c4a3f0c42917850f1e1f78312878b0f1c25a83c48fbf084428847dd8a3e142a3edc44f02011f6666e83408f9f0dbc65147c786de34223e0c3d118c51ef631183a68bc305242f04517828e145a3dac41119791ec60a18cb28e7b0a0466240d188020342088c28d022101fe0ea807e819b08f4066470d802e321a374c2c31a8d1b9e14e8cec8db70b2c67f417b99aa05ea363c257197d1a8620a8c9888c3094c06e445585ae0b8c118407f871e01fc338846088a7115425584528cb708a40f6464d87fe14522fdc1d7039516560a3823d0bf5083e00d81af02bd05be0ec82c102de072a080c20f07120404107859502960394386870b099117860ea838f17dd1656107814d0dd21b9c264420f82021654074814b029e053407587ef041e202412184030a2a05340a8814b0f86196c32684f1100d1656107810102a205342ca87f50806090c2f087c70a2a196c32684f11031192612184030a2917860808595041e1fd4121840301ce052c0a887cf0a2a196c32684f1104d083e28d81a712020b8425c855f0202083c46f825f0bc210b447782ef0c7a22f22f0c151029a205c3ef883510660a34233854b03aa0e3c32484ee841f0b8425c855f09b2135c0ab82e505c2130c25c84c905de0d5c0f781af041d177e2148c208b8716a400041a78ad21512087c14b029e030a080c14b029a04040878d3f1151043e0a5814d020222740a5814d0202043c0d385c302a2052c386873d0d4201c42ef45c38296053408088ab021e052c0a681010b85069e0a5814d020222ac0d3810f0b8713242e181570e66097444f45df80b6218a2e1c1510296055444d80710376218a295c3e7076114a61bb8340821f043c0da814b029a040445582e705b2158429481cb02aa353c44f825d0bbe069c264452989c2348a087c10f0296053408088a888c30754277410f821e0e24087814b029a040445582e1029e097444f81570a5214ac26486c70dd21ec40f7846110e602743cb452982ae) (ReplayFast.packedGroup 6 0x382c0b9487f8966052c0a684b905e2112c07f41739c3612cc261837f033238540be8173044e34b442844b1868616fa0ccc14b029e0664258887584520302258c1510296388c0cc80711a460d640da88811c360b940a682e105ce0b640a78c231b3a030406180fd01fe08441e5825908362f844618677119d066670d819910a212c46118d9c89630b9416c823105c20b9c70f84b117e5214670e8e1f1c4106660cc8881118238540d082e50296053417082e705b221d443f8e1d01fa03fc12c841b033a16fc2ee83430b1634c4008885090ff066444882d905c20b9c17288751c362314440814b029a2f6c44d8e1905e232f446441999c36388c0d0815102960664467887f10f61774468819a90f700542c541999c4622040d08151029605340388073036a0d645d6810101fe096470c82f110f606646d585d690f7224c44e887b11ae32f600a83d1076a32f25d6c4b309722eb4611844c975b106c0a5814d01fa09645f08893175a308e1788e18975b096420d8e1711ae349c46548819c4605440a5888111a306d40384881918e23445d685d70bba2e9c0b48177110205440a78c230b1621040048036901f308c440480582960534407805b1009389618b86089c47386c25984c306fe0b642fd84e69c3b12cc17084b905b23872710c4b305c212e416c8275089604026cec4b305c212e416c8d9c9c3f052c0a682e105b232c46694e1d84f211440804e1b85da386631e8e149c2f12cc25c844d04e2112a70ac2e705c206cc7068e1382a20534708cd1900a12ee65dc819a9c1f06542684d9d84e636726bfcd7f0b69383617382e105d206cc25c84c30fda0d5a456c0150026211a174c1af05d20d4445c42e983420d0c25984c309720cc41ab81af115a32b445888b51c16219c1bf835f1b3e0ba2705c1510296071c0384d578836096408048ad8972130c1988357035e06841a182d91c1617ec2738359115a22c46ab88669c17348c1a184c309720cc41ab81af03420d6470581b505d222c2705c151029601c20bcc17902e538260ff84fe9c0f103c1d64e0582e607640ba4e03881610441d64e0184c237fe12e8acc9bfb1014239827c9bf70b0c06281389813122c2b981d5181137e6062813a88630ccc22d858f0c6610c21b1c30906c519f633e85649bef076401b46b58d7a1ac635886b5000d37d60ab815504611ad635781970d651ac635881970d691af635d86bd000d37ce00c815e997f07740d94707858232fa0efc1df03651bfe3838705000d19be37e86ff000d17ce33785f303f11bee37c86fb000d37c623d811c9bd313fc14d84fa99db07fc6764de7876a029205ec2490179379600884f8904f09144134de38a9a34fc29f849508d211326f0c1ed03de091c1754dd9845e05ca6ebc469092a09f26c9c9f9145210b45184b5d8ca62b5c569842715a1194e329842d08562cba56fcadf16ba2b842168b5495bf364c215842715bd364e6c98ae299571f9c6554dc388d60cec2284db783fe05726d4c229018d369e53183b516b5358e0388d6300e935be1d987ee99db335c0f740a7819200340534ccf89b6135c14f84730abd32ae202881c990b11a4202849104f931ee1c984cc98f30d1419b4c6d857a09d260fc3970999300e122824b09f92fd6118851097a3083413a82bd01fd2f1e0aa815316052ebe63c81e89687126c2a24abb84be2d0a3a6c24d04a2134a3a4c7470e920c243a6406597ea0192501c25d17a1169624685a48bc315e42f047b18ae61ec245bc155116d26ee00b80850075268e6eb8b1291cf0d6469647e382c62f1c0af47e18376307a3e7c29104e51f1e2a6853c859f0dbc18a41119b7a0b3c0888013001e0c0c18087ef002a29e417687c7195637923e3cde3162a1de44dd4111822205542e78111059e177c593863d164e238c6ee45df999e0bf43f041118f8e0b3c08882ed0bbe18f43e745df8bbe02ac6f447cf962a369c58445df9b86146c1678c6d0bbe1f3c3f189631b4e255a3f1c18f0652134a3e7cb0f1b4e2c6a088c7c7059e02ac08887cf1bd232145a647cf815637a4593411199da36dc0888b948f8f1f1c0aa85cf11ce1f1e1678de705da31ec6f0437182fa083a167cdef1b7a0b3c17783710026003c31e89090f9e25223bcc2171b510dc6177863d06e21f2c6ec8da7115a1faa1b8cb131b4e2c1a167c2ef19560bbc31e87c706020bec181801306e20e941d383cb08361f8c16789a486e30bbc07180ab0c42189c2ec85ef06e2268c3f183290b62132437e877902420d444be49a396262c1c501825b17cd0dc602c8df106e2085c5d747c78156078c3e383cb0fc62aec28d850f0a160b14118824718a90dc64d18b1306e227fa3e3c2ef0c7a00746b7851b18061f1c5834c039af2300c6314df18fb22c1a6b7c0ab1ade2aea6f7c2ef195537b60c281729bd706d41ac84e69adf1f1c4a74c6d96b2369c5bb45df8a3635bc2ef8ccf0bda0f2c1d9850f18da362a473c15502ca132400288e69bd3146c0f185df199e0f2c1d9850b0a1e362c2b58245046131ee17684290bbe0f2c3f18de918f6096c31e8b189bd325546d389609bcf02ac55d4ced8852333c1d98d8b03e635e45a9825f19d93796176863d1611378e12d82ed042e07ac2f68625074a0f2c3f1863d1295378631e8b309bbf063c00c81609bbb001467a4c85842e))) (q (q (ReplayFast.packedGroup 6 0x21aa077c05510ea0cfa03bc0cb00aa01dc17282e105ce0b642be8627067e106c221885b1a6a211a03bc05505de345c174405580ee032c0a8814d02e601546e8885c80ef032c03b834502e63744477407780ee032c2db80ef02e6066407980af015a15f430c827705a337444544277829605346588bdb05a2175413b80fe85a3348c1ac833511d903ce16880f2833305340a783c90fe503be06580ef0afa18640b98dd111b223bc19a833706b2106c0cc8101036a096461840ef82e603ba1e4c151029e1fdc02087be81df374443840ed824203b46ab80ee85a305440a5814d05a2200c02087d085a305440a5814d008e01143e14077819605cc6e88077097e12e41e488ef1b4a186463c841b08520ebc47b407785ca05440a682e105ce0b64259817305a2015442b884f02a2053402a80cb097e12e4299884500ee106c2148859075e37441e445338b6e35b42148d3d10b112ce12c810101c620b40a8814d02e6015431e884c85ff00646ad42d182a205343e4885281971f140658e1c8283109c5e140cb81961f1443f863d116101de0a8814b0afa30c430c81b506720d6403b40f382a2052c0a688251002010c3e640cb85fe03cc0a8814b09661f1470e887f0a66032c436863900e206d40cf85dd0282203c4204141803222e2065ce1d02e6004c1a28c8d0196224c3e940cb868a038c009815102960d6406585a100ee106c0da8bdf18f1032e61888370b6e05440a58141029e068c0d2886105a201043df80cb0fa10b462db814b028205340a788030fe6032e159848d024a032c16847d382a205343f2883100822082299c7c502e612cc00982ff0a6606d40dd819906b21f4c1a28c508fa7231c64188b88f8b111407945b9863a1822299c013186113760a8814d001200540288846896703cc22282e502a2053417082e705b205cc70e887f00aa18f442742ff84b203cc5db82fe81df048407742ff820212cc0a5814d097203f4227406580ca161a079c4bf05ca0b8425c82d904ea03cc17f820907921f4c26e88d9029a053c44088a9110e042440a87f1013e204226ec0f31c26217217fc8df01e71f5417082d904ea052c0a680fd05c20b6413a8151029a13742dc80f31c22214a079c88101e6212c428889881e705440a680f31c22217a079c2f10202106c0a8814d05fe068402a80f3033e06d43e285ed0cce07a46e085328f8b106c2db8151029616f46348d1481e716dc080841b029e17742ed85bd178a03cc60680ad0b161aec62042ff8b6e040420d814f0b6a195c2ee85bd01e602b4059858b0ff61ffc17f83ab0ff916e60a8814d11c2232c42a889f00aa1f140d08d7f107d137617082d904ea040420d84dd11c2232c44f801304c22f4c43e44dd9c3a040420d85b702a2052c26e88db113a004c12f8d6d10d2348446780730b160d642c385ed0b7207ac6b28be889bb040420d8881111622ac00984dd0a8e14cc2c5866689bb004c6d684dc911700fc080888f0342222c2da8d8d0bb9223e4408101083613742a3888f007e222a447c5331b1a199a445c881083635844558bd31115220612d825d115516de08785b7112a0bbc31e888e8f8b005c44087c48b6f0cc40b985b7112f225c26480031145225e00288a291270d6462845b7821e224c1988173112e130c25c854d0b6d224e1988e1d0296053407e8e1d10fe0b8416c8cb704e90fbe0a5814d07de03fa440ce0d1145214600d82e890870d64712482d896612e417782f1089920ae423807d10c100a66898028901b0f2c31f4805986605a23e2c151029a005c02845a18296053407f410f8f8a043c080814b029a0b8416c80ff04e5043e3e2810e888b0bbc65b419982a2052c0a681990b42111441680411019111602d805f10550fbe22284490fa909de25c84c304ee0d5c0b9814b029a03f4428853b09b909de174801b1165043e20d827707de237440282e9021e0f2c43e8009076a32ca174c151029a228c1748050900b09dc42a801307de237420d814b029e3664061427784ee0fbe0a5814f07dd1f260b9805487df0fa4061427787de09dc47b45d59842162c20d85ed1af604021f7c27707de052c0a6814f01fe030c20d8887002a36621f7c14b029e030c13b81e31152052c17082d9029e0f2c13988d90182040412d8d4684ef078c3ea814b029e09dc06080c30a0e0f2c1088d29100a0c1c0f185d511920fbc3e488428bab052c0a780c101860f2c108888084ef052c0a780c1045e053c0a581e304ee030c1e580c10422146c4028307097e0b8426182d91b3a09cc3e581010006106c449832f07de17545e6889b04b62302449c00305ca0544173814f0072224660784d2900b20141778d2f0c7a22d2402c89104222012448c14b029e0302402cd2f100a052c0a78d2b11c612cc25c8881114211342148c3f020122060a5814d01fa03fc12c8cfe90eb106c61048059a5e23923eac2770fa7052c0a682e105b2334a13bc4b304ed0fbe25f82e502960b840a780c101860844117850707960fbc46488e50baa00641028d868bab05440a78037007205dc18b85d48f93239400e84bf09860cbc18e8d250ba91f160a5814f10e906660a8814b03321f243e280470f9a01843e947c582a2052c0a687c500c21f0a3e4c14b029a011402e8043100106660cc8043100906660a8814d0faa011c3e441738332) (ReplayFast.packedGroup 6 0x371a17dc30105f61612413c2d305be072a412c3af075a10cc1ec80f2904307640ca82d503952076316867a902b148410f850e90230b7c1718206901f0224039480d89260dfc25b844a86530ec419483ae833307bc69b81988f930b2c3e44541897204642378540900702e409f463d8c7a06ca400c56909c90d8e1c283628fff01ac36d47fd84a6065228acc5f0a291fee157848d024d1fde26b8d4309b51fce6ff8aca8fe30bc417784950895020627886710101015602a8c808fd7004c3de43fd8a3e03ca11fc3fd047d1f961d0847d10511f5612b841701bd1f4e15e813e8fa302e43e4c4a302751f0e238839701e50d8e242836281030e3c040479f87ca0ec23cac28f057603ba29ac535033e15840da84ea8d7f104c1c980f2803f007c35f86828d6b000c35a478387d60c5238dc0210e351afe01186be803f007c01286948ebf24f449d89390f8a24d23a7c49b0a791b8e1f180f2816302c43af80ad0e1102c605780b10ded19ce36e86e506121b8232bc09f01361b8a2ccc1230b3215922d0c489091e1eaa2a9c157041a0aec25f455184be2eba2a7c75f06121d622a5c1d9039514ce2068407075914b608b8313062212641b580f287c70f8c18a8493076111ee1c8805288ef028404f86a888db000c3b780e70df5115e20a84cc8887077460744379bf604f221ac29504e9045e2d08153022e11dc236847b067e0ebc22187cd0f2a10d4395829f0aa6054c2a84435822e11dc0a9800308f611b41d784430f9a1e0c37181a1008e015c4d541178a66054c28084570f9a14b40a98533022e140452a84570142153c0ab83af086e10d4106855d0db1115e29985010f3e2eec395815702a62c8c08b8a550a5a07d40fb88bf11760554586854f08ae152c26b834f0ce611ac61683550f2a1f2412c87bf0cae073410a86048abb055c0a987d0822f11bc1d784790a6614040a9855d0f9a1e0c3ca8345135611bc23c833f02ae054c08b81150fa515762378479067e14cc28081531661153e299850102a62c62296c54f0a5a1f0a2a7c53302a611dc236847308f60cfc3a783af0e961f342a7855d0aa32d7439681028a5b14cc0a985510a021d2c296846f0fa91f4e6d18b5c8a5b14cc2a8874b0a02054c29687d30fca10d43e647e58aa214cc3a5850102a61f523e9c5330e9614040ab8153041a1f4c3eac3af0f991f4e0a984370f9914b629985510e9614040ab81530e8a14b43e68435086e1f4670087528f9b353459a475382ae054c5928d8315ad14b629987450daa1d4c0a9874f0206150c074852d15ad1f260a981030a862d723e2c42d04c21dba221c53308851f0e29985a108861f0c5bc8c2d0f921f141d747c982ae2d9c29984b7096a054421b820d16fa2bac12f87448f8716843e147c588e6135a3e1c5330b3a1d2a2dec5dd0b7a03c23a0c15303ba1d023dfc1530e830a440d9472d82ae2f42383c38306660d82358c291020518e66b5873a8c3f36e45bd455995ce109c57445338ab216846c085328bff17fc4e5825b134117fe130825d133917de02d86d28bab055c21e8ae88ab3055c0a98559041500d601a8c0e8b6f01040218728877711f41d083f5077617fa2d0c4730aa311c426b40cf803a033a299c15302ae082a218c47f070610c226ec15702a60b7c17182048483090428a408183aa0202262c2df05c60822261c129018512fe07f829304e912f62f3861f189512e623d82a1023112ce1d68c290761110e2ac8500887b2c0412e8af0887310e435e85190ee910e621c86b1032e146439644398d6614643a043ef863a12f21e4c35f18850e8e5ee816886df0e4c696434d869a10e4079405580aa33b21a9c0550e0d0d4602a8dfc8653015465542e980aa2072173c0551bad0b9602a8c8485c3015441342db80aa377216cc05506a50b4602a8cf484fb01543f541ab80aa06aa0d6c055035909ee02a8d0484ef015466e426f80aa335a0ccc05505b505ce02a855082a3015421e414f80aa09ba0a6c055182d052e02a85f6821f015460c410180aa1312079c05504f903be02a827a81db08a45f540cb86be1822064c0c30492038203bc427066d015607780550196055c1f7405581960bbc264807701da032c02a82e105b2055c13983110676040203bc0cb01da348417780770c7a219a03bc317019601541a888ad068616dc064857d0c0e0c1417282e105ce0b64090807701e604244278d3d1a3903ce065805506a203b4690832905de05440a5883b10561a1c26440c982a2053c064883d01e600e400c889881e7032441e832901d9032643980ed0b6e01540658d2110c60d44425807d05de05440a780c90d061322076c0ed116a03cc065805506a222b408782e502a20b640a780ef000637d401c8037062e132c406850e81e7032c17784bf05ca130c173832f01e6132428d889081e703b445e40ef8f96032a076c7ed019712e4261805506ae383444b40778b6e16242dd80ec80ab015400984dc80ab015407782e705c201dc01f85b70196048407987ed0365032e06580551ae622740a68443020209646b98172829b032c02a8d73029905ce6d682d0829b16dc16c82e105ca0b9c452833d067e106c0a683d106de22820a6c57d0c4e0b6417082e505ce22941d183b510e503be0658055199603bc67b886e81df015419e836f00aa16dc07783d119ee)) (q (ReplayFast.packedGroup 6 0xd6345803502aa055c24b84a30cae14f415e829504e604b45fa468d803e1a2438d86ac8d1714842678145848e051232bc4970946151223bc4770cae1b0233cc3b507dd19ce20684d28b0300d42b48600808f160402387288c6b055c645462d88861342315c0f701ea1512300c15509ca138c1b682c70726072c0ec84d08873000c21c45b78886136a023c581008e1b422d0c39b099916062d080410b01168634280450dbd166634881e50d250a9607b82a48b031a5c023c5b7008e1a2a2bac1dd09a10e1624283848acb1a2c01086ae8a9305540a981e1005e065229dc52105be303c26844c1808a01fa253c1530fed0a9607a854284c70a9413144a582aa0e5414684e6891708542c0446d8e0e116c3004467803a0202231c36d09cd117e1b681c3011601d21e1c15502a607640ca880f0395017e1e186f300be1a1a1e1c06100ba1a321dfcdf506a7091c26742ab8722135a146c1db0395047e08f80b10d55054637980af0d65053612684ce828b148428740358ad200d2050c153166900d600185270a22142c29080351a5a02843848713090e15cc0a2870507ea053429d86fb0556159433f851f0926045c14480f30e020e041ca845f0e961a1a0a6c3f50e26121c0ab85270a8a1c2c14a82b904e611641d08df501c610bc055881b0c69051669680350a16045c279840f028a0ec41e14145881e13cc08b8493102e03ca050cd2d006a142c2908511022e131c2938801058237d405580c3082e05340a280a1092603cc1b381510f423054071859882a3030c29084f30f690286288850b0a4200d46968801058237d40618417029a0514055811702ae149c2a283b1052a09cc0718599014105361608df50156045c0ab8527070203cc2498545052a09cc1a980e30b321ee41c786a6828b1444285852110020b046fa80ab028600d40ab8527028a151414a827301c616643d587b30f720fd422c85790fc905161d983ad0a1614442908801058237d40618417015616840a18d2d006a045c293853b09260a240798367089a038c2cc884d0f561ddc3dc845f07ea0aa42bc84c081f3118c22f86de81431e8427983c2806b142c2908511022e149c29f853d057237d405580c3082e135c144803501f202840a68151028a1dfc3d487110f220fdc184862d1075054636686e5029a19cc36e883b07ee18b207cc15701f211b20a6c4a50299051601a81170a7a142c28885210a7e0ae46fa80c3082e135c144852708ce02840a2814d894e121c245878b0ef50516285853f0a7a144415c85211bea030c20b84d7022e0a240508467051a051401a85730156149c0a6883b0a9219e20a6c7090e060e1437e40a182ae053422087cf09b100d608b853d0a161444290853f057237d4061841709ae0a2405581570f561c4c3dd87930912050c2ba885104e60b7c13f828f05261d543778467070a1e041cb803502a21c8411d80a10f4236241df438587ee0c241c2862a90a315d408b82890f26110407c814d01e61bbc3c0838108ce0fdc184862b8c56160a426c7010f1216662d082b70b311ec61ca803a8f171e2c381879307ee1ec23f4c36d01e511b6149827281d311b407480e50e1512d62bc85770f6d0eee24b82bd01f604f21abc4590775047e08f83cb016202cc35c4159896a12ec1ab410188d611342578356809b0a5c080815905ae0afc16581b3009a03f22dec46b092203ca2b3c54d1b0113d62358493180d089e27a856682eb1fa41138174843b08ac10e80ee8b6b16d413085bc82c721441768aa5000a21345548a9702c6377c63f81ad126e0c7431f83cb0ae23622428c851155121360078013126e21344ca4851952e28cc00a82010406146c1778aa7099e05640c484db01de0d0c4498cb8909f05dc62a484d9b762a5a425c0851ac5211e1638cd8908b28e41da8ac28c5b19ec31683d4908312b425a8ca8907f09a429f483d85da0bbc035837e903b01a46774819857220623a5c1490c8111ce2798473077d081e14d8206813b026c04e874a8b3b16745bc45678562159a27ac81d07a5081e12884f5040d20ee15b8564906f101c64e4831895e12ec1f8482d8926125c03c417597d638140ba8d110f291e7e1c9839b00e506c6250806f036116ae363850e814710fc3cf4027828e052400680a3004e166c2d5482b88f203ca2e1c82b10f2170c6f3482b802a21e23fac42714050f5e1eb80f28fc70c0418187ee8beb124422845f384ba17aa17dc92305f600242fa81af1b350f1e1cc84da85f7248c69e800f002a249c2f98015001e2494491815300120bec6e9892c85f717d4491800f002a083c0d7882b125200243bc87e3123e084417d892b078e1a8467242fb801e00544158929124600242fa81af0fc608443bc891f1a1e07cc67587f5124220b448b835f05f520b60948c8f185d1fd618187f48b8f1f5c2e38c2e9057248c007801500120154498473d8312057a2fac0150026003c48345f3802a003c4974219885610b45b94179843205e22d9c4bb181501f624b807d089e114c037846b067901f624b8c9a80c701f403184f8810f04a404380ef029e31c2043c1c3010e01c21f3c3e707620eb418a8d45092611a467e80f284c70a040f2873d0bea098a170c28f05c1033604d8287019a16cc086428989260e4407940a1851202842f942db82a60b6c2644829881e) (q (ReplayFast.packedGroup 6 0x19f427841db83ae076c64c426f83de09bc0f6427387ea09ca1ddcde30acd089e243822680c7002c031410b856e042a1b7c2ef0c890d362078472850f210414342a5894220f2146c2c310050a2e16187d08513124c6e1428788d60a22142c40d0f850a062e188d484f7146c6f442638a1e126c28641838406156c68f4097830614942674033873600cc04b423d8a2214342558831093a08ee20480f281cb06d46b34093840a13fa02dc25b186100d639186af013e1caa00fc569012600d402d801f0136045c079823709ca0554072423786da138a072c2bb0a95007e0728117003e03ca049c035022e13440a58093022e00d41b784d083a3000c01d80890949007e00f84e3039b0e4426d411b87ba14b2085c48f024d0406203839b01e5039601a849116850106204850c803f00d408b801f0082052c203839b012603ca05ec6f70eba018439840418082007c045808f006a045c266840901e6026e24c80938936138a00fc035106e01040d0801f006a0f2c08b8155012220040da85fb059232e415d8359029612642a2852d09a2106c1a6817702aa054c04983a3178e2ee4584409382a62c9c5dc8b12812301cc1be87e880bf0f74079404180b6010426a805f09a2010426a80350e82042c29f408b8202133202fc035022e0e5c13b874f01e5016e41b80348083054c01a87f70082011e24c84e68087017c381869900b61cd2020c035022e011c0a981571b6a131c26b829f0c7a20440ee81cd05ae007c3fb808b00e2068408b8381097601043e7811b0122024c021809501ca026c34386a30d1e050c1548579046d026e00f805f0292026c154805b0da61cbc39f82870476178204dc01f006a045c293870f0dea1c0c2bc814b0136098c05e86f681cb03940a481d10e1e1bcc37a8579054e08de11d828117dd039634380e50d09074607285f6812b1be4349805b0e65010e0a984d7053e045c08d82d702ae1f3c045809512fa28044ff825b0db21a4c0218766812b054c4f840938de21a2438a871d0e3e1c5c38c86cf00b60a04072846500863182048c003106901060a984d70fee139400f85390a6e041200fc035022e000c24e801f008202440498399012a043604584d6812b007c0018117006a12740208091078e024a048c041012a0eec00f8035093a045c00181d101e60e64048805701ee04f467982d30a810246086801f006a127408b81d101e60e6419e839b008202442d884770999024600f810d006a127408b81d101e60e6c1888091012a160422383f1025608dc29b829f0a1a14840774237806a074424e801f022e03cc1cd810b1941074601a8581008210240e886db0a1907461f08034821b010400f8035021a207467984e4821b045c01a849d003e01041ca80f3012a11242d983df0ffe211c272409381e6102c0494095812a010436d801f006a127408b850307c216840794095821a00d424e81170a8a0744079801f073602540a782358a42133204ac39b03c21342049c0950126078413d41df82aa0a320e8c041006a151424e83e10fa504360208035093a04f467982bd0a89010601a88370081022e0a9829f03bd010600f8035093a045c079839b01160224020401f8d9a00d400f80bb0d8d00963be879905e61e1a00fc01f0d5600d4012862b0217140c2664047906e03ca012c01f0972007c35582a5000600e401a811702aa054c08c881f05be0b74012401f8d56000c00f804f0aea011a080c5210c5903460ab815309f6082a023c003008d007e00f80030d56011e01c804182aa054c26685211c1d007e00f82df0c6a00d424e82d7027601040d086ab09b600d408b84cd0812140c079854507d20d2c08040418d56011c2ba80408137045c0798391099a36d406840478d56372c0ab81530416026c28d8dc480831aac0018039006a131c0aa81530c7a1efc16e8555004b065429f850309a5007e3558003007216040aa81530d9a148402380250d721a0c35486b7046a0a1c08580410dbe007c356819503b21b2435982ad0bc1042e355810b0d99009635586cd008e00d42c080250217146c068c521000600e4316809b800600e40a987270aca253a023c03502ae054c10385031941009624e8117081203cc1c08521000600e432b80250e8e1d0c36a868f0d4e08dc02088390515009629080e3000600e401280470dba010434a4047893a045c20480f30342011c1c88285047a0e0432b80d10802026c010804109161b4437086eb042a140c60486ee81370a1407186850d461a6404d85790dae166407d869f08ba11fc43b810c804b0a1411e8003007205540a981d101a21b7c01280210d121a140ca809b039a042a36fc15312110746142823d02aa1d6436e869501360744085c8490dae261410a810a8daf055c0a98a4c81a31ae434886d70e86026c06846d182aa054c4a2448b82ae054c4a3428b82aa055c14581d10082020c485848b121d1b3635584cc8807100c236c47f08d911de2908035093a045c0d58503057a04ac1f48d68813b11dc04e86d48d5700d424e811706dd160601a849d022e16041b7c40706de03ca2c0c035017e055c0aa82c30462091c28384d2806b045c2c0803501e6147c66646a7803a009401087170d1e0784607468b8596105c2828df88caf05240a386828a7b08c428744598386139a139c4590fc9027623b809d0d6d) (ReplayFast.packedGroup 6 0x138a1fdc01f022e125c228406199e601760618509018100f601e801f02ae083408b80030ab20e7c2cc805d0d7a1bec030876f08a217d424a876d0eee02bc1fd84eb0b7a089e1138756815b279c556835f155d018600f8157041a166400186fb0ed210143998061015a28844f9842d143902b600f8157041a1da42cc80030df61014399806108360ec430f84e90eae02b429586398f8a27aa274c4e90761187e3b4873300c2007c4f780ad09d21d5a202c41b003e055c106859900061bec08b8155104e16f43ab80ad080a14ae54889e506be14ac547440581d2077e08c86d8817b007c5578a8d085a2ad202ec5590b3200f4064801f02ae077c20d81e5017a16f402e8bc7042e1d7437b80eb15ce187c4f9405d88360ec41d784050192007c08b815502ae096c12e8afd13f62b8c10b875d0dee0ccc1af805d0eb60d2c34883990dc516f60aa81570b7902f620d80c9003e05540ab80bd04b6097457e89fb15c606ec30f8734817b079420d83b10b3203245e382170c72097c4f984e9017918e620d8599003e055c5bb8a2115da03ac381861f8a560d7c1a541e58192007c0f2825b04be2ad20f2c0c9003e2a3412e8a9483bf15642cc803d02ae0794404861f0bea1e34385805d0d3e077c030873a83bf31940ef45f5803e045c2fa461f8ab200f400f811707620f8e2288285892a138a0f2c5590b3200f4064801f022e05540ab81e508a20f8c24a84910696187c5e38285032d18d612f89f282a3054439c461f8ab2166401e80c9003e05540ab825b04ba2bf44fd8ae303760d7c0cb87350b7b11546b541e58ab216640aa815707621b1438580ad0ec2115428481e48b33202c2d883b08ab300f41f58cf3026e0b1c27543eb8676007c22980c902ae083400183eb0ede1bec10c843b0a9e10b42158abd0b3228a22a7c54f085228c40908ac48a9f28b40908ac08877007c0ab820d08a61dbc10c833b019210ec54a87e113f510ee21d89f90b322a4a21dc42715221f844fb4219803e08642ac8aec8433086400f861e87d7007c22980c907b60fac12f8b7716f62ad4510842902421c2a1f5c3db0676007c22980c902aa055c2ea8aed151a2b9c4f98427042e1e34385876100c2115431c43db803e157219dc01f08a603240ab820d02aa2b7c5e3876f04b633e201ec01f022e0d0401e844f13d21254288801f007a27a41a08117089e125c061849502aa055c142c45503cb35ac27541978162085c08f87f8807b0d0419e843b0b4214cc0ab8153007a0ef41d6840909fe13ec14d874d040900f6299831102ae007c1a0843b07b6065c1a584bb0192000c0aa815304160f641d68749081e079414284550a160b141188247007a31dc346894e850b153c3ae41978a660c4400f8157041a1d943b481970c8a0c241ec876c832f12ec1de83ea819316f40da84e7050a065c31a863d003e055c106811709260a2422780c91c060f6c21b867d0cd50a1631e8377032e18d408b801f0b7a06d4416844f075a18f43ec8157041a0cf403a867d050a0e643b287690eda03cc18483bd0c89065e31e86350d120cec6cf85bc806b00d40da81970d6a1a3e3b5809f0e891a2631e8635022e007c248844f07560fac1b3833c8b7b18f4344868f067a16f420482e88b7b18d4344863d0d1e0cf43518c1f0b791a8e31a8689022e007c24883d9089d1a3e00f86350d12045c248844f075618f41b383ea8d13007c31a863d022e1a24347849306ce113c34cce0701e51a3e27186350d12007c0ab820d0cfa1ccc31e8117092a1384227833d075a103c2d04689803e055c106867d0e6618d431e81170a161254270844f067a0eb414284cc8d0f0b042884539872614e231ac01f02ae083431a867d0edd115e20b84568c6b055c31a863d0652054c566815702a610ac5904327822e0c9a342c01f022e124c228463d8c7a007c08b8451092a12440ab81531b122c8a33ec01f02ae054c2ae8b108cd7054c0ab80030df61db435e80af153519160a98b2a8c7b18d400f8157041a054c5668b110f8a2c7a1edce0307b610dc061463582a6055c00f8b248c5b2fdc60e462b835e136a219c12d01e50fae412843b075d0dd612f81e886d30e4c087434f86d20dd2064c33d067e0d9c21940998192031a024cd75020500b60f08399009200b404c434b86962d8467d8ae486970d3c1a5826117090d3e577825d15ed0d2e12f825b16e1017e1f5805e85d30d3c1a585bd05d117de00f8bb487bf0f7c07945f389b6139c65c81ad0fed178636d823c864f351419383128b87004c0078904886710ec21945a1869e0d2c079459984ba1f822c0c00f1299159639e80ee864f0c9c07941938a42064c267454b83fe362a0afc00902be05840d081f30be501e667b852906ee11ac3eb8079026a113a2a0cb1f15a22cbc0888a9e8a731f9c20680f28a6f05b41ac81b50fad14b61e58c2e898f2f9c62e866a897b007c26444b1802e374a09dc49d017604ea255c24d0f2912962468122880f101c1f8448b89ce136c1ac8bf888ff013c02881a109610dd61ba80f2816b12f405a447788161c32239c5b10272128418a446588ca2e3c2168b8688cb10a42158b8a88bb096420d81a6857b0af403840a798de16b40534433886603ca224c3b30ace1672223c01f0b9d0fd625084368307060c0c6818901dd0b9e20682e687bb))))) (q (q (q (ReplayFast.packedGroup 6 0x3ae064801f026d0306010803d06e6008401e801f02ae08340608329075a0a2429c8405004200f406083ad0a72000c00f83290512025421b80af03ca02c42de815101d61c0417a866e81d703a400f80af03ca03241f1825f02422882074c0c9003e096c07440c18182025421b80af0042032400f8157041a045c0a98473089e03cc07385bd0272054409e834b032e0f443d2870901d60c6c0b78aca832f032400f85d504b6097c5bd413d800604f435e413982ae02bc08b802108e603cc073801f041a07940aa81570236142c2b883530461047e1c58c248237103c28e88450ed5039e28f850e816302c408f86c281830b3c01040af812a00f408d8021015e0fa423940af807a126408b83e101e5018612384d28043025401e8061015e12bc64d80210182030a010c03d0d0a0254057839300060e5401c806102a60554410868d027212bc64d80c90b7a008407383cb032d04e600f8157041a05545e38957127e1f144a940c18182141c63d40e7807a0184057836b07260e540da8685012a0d64064801f02ae08342de8021042e1d5c33b834a815f00f408b80af0296126405ecc9d01e502be01e806109c2025405784a1018616f428840af807a0184270813880c3025401e811701ce02bc19d8061017a046e1fa80c2817b12641ef837e815f00f400f811719c212cc1eb837e80c3039c01e811700c2052c24c811b06fd018600f8157041a00f404a80e700c202f40ef868509660f6c10c86c50f4a02bc09c84a10e15077e00186bd02721264250813d8eda02bc37d4139822e0dfc02f850b0d7e0c4a05ec03d0d0a007c0ab820d03ca1ccc3b780bd037627ac4f2842d13dd0186073803d0d0a025400f8157041a045c001810f19e601842d98cfd075e0cec09c81e50df61ccc3b7843b0432153c0dd8638827300f4342811701ce043c2d98cfd075e0cec064801f02ae083410b81390a121d5c3b083db043104e601e849f064d039e01e8685012a032400f83950726039c27280610272141401085030966065c19d4021800600e400f8157041a07943af86bd0eca0084349413998f600f2074c16f0635039e04a803d072a000c1c98039095e05540a9813d05aa0b5c7074095812a33cc01e84a1027202ec1468510812b025401e811706ce0dcc22b80f2812b039c01e801f02ae083408b80030d0a03a40ef86fb0ede1ccc0a18483056602544fb89fb024a21942138421184e364c67084b3044e0c640a589f507020e543b285830d261dcc1908080812b0aa4074801f02ae08340ef8733007a02540dd83950676338418c42a9803e055c106803d0d0a077c3b780e901ce27cc10c809519c20e5418c41df81ce007c2ae83e282df09740dd89fa81d3039c01e8359003e055c0da84e101d2089c1a5831b03be0c6424c8511042205bc64b860c83bf0c6c01e84e10d0a0e541c882f90d2e1e1438087890f0e077c154848307b90c6e064801f02aa33e45e342f982ae007c01e839307020d2c27081b506b2032417c831b042e079406383cb074605dc268431b8dee1d8c3b0860d02860aa424185730a5e116c18d856285f300f41c9816f09a1089e1bc836b0631077e064815304ba2b2a08cc03f0fed03a600f8157041a00f4342876f02a603a43b38391063233845ae40e9803e00f43428343022e03a425983af0296356466740e9803e055c106803d0d0a1dbc0a98b5c81cf00f4064801f02ae083408b815501ce096c0ef82270d0a0c641ca82f901d21b641f58095104e04621f5c01f02ae083407380c904b6089c01e868503be0c641ca877307221d9c17c80e90db21a4c08b84c1198e1c9217cc1df19e6326c27242278192039c12d801f02ae083401e811703be089c70180f307261d94194828907f5089e0ef80c901ce096c00f8157041a045c0aa844f08e61dbc07983f30816104420a84170eda1dac3b283a1044e03a436c85fd09fe28bc5d18b5b05f21632113c1df0192039c12d801f02ae08346798139051a1ddc055822683bf039c01e8373003e055c10680c904b600f4249876f19c2127c24c833b03be1f142158a290fbe17420efc03d19c20cec00f8157041a032412d800309421bec249876f0932153c06382110ba228b42148d9281cf00f4073868503bd0c6608b80f306fe102c20a831281cf032400f81531b0600f41f5847301ce007c0ab820d022e1dbc18c837301e50c661f58281178e032400f8157041a102c2088415082e0c4c3b6876b0eca1dd41d0857716da0be418c8cb504e5039e24980e688e7007c08b84af089e35021f5c03d003e055c10681171c063384079839307220fac202c76507f70bd43b343eb8192007c0a98d8283bf032400f8157041a054c6c18b1b162a10b43b7403d8192007c0a9803d1b06077a1f1c1531595077e0a98acb07b600f209bc6351441039e00f8117089e380c079403d81ce0d0419e803d09c6007c08b8495089e380c2d040e7803e045c1f18137007a045c1f5840b01ce126c07984e7174a0b2428183c3099d039e01e83eb0816007c0ab820d0ede1da400181370df612343bb84eb056e2e945f8867f0b9a03740558155104e0adc00f8157041a045c25280e703bd0fae27183b1026e0fac063850509ce05bc2674137807a0fec20284e908e604dc16185e089d300f467980bb01721442202c59901760ec201ec03d00c2) (ReplayFast.packedGroup 6 0xa0c28b40b7865a00d6299840d082a303c26e84ff0b3a00d421c40b3895a0c9a050c4b50f4e1e743db87af0d4a0e3c13940238046081204ac4e10a1501a608b809500d2052c03580810d7e142c16283be812b045c034814b0a22143c24f86be80db0e4c010801f022e05540a981030e5a03fc02f82df0942065419680f280d301a404a806d0d8e142a04ac069012a028420b84d2814301b4034849f012a028416a8117000603cc3d880de8143028428780af849237d2050c117082e1f540e880f2812b01a4036811702aa055c1298095021e105c29e82c50a1d0256034825309760372034c06d015e01a41ca80a101660afc04a40b3814201ac0368510814301a41ca806d022e020407987dd022e01a41ca808101e602bc0368095058a039a04ac15502ae08c404a850e80d302bc05084d100da0c4c010801f000605540ab803900d2303c26682d705be115413a8081012a118c1b3813f101a0412057c4d100da0512050c4cd09a201b4001852101420e441ca80390b6d028608b8ce10d31025608b85110a3e043a040c021092612840824035806a1ad439b809f0e5d01e6686810480db126408b80bd00da08d400184bb072a037401c406d846a126408b84cd081203cc1c885b709a101ae02f82b91be901a60aa815303b21334290819480bf007c0ab82d505ba09d2010c0210192007c0ab81531b061fcc3a9403d87361342011c29b01a1008600f8157041a1dcc00f8157041a017c08b806d0ade0084011846301e620a43b583f30eae1ccc15680590192000c0e784e706ee1a143b783af0676085c0b3871900d21a4c03581e10df6120c093803d0b92148412685930eea08fc3a24069803e055c106805f0eae0324010802309ce0ddc08b806d0ade118c07988290d0a0ebc19d82170ede15e43b5857100f605241c78d6304e60f843b64023803e055c106805f0042070c036856f00f2143c2908773012a01a4349805901421c6408b868b01e6054c27880810ca2008c2d387650b8a0e5c08c40a188ce303a04ac01f02ae083403684e10ed201e43b684850ade017c28787570042016408b80030df60abc05981270b9618741b1876508261e7c0794079803e055c106806d09c21da43b983870af215bc02f87570042016408b80030a061dd411c80790df601cc0a1848d055e04043b2864d07fe195432e861b184e19041b081250662108c228876e80f3007c0ab820d00da140c3ba84e10ed21dcc1c38571000602bc09d8c250d7901b600f8157041a00843bb80950e6601b403784e280db007c0ab820d0eee0254399805f0a1a144420487570562008402c80c9022e000c37d8091046e123c03680f317e21da41f2867f13d2173419d82170ff5017e0108059003e055c106800302aa01e416680a10eea02dc28486e90eee1bec04a848f0e662fc40e4805e8143007c0ab820d0a0a02843bb40b780f2007c0ab820d0a26142c05b84e10e66073c3b940b78a26142c2b88079003e055c1068155016e08c4123871903a61dca05bc01f02ae08343b485130a1615bc3b683f900f2008402c8117015603a43b284e7015e030c3cf841501e502be010801f02ae0834034877303aa1a4a03cc01f02ae083400180af0eee1424282876d0eea02dc14587c90d7a087c0608243028e1f24055857707f215c42b7802100b2007c0ab820d022e1ccc23180f3019e1da422c848501de09fc07487650a66103422780790ed61dbc19d83a104320f4c0dc86050c6103a6242830906c618bc1ea40cf828e1f2405585770042007c0ab820d06ee01ac34287730d261dbc1c7811f04e61d94206876a816f007c0ab820d015e1ddc28287750a121db41fc80210ae202dc6fa80c3019e01c42a484ce819f008400f8157041a13843b480730ee615241c3871917b2090205bc01f02ae083400186fb015e1ddc28287750aee14243b6802100b203241198249048a1af409e8745016e0acc39980c189c21da43b98387184902de2448143024e172461385a30bf207dc31b40af8042016400f8157041a000c0aa8561012a1ccc0e480a10eea142c37486fb091e0adc5f8805f8cf619fc2c985cd021602ac118824900bd0286010801f02ae083404a87330392016400185210a0e37d43b680ab090e028409a86fb056e1a02050c5610042007c08b80a107620eb4228840f069e138a050c021003e055c106876d0ac2045c227876f014208dc07940a1803e055c106840f0a3a1dac1d080a0812b1584010801f02ae083408b81b5056a118c275837706fa1a14079876f09022fc433d85930a3e007c0ab820d0042045c1be80f300061dd4285840b00bf192435e403d803e055c10687570e660acc01080590192000c0a981270b92172c2d185e3037e084c0b387190a92304406786bc8043007c0ab820d00be0304057803d022e1264010836701e6102404a873309c2143204ac01f02ae083402f80c1022e00f424c802106ce03cc204814b0006025435e87650eea1dcc0e7811e815f025400f8157041a000c02f86bd007a045c060814b0eca100405785b10df614242de85070eee1ccc3ba82b5091e090c28a8bf080bf03041e580af004200f41ac80c9003e045c0ab81e5016e096c074831b042e19dc1a5836500bd02de0a98acb01d602bc0f280c9178e085c06083cb004200f41ac801f04be048413e80b716e1)) (q (ReplayFast.packedGroup 6 0x10c17180e080870074010812b025202aa020c021025604a400e802302aa139c0e585fb03b20744019c39709b5008e0108117004600cc02080430096031c06a84328097010c01985ab0045010e00e84e3004609240208021022e05540ab82c50462035405c80f3092a041407f802505d50106019802300821f54285850f058a02ba020c033004620540708457004500ce01081170046102c079849d0922041400e849b003e154c2754025803e055c04a40238046007400f8157004a09d415f84e2804b00cc14884d88047008401281050046148408b8041009603ca020c51f004500960118117004a045c011806b0a42030c0308df50082045c011806b018614840308df50085018608b802300d6030c0308495058a010e07980b1081e010c00f81570a3a046c5638ab304ba2ae2030c117004601ac343806080d7124411d4061803a13aa025c061003a1e0c025802080c3028c010404b825a04cc0988df50bc1010e0108117075e10fc11d83ac8083125428840238066008408b815502ae010403082c3004601ac1188247048a012c09880f309fa020c3398043003e055c0a98b231672097458c404b99b61b6c285402380c20104019801d0042045c0a9812d025202fc0798315043e01b427d841900460c5c0408083013a03dc07a83410086012c633808a8097007c0aa804b16bd022e0ab808b003e054c5048b390b1a2c62045cb831712032c512408382a62952040c06d00c2045c0108041025a03cc05f832d083101b60208021025a045c04980f280c3098c08b80b701e50106010801f02ae010407f8105052609d415f82b90a19010602082e50066054c27d8a55006601041728117092203cc27d815302ae082c00e801f013a0f64225833d0dce1362025c15502ae2f1c12e8b4a80871a3c35d40418066030c021804b0a1e00840aa815700d603f4285804108e9012e01980430042030c0aa81570a1e01ac22a80fd0a16044c16282e700c203ba021c0c300da143c0a9815709f60eb400e8021003e045c0aa806b08aa03f42858113092a0b1422580ef067a012c0398ba500862822036c021018605540ab850f00d603f42858d0b00830b1416e82308047055c0a98022806701b404580330042055c0a9808102060a84020814d0409010608b801f00da022c010808102060a842af80330082020c07984ff012710342664081806601b40208083022e03cc040802102aa055c04982dd016604a411880b7906e143a059c09305be007403680ab82aa072c273409380da0074019815509ce024c00e801f00da010408b855f00661164077814d09fe0b9c266408181160074010801f022e020407e82a10abe02ac2258ca31be102ae29983d91c060ef420c409383960764267408389461254040404180661434020806d0066024c041850b093a0d42049cdf5017e142a041c01f022e0b7412284ff0abd0106036808b0066008400f811701fa0a842af808301e6142c1a884ff008209141f08df480830104285408380da020401980828117007c0ab84348103008400f815701fe0414150827480db00cc08b806d010203cc0458021092a0afc082408b8042098c15c810501071244285408180da045c00f82d30abe007401084ad01020ef40458ca30896020c082408b80da0084040811705a6047407e8083857220a2040c117003e0b4c2af82d50066055c0a9809280db0b0c01982cb0a1900ce28d803280d304c403940338042007c08b855f05420a5407e8103004b125c1fe401d8042007c08b815500d200cc012801d00da02dc040808b01e6102404184c3018a157c413850509c9022e0e68025003a000c0368081016e007c08b829f0abe020c07983950072022a041c51d00650206155806d016e00cc08b83fc80db0204012801d0006045c0368499006610240798395007214ea040c025003a000c08b806d093200cc20480f3072a00e41c8811d0116014a036c025003a00cc0348021022e030c09680f700da35041fe406d8066009400e80690042030c0628505025a130c189860106fd009601981170296020435f401d8066105c0348021003e045c00181570156126405d80f307220e5400e805101fa0aac26d829500d9007608b8033082e02ac24c80f30722007414e84da803b00cc08b841701561264079839102a6136c00e85750365007608b8033082e02ac24c80f3072202cc1ca83810a4200fc070801d018200940ea84ef0ce2020a055c033082e045c05e80f3010302040558293016d02f605e8033082e007c08b815702a60aac05982a1040e0eb46c7855e81831a5434d82f30d2d02f600180bd072a00ec1c8815300a20aac26d829f197d02f66618032816f01a4010812d092603fa059c3910066007c15584f3199d02ae0348021003e055c0968081018e0ae413a40a1897e0412019c0330999025616b82df04e901b63df803585ae09d2019c11702960e4c019810f0a1500ce08b814b00d202ac01080e3003e000c20a840d0a66330426180c3012a133c12380330cae00d43d386cb0f3a028414380fb01ee014407c80b70dda30140668750806b008403481170296105426184cf016616cc05580c31982091c04a80bd00da03ec196840d082a303c221803509ba1b0404e8518817b12d42068415004203d407b833f0dce02dc3cc876b0e6e1b0439581cf054e) (q (ReplayFast.packedGroup 6 0x28040068c7502a5008e0618023030a2822061c02313fe003417d8919017a0c7450580b991ce1822011c0b905f604c40b780b90186008c17d88b7026904c609880b8827f186404a4023818602e417d8023166e05bc58b4023818604fc05c801505f600346f68cdf042206d4011817f14ae0f242e083d1153105fe59985c1162904fe05c8009000502e6061800d004a054c05c40c38bee04fc061813f001a0094597857d0c1e0d7c0658cf1062e373c4a6413f804a06e417d8ded19be05fc0e2821f0ad2008c10e81810a8a14fc22082a1027e03f210fcded0422003404181110046150454c835f0c7506e601281b9001a0094088857d0c4e15a410f851b1b1214341e5822f071a2a7a10fc153166106e6041856909ca075460081b8830b061462a40b786be02da10ccd3f1ba209646d641f184ba277204bc31d12f1003604b803d001a2c74596816f1625003601e8b1d012e2cb4589800d017902e6599858b0bda2c5412e80b918190706312859f0cc9012620d804882e7362c4ee4097812e32b458e409783e232b46f781c104322c9c0ed8acf0ace0ecc0bf80971b6a05cc1a1841b176508662fb8b28838332b459541b9838206e2105c1a10b7d07c66568b12813b159c1dd83b304b202720f2c12901f9078653783751481077e2b38b8283b710a42b383b30fde0e9c1a186211a9e37420c0c269029e08740c041d58aaa20fa0e3c3b30ace036a016c1c7100200b208bc3b30ace045a0e9c597066d074618e802882e311ac028402d86f605c4594817502e200b45968b13164e2c7467484270422097460685ed0bd2185c2ec866302320ce20e7c085002e33120e6c085002e00da0b8cce9038e337c49184e509ce141442184cc805b37541bb81c7005a33da03ac2030a0100b603a802d02e106fe08282eb01fd0086265850c8023003401080108373229c07741b3879636220cdc3b514910036527800d129105360a687d6832f103c28540b7816e341a0a9c35f02a6032a057c0af18d5061e6c58b3081ab03541f084c2800f002400341798c6610ba0b7c25d1889055e17b8c6282ab18240a9c2f518a1054600785b880cb0844296400b8016019205ac217195e0f4405a414d992a31220a5c42718f10526235846f1ae1051e3f185de828b08446174143885a09845f2413d830e37ca09dcc790273369430c4137802a004c4c64135802626b2099c01514a104c600a8a4a824f0e0c23640af85ee02ba092c2bb04e9048616f81da803b11a400e411f83b212aa08ec3950549046e20784cc82330d6429a40b58c162ea42d780b481d3068412c80e8822f29d41da8b8c821b11c41e040e181c2133a085c2710c8604a4609829917b5021e0f88643048a088c043408b82ee022a080c54d013103ee0e180ee81f30d6431083430bb203aa07bc359068603ae273866d09b503a669f8bfb1ba101b61af81bb1b56175c308819b00da0cd2073c54d1b121f1c6ac827709ad038627b856681bf146c6c48c390a1903761e58dda81b70ed454140d1802a293a067c3cb098503360888a9c81930bbc25e40c5802a277a061c01514a503062c580be802326940088a4e817f174c2ee84c6813b07a42f28bc88107020c1cf809d017e114c5ae817515962b5c1068e01071102fe56a809d010605d41cf851b0776153427e8819191102f612e8d9701732efc61840b798e62f02059c34309b502ae68f856b191102765648083013a02aa058c623183902ae1cf8b5d015502be18180ca815736fc51e40038006374a051c0031879001e0018006813b00c4565803d159e15a427184e506b206d46d585d70c22067c22e8338813307cc68f4095836a0684245408b862e26ea036c34300d9020e0018bb515a502060f98c1a80ff338c115804a807f05e401f406d8342136a035c3d1042e2f2a018c03115a22bec030c18f18a9010600c805480632bec56889410062146c020803d15ea0c7462b805f879601766c4850f058a012e0c18c548083010401840438766362a020c3b5148900fe0d68db6807b000c2e7403384f608146c5403180062ed457c402f80062ed2012c0030f95008e1178dec8043000c258401f8006132200ec3ab193d000e0108023003a0e5c00183990072007c25d8460803b00740108023065600941ce402180460e0400e8021000605540a984e7006220840ec802f00b2303c2908c1f099a0e6c3cf8657006600fc02880f7007a0104276807f0c961a0c31486a4808312d40118381003a1b243c787b708061eb201ec78700fe1a5a019c023183e129a018c023007a055400e84e309ce0b2401885fb004600cc2684031804613441cb802308be007427384e30592000c267852101de201c2f9402f803e008c25d80da804b023c1e380230732043200fc01f003a00840aa84e309ce0b2401281290396076401780c50a06133a017c505099d009602e801f804600740018041004a034c00f8397073200ec27184e705920f0a00fc041004a008c017879f00620074010801f000605540ab84e309ce209c16482750bf6041407e80531a1500be00e8023073a00bc26840258082008c02f84bb072e010c0108025020a0ba4025402582aa054c01287fd09a1017e020802309760074010833d0096041402f80e08097008c02184af003e045c1f4844a8087010401184bb0131010601184bb0082) (ReplayFast.packedGroup 6 0x2582021c31d0086261c1da8c57137e0f2c6c4856b0095010e18e828105f6009402183b5008a31340a886270c0e34d4182833316ea00c4080809c808b0c741da8c57079a149c17d80e3189a054431386071a6a0c1419988d30861010e5348345089200d62be86070609002e17d800b006a271c4b3831d171a00945c383450b0a0d6427381b5109e201201ac00b006a0bec0218025008a25ec0248972808b01144ed89d5009309740548154808b0c746d281510c7e18643038359090a00a447d88fd173e0d141ad8337060a139c1db83b9036a163c02d8178805309740148bae805708446c588291b1d00a62c585ed1bca166c12e8c0d186232340b3802b0052027c022830480870bec4c7892f15120c746d2866901d1002e021803500160bec02483b5004a01e46d2862700d634d44b4842712c901ae1da831d07de36940a886270c0e34d4182833317122adc28d8d8b1b1e20a420684d3045a060a024c2fb131229dc494831d19aa28dc012806d14e60d1403b857b0b0a18644f183590b2203ac0a683991891010e024803505f601ac04983b503ee07d4012857d0b12189c2d68d35014a010c05f80b1187600c205fc943028e25da021cc63079e0f342c585dd0afa19a4303831d02a20c1419983830062010c12d88f317ce049a049c2fb004a02fc0494049806a002c01282fb0092024c1da80df122602c448a40df876a36942c587c118c6181c2f683cb01be25dc1a2815506120c1206fc58d0162303448e81451275024e496893301be241a024c2fb063a02fc1da80b518ae01240a089dd02e6146c0498d8e82830f2c17d858d016226044eb89991b1e130c2088d8a80930c741da8c57079e0f340718da5009216240a886270c0e19a40fb81f50b5a34d418280a5068a0d1c02188f3086102fe0a0898d017e264a0a0c31d1b4a054431f86190c0e19a40748a85111a22241a2812b86b60cdc1ab830481d313e42cd858b0bda09746068531175e30c46468215042606dc0b381a503f200ac2f88594814f2a2c0a58a828087162c2f6825d181a107c6188531042a372201ac00b006a257c18e89bd05f62de40128b73068a15f43038043060901765d48ba70a6e33c201ac035076a029c486831d18ae01744df40a7806a0ed401280e90186258c053895c81870c7462b805d8796146c02e4035930e29bc17d802514d20d140a0400b83e6002c01a806b85f601ac0618baf04b610f2061c2fb171e259c578826102a202a66f58c3080d70bec012857d0c4e01ac0368d3508ca2bcc213803080db290c0a38a7280d70bec2be8607175e096c12e85ff0062250c5238345063a0ed41824035801600d4012806b138e2e1c4b38345063a15ec2c28b8d14460d641018201197203ec273406b83e60bec6bc8baf04ba2e8c0548ac4806b002c17d802500d600d41da806d00f3271405889ca806b0bec494898914e60c741a28cd514ea15ec51b8203040200d44f1406b83e60bec06183b500d601245d7812b04ba080403c899a825707c45d740c383e60bec5d78d7904ba2a2c51d80a9840201e60a4804a80db0ed40f98da50b12189c2d68d350152106c083806d020501261da8da50b122ebc31385ad04b2012469a400b83e60bec0058079004a15f42c586270bda030c0f08a6481870ed469a80c30062109c576407996f62d942a88ae88017002c01281f301d2080c100803502560bec03c8d79156101e603c81e7042e28d455a8997155e02b61da80a7884e1faa03cc5e70bda2ea403c806b05ee32ba03cc939194a265a01acc13006a01e2005c1f301c60a0417d802501d208040568a6516ca23345b48959136e286c5b183b5014e002a056c0ad009504ae5328b6512b219e4555407981de04ac03c82e1192102b618382fb1af2052449c80ad02a105260958c530422324209ac511020a147c6a441318b12161c12e8bc50bb21982091c1af19a2343a074cb7d16f22dd44df80df868a109c0098bc28197147427f40c5835a1592061c57f18762dda036c0ff051e31b2031c017029100b65858023805a0032008c011004600440318025140a0314504857d0c321534409841b11ce0ce2031c011141603144ef83b5016200945024011805e0044031803d16510046031800d00222c1c17684bd001a00440318b0704fa2c245248b0f084e35743ed401180c601b401e80111626009459380d10376030a060ca4f01a23652008cb2d01822c9c1778cb700222c72060cb130376109c0608b1d04ba359c2ee81c10bb5030606880c11625030e2c38c3118b2184c07440bf884e161c2be86130c4e0cdc057c2fd183901b60318b2b088e018c595806d167200bc3e68c1d18d6189c1ac857d1a12248a036c06d166100464d1827d165a00442c6406d80c609f45954063805e00340318b0b004a2cbc0368b1680c7018c05780bf0ad20d7c2b383b303660c3a057c0af001a2c3c05f835f084e0ce430a8bcf1a6a292205fc00d015e009458440af817e02bc03185690186106c3e340c38ad206cc5d840af815e295c00a8152815f0d7c05740bf817e00940318b15037615a447380de817f018c0618025163e2c5405f887b14a1030e0128b33162a09744278baa80c700340128b0d163201b4598400b86be2f0400580630196341c2108425037a048c1fb831f0951008e0178a06801b05d40118025163e)))) (q (q (ReplayFast.packedGroup 6 0xbec03d83e716de07444b04099806200145b34031804e006c00280991a1e083c0d784c5049a082414c8031031e2402018cd0f000a083c1268209051e0a640f981af0036354417d80bf0ef2027c01881e5157d02fe0028b8881172e9c5d4830b011605a204cc027041e063c17d8d0f000a083c1268209053205dc0d7801b00ae0d0c27c8c51174e0d646cf8168800300140004027800a0262004c1ff1b2207fc2a684fd0ace36bc32783bb04da009c6e8852503590016004801f000a04241338d330189029e002826e812f06340ae4043990207fc0f782b900950026222802f012e00245b9804300aa00640538b6b03fe152c67e8d8e814f257453483b50185010e04b8b750013025c05380bf00aa006c00c8009130e249c0218ca70c31002605380bf00aa006400d8009012e0ed406d89c112c60d146538607189e0c141ac80c3062e0c445b840db876a32040ff81ef0572096402a801b005e2fb42a38d3b1806009c0d684de817f029c6d78097005e029c0ff89bd017e0ecc69d8e09190207bc12582b9052a037a05fc097014e0d1401781ff017e19645b640bf94d600542be8607060a377c18e895e814f025c53680bf014e025c017859d16fa36ec60e8627189a258205fc02f012e029c2ce8b7d084e3074310861318f226fa053c097005e2de204bc097014e36dc0bb8c8104220154004816a814f07fc0f7825900aa00246d640978cb2048c04b80a71506025c053813701b62e4c5d089d71b4a37942c5860f0c4e36f45d385dd18762afc26380310cb603b411480bf1455029e08089910272029a080c3b5002a04045cd89dd11fe240c6d283450fd6181c182841d02aa318c6de8384820300546ca40e9868601da05fc1fb01d21e542e3409798b6048c0178b9d005e2e8c0178a87005e025c00c82ff0212040405f81ac821b15c40e484e4812f025c0028cb6812f00bc0848b9713b2025c1a2858506b232e406281fd04dd04260fd818d02c104064ec814315fd03ee07d8db681bf037c07740fb82b606246a580ee81d306a466840e381de06b409e40df831206a46db40bf844a02ae1358bea81530ed43f740a580e204a4662409f84b62eba04ec0271ba1024e6ef818f01c2024a000c093000102660008061012700640c78ddf19ce082412884ce80f3097400e400b805e002a035c58b0bba15f4334825d084e046461b40499986133435084ce8057072407d401d8b1617b45d781eb03e600aa005c8130ad211a400e8197078100060358001001619644ad802500920e7c4b7856700db009c6da404992220bec024406b8016000401e892b122201ac012896a80d725c41a28045005e25b2022c3b5005318b403b4001801600a4000803d16c1000601480010016196417d89b9008a00945b540458afa18645b7854d18f2106c69f825901322eba014c6590002002c01482fb0192262c2be862713a2159c2fb89cf008a34d2014c00100160bec012857d0c3201241cf806b14f231e420d802914f901ae2be8627009234d420d839f00d62e4c014c0290acd01ae1a288e718a101262fb857d0c322e445cb8c790ace011620d80298432009e0ac810c8003002c17d8027000200a44c489c307ce271c1da827d00f100a601e82fb13a600a401289cc805309746468c310afa04fa000c02700160094000803d05f62dfc5c283450afa186403b802f1701000601e82fb0afa18643038029000223ac4748b95068a314463c802f06b22e6427383b518c610740da8305186a0e12000c2fb0afa186412e8001191a30c40d081b5005e122c5c840298afa186453c8a7f003e0d14178807714f500062be86271a6a0ed41d2847d000216a405286070b16199c2f6825d181a00a420f81e9191a14c410a821306460c940fb81a30c05009e017802500160bec2be8627007a009a021ca6f029629a2013cb6d14ce2dc46d88b6a801700bc00582fb004e010c00f82ef00da25ca021c0270086002c17d8025008a01b44894045808a0ed417d8da518c6189c30383cb1a6a106c0248305062e0c2462789751b12346c2b5818280930d0c1a2821912e9011617d806d1259009e021800b004e009418e82fb008a01ac4e389d502aa0d742be858b06b2186430385dd01d601246d9406b85f60c7401280451b4a054431f86190c0e121403583050092045a035c343068a36d45ce404986b2149c1d983b707720bf42b38b9d11ea23e41ad83370b1e139c31981b500b610ba022c98f110a220c5408da5068a055431f86190c0e04aa013c2fb0016010c012831d009201141da8c570796009c6ed89c8804f0c741da8c57079a149c6d2806b0b120544313860703e616b469a83051792009c20d83430666024c2184045863a26245398da5068a18fc30c8607008a0c12024c31d05f601241da809d189a054431386071a6a0c1420d8343066608644eb409d863a0ed462b83cd016a149c6d2858902a2189c30385ad1a6a0c14052841b06860ccc1a480930862096c02d81090b4a2f8a049c21911e10126024898d00db239c0aa4049863a36940a8863f0c4e18643038045074e0c1420d834306660864541404587420bf419b81c68087002c02189bd12be0c7417d8449004a2dcc01ac3450069010e005804314ca0ed44ac831d18ae0f2c1408b67004a01146c4854d01560eea021c043124e0ed417d8c6301ba) (ReplayFast.packedGroup 6 0xda427240398076094c01c403785da0bbc2d98033002e06ac029803585b2127c272403385e203a400b803305da0bbc163811d00de12842fd847b06fd00ce17880e90042357417682ef0066023c046808503960dfc15d8493006a0414041403380660df4008403389c2008401382f101d20bb41778017006e16cc680882706fe00ec01c84b70722094c0ec83c101de135c15180331b4e157c37f869d0f361e8c293848f07b900de02684e105e20bbc0e181c900ae02240ea80ef006e01a42864057804e04140508065029e00dc286404d802e01341aa80510972135a026c01705de0bb417880e9004235740418121006a015c0e48027012211346648d5f009a013c25c84d8809b0bc417784d503561f3c2a18d3915be013202bc82706fe12dc1c888ae806b06d41ac82f101d20df404d80051ad6019c01a404d85e2369c1e28796806b031c0b14021810e00840088035004e0bc4177808900ae020c1068063028e042c0264063806a004402b802105e22cdc1778b2f010602fc58b40218042004401a805781aa039a010c02104220bbc04180db04b62ff40da8800804300440428035002e2fcc1f0802107da034c05d807100ae0724090806301de155c4094021839a1c342b48020806b00d4008809985e20bb401b80690a1e098c1f8840708ed00de12a8257039900d601382f101d20bb401b8035002202145de8071025e022e118823d0ad20bc407480270462021400b809901160db400b808505e203a40138231013203bc13a8103039e081408a81dd021e357c26c80cb0abd026604c811502e1026617882ef08961fc42488510806b00dc00882f105da02144258071006a1f2411e4081804e029417880e90102209c0924037806e0342040c2f101d2005c04081cb011a0764662408185e20bb41608571058e04d404c4037836a00dc04080a585e20bbc00b81c303920224077808b82261ac46a84081836a00dc01382f101d20bb42b481c3039203bc0a78231022608f407e4037804e0bc417682ef0106021c01b825b033e175c040808b019a2ca2045cba7010a0bc4176816d011608442b48359047a01ca040c2ef01060bc4229820d009b194c3b8403785de020c1788109028e2c5a013c1e3010e004401b804d004e0b8c16f82d70356021400b8c98809b01340f6806580ca01a612482470399019615c801705d603bc1488d50809b0214147804d0f2a0af4077404d849e09340e6403785e200b417880e901da058c1768dbd160d00d616082c300e1009e008803505c6009c04280170322029201ac027010a01c40978017006a07bc69b80ef02260a5c6a84035804e0214038812f177a12842b682f105da005c13280f501de35c416c80d70e1a086c29184070a1d009e17880e905de005c013803505c634dc0e5827100d2022403280371ae203fc16c81290362035c27181cd009a091c0f64037804e0bc407482e3039601a469b8115006d019601382f101d20b8c0e58069010a34dc00b8053009e11e401bc0f500ae035c0e6811f1bc100d601382f101d2005c01a81cb01de099408981991aa100d600b81d9011a075c01b803b00a6013c06c8415072e11e4079812d013636a2013c2c101550036640817d044200fa002c00d010228642b383b3005e28540128a1313fa0014013841b074e18843098c79012e25fa002c9fd007a28440408a190ace0ecc0128a13000a019448d897f0b860c7401a4081804a284c008802f142a109c040897f18f218545e78d3513c102060068daf141e27840178a15084e34d431385ef1a1e0204506400d801a00f4513400d805e28bc0868a17001a05f46ec8dbd13d904360008a088217096c12f8b7682132abc5b1811116e5041e12d8aba82032d540008b2e81e313d4142844e81d710341e040e982f6008a073c08502523124034809106da018c61540e380462c0a06fc00101be00bc58b40df8002036c58d842700220cc458c81470106356462a831717aa2a6406e83cb0d42130a06ec65f0751036e000856901ce2c62068c001002103160f180868027004c00a898481872d442b38b52817f021400b842d04c202fa043c03d0002021c060c02f165200940008b27165603040688a4f076a037463140c18002030459640878186021c0008c750161030e0008b23010f111400080870186294400a80b08187030c005c5670a9a002a061c02f000202c400a83030602294c0148a56816315f43078d5918aa0c5c0bb830b1bd62012043c001166200bc000801101622cd40a38dbd0106021c55040b180021f3459a8d5501622ce2043c087021502fe23f810701e216d42dd81a10c2a074a05bcc370afa162c1ac86190bba03a4075409f8002020a044c45300c601a4225405781e6022404840278f8e0afc69f40058032001402b4001804a009c3238027035e0bfc00080651a1e32ec26d8cb9072e0cbc08685b281330b0441940978a9a06bc26c407b997201960c1820e80bb2ea402e8065104501a6042837d00d1015e0d68d8501c500c61008096800b062c63e4001800a0dbc000400580622dd40188a6d004e006c018807b000a343c10781af01321de4126820905320a3c02b818f105d015e02b834316f22acc05481e515d501ee0188a6d00f60f9c0188a1f16de005405b407b804e00c400d80051a1e083c0d78177049a082414c8d51009e)) (q (ReplayFast.packedGroup 6 0x4004800f084e004c52d8003000207fc6d781ef130a096401083450415004e0008a3f0002296c0ff8c811b5e07bc15c898504f20d142ad8d6f00e9002601780010016002400b4011805e000401980110016009c00482590026005400bc14715b50056017801c8027000c017802704b20004004800b15c22d246a98015034200da008c02f0002003c6ca801100862d22008c003005e01e2006c03b0025001e0178003000e008c00880250066002c587802d1492066c0228c6b001a03da008c02f0046001c008802f00462b240178003005a10a40118a491aee02a407c8d34802300cc1778011009a33dc25e802f08d603c2006c5dd0c2e18940578076800f001c0178025165e00344d48345190e021c6d2858b18a218642ee8359002e2b4c01780030016139c0728b36802f000c6a9809500b50036017803d001a005c2c080b11669001e0128007007a003400c8017134e02c45984019800e006401e800d12960c740438011009229441da80b518ae033c54f40198006001c0438019001a007c01280290ad200ac20d803106b213ac0da813300b500c659881b317ad00ae0178007004a00a42b480c5034e204c14a8bff0a1a081c1a681868053000c01780c5003e021c012825b0ca6114c1068388803f009404f401984fa00bc0088007018a35f42a040078662006400f8007005200f4006402982ae18fa003c0071b9a003200fc01f1246005c4c1401f80060f2c0438011188e0034005806b01622ce200cc147013d001e17680068007000c000803114b200bc00f8003005600c401e800d005200044a8831d076a006428d804b045a0094286850f006615ac1e580dd001d00c6027802b8006000468c82d10009000e01780e3007a003468c8002805300bc01e800d1a3200a40718003800600d2014c00102f60094019800102f6007c6dd89af14b20d141da80a90052010456c401f805e2de40178b170002013c59f400d805e00340118b070182003600f800d0056270c00089b100a22744023802f003e003401589c3139e00944e6805103b6002c4cf402b803e00040068175136100360178039006200345c0817d19c6088401f8b96801b00c4029802b001a29f2029c02b007229c2015c03900a60d14022805500562e1202ac1750061014e0298031805e009400080310065014e01c802502ea2dfa01cc03900020b6c0028053001e000416d8025006600e40568a5c80a70004012803300a2002c0ed8adc807300bc00082db169d00ae01780251702002c01c802a803f00bc0008371003e2d3a028c00105b62cea027c02f00fe008a009c0010025011e02389d2809b14a4008404782fa057c05e40418016003a013c00b0775003e00780250065003e0028b0f001e01844ab400f961e003c32c8b52801f0014587831d001e26d41a2858506b232e4025400f860e2c3c00783430c55003e0078dbb12ad003e0078b5306de009c628835900f6001201cc3b303bd00d600080df162900ae57787ef16fd007e5a8802b168a2c1c1b78d0f00662cec52e81f3076a007c3fa8b52805736bc583400b80560b6c005402b806a002e01c80d1005605940058001004a17dc08080d1129a00f4594831d166a159c6da83430cea161426684d106b2149468181948017010400080470016253a023c0d1005715a4400819303aa00aa020c0db007a003c2c585dd09f2034402085670a9a0ecc3de841b1a7e09645dd819c8083003c0008b2b063a017466a8aa0802b298400a8567191a06846e8835501d6046c1e0403b9b760bea01cc00b000900de04e8566806b17dc011401f960e00d45a7803713620dbc0d7803316a229746e88343003d00de01a8b0700621fb40194031969e00c452e40359a7a2c1a018c345003d0086018826b01f6015200fcb51076a00a45a98b07073e007c5a983311a1e01b4061401f8a9a136404b8c0501c1006659d895115460fbc59f4005800a00f45a84005803200bc5ad8b41006a00dc01a8005161a024c4aa831d017100160028019161a007c1a28038803f00145af802f16b600640228a62800b001462d8b50800b2c3413380190ad234cc00f80a714c607ec00a80ef02a600140e184e4803300645af80c90065006601982ef003232dc5a5401996820974017803304fa2d4400c8955001e0c742be8c8d0c0e06846d380b3060900665868b410032008201cc123136500de05b8b5e806b00545314033961200cc5ab40279b76009a019cb3d00660bfc6ef8041034207cc5a385eb04ba024c5ac4033804e00f45a6402796122d5c0138da114bd009e30789530a360c7402f830c8043063c6494017814636ec01984e30066139c2b785710042016417880e9002e072c0ec81d7006a023401d804f00a610541cb882a804300cc010802705e203a40028085177a01cc01c8c49006e00cc271403785de020c1788569041a01f401b403980662ef40e4808500e6009c17880e905da0264118823d0ad202043e4403585e203a400b82c9039602346fb4033806a00cc010802705e203a427282ef01060bc42b48453041a00de56f8771020e2c1201ac03305da0bbc01a808f011a021408e837f008e124c24f80370a42142a01ac033004e0bc407482ed006a01c42b6812f0132022a01ac033006a15c42724037837e144201ac2ed05de16cc0198017006e00d402881150072) (q (ReplayFast.packedGroup 1 0xb6c0034001800e0094017800d000200140088a61000600040198009001e002c0ed8a3e801f0004019800f084e004c00d813b1309004e09880028013) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19995 : (runProg 6 (evenMask 217) (s19995,get4 s19995 0) p19995).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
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
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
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
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 60] [15] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 60] [63] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 57] [63] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6651 := (m.poolC false [40, 60] [63] 0 0 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h34 h50 h67 h69 h73 h74 h85 h98 h116 h118 h119 h121 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u50 (R u49 (R u34 Z2525 34) 49) 50)
  have u54 := (R u50 (R u49 (R u34 Z2528 34) 49) 50)
  have u58 := (R u50 (R u49 (R u34 Z2530 34) 49) 50)
  have u18 := (R u50 (R u49 (R u34 Z2532 34) 49) 50)
  have u115 := (R u119 (R u116 (R u113 Z2602 113) 116) 119)
  have u117 := (R u119 (R u118 (R u113 Z2708 113) 118) 119)
  have u55 := (R u119 Z2787 119)
  have u120 := (R u119 (R u118 (R u116 Z2867 116) 118) 119)
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s19995 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z5058,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1348,(R Z7084 u18 18),Z1348,Z1348⟩,(R u48 Z2260 48),Z3618⟩,⟨⟨Z378,(R Z6202 u74 74),Z378,Z378⟩,⟨(R u32 Z1520 32),(R Z7265 u74 74),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u48 Z2404 48),Z3886⟩,⟨⟨(R Z667 u73 73),(R Z6706 u58 58),(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u50 (R u34 Z1731 34) 50),Z7473,(R u50 (R u34 Z1731 34) 50),(R u50 (R u34 Z1731 34) 50)⟩,(R (R Z2997 u114 114) u121 121),Z4218⟩,⟨⟨Z1023,Z6893,Z1023,Z1023⟩,⟨Z2030,Z7698,Z2030,Z2030⟩,Z3317,Z4586⟩⟩,⟨⟨⟨Z159,Z5157,Z159,Z159⟩,⟨Z1397,(R Z7117 u85 85),Z1397,Z1397⟩,Z2303,Z3701⟩,⟨⟨Z478,Z6314,Z478,Z478⟩,⟨(R u96 Z1561 96),(R (R Z7317 u18 18) u58 58),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u112 Z2436 112),Z4032⟩,⟨⟨Z735,(R Z6749 u74 74),Z735,Z735⟩,⟨Z1827,(R Z7515 u18 18),Z1827,Z1827⟩,(R u123 (R u116 Z3087 116) 123),Z4310⟩,⟨⟨Z1095,Z6945,Z1095,Z1095⟩,⟨Z2084,(R Z7816 u58 58),Z2084,Z2084⟩,Z3392,Z4670⟩⟩,⟨⟨⟨Z261,Z5998,Z261,Z261⟩,⟨(R u32 Z1431 32),(R (R Z7190 u74 74) u85 85),(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z2337,Z3762⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R Z6402 u85 85),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1603 96),Z7376,(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2484 112),Z4094⟩,⟨⟨Z777,Z6785,Z777,Z777⟩,⟨(R (R Z1923 u69 69) u117 117),(R (R Z7575 u58 58) u85 85),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,(R Z3155 u117 117),Z4410⟩,⟨⟨(R u119 Z1181 119),(R Z6981 u85 85),(R u119 Z1181 119),(R u119 Z1181 119)⟩,(R (R Z2184 u74 74) u98 98),Z3452,Z4746⟩⟩,⟨⟨⟨Z320,(R Z6102 u74 74),Z320,Z320⟩,⟨Z1486,(R Z7220 u74 74),Z1486,Z1486⟩,(R u48 Z2360 48),Z3868⟩,⟨⟨(R Z617 u74 74),Z6530,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1650 96),Z7416,(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u119 Z2833 119),Z4158⟩,⟨⟨(R Z933 u114 114),(R (R Z6826 u58 58) u85 85),(R Z933 u114 114),(R Z933 u114 114)⟩,⟨(R Z2001 u55 55),(R Z7634 u85 85),(R Z2001 u55 55),(R Z2001 u55 55)⟩,Z3211,Z4494⟩,⟨⟨(R u96 Z1244 96),(R Z7040 u74 74),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u123 Z2225 123),Z3531,Z4857⟩⟩⟩,⟨⟨⟨⟨Z35,Z5070,Z35,Z35⟩,⟨(R Z1356 u74 74),(R (R Z7092 u18 18) u58 58),(R Z1356 u74 74),(R Z1356 u74 74)⟩,(R u112 Z2274 112),Z3644⟩,⟨⟨Z386,(R Z6229 u74 74),Z386,Z386⟩,⟨(R u32 Z1532 32),(R Z7277 u74 74),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u48 Z2408 48),Z3986⟩,⟨⟨Z676,(R Z6717 u18 18),Z676,Z676⟩,⟨Z1770,(R Z7493 u18 18),Z1770,Z1770⟩,(R u123 Z3044 123),Z4230⟩,⟨⟨(R u116 Z1028 116),(R Z6906 u74 74),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u48 Z2039 48),(R Z7709 u58 58),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3323,Z4618⟩⟩,⟨⟨⟨(R Z164 u3 3),Z5265,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u123 Z1402 123),Z7145,(R u123 Z1402 123),(R u123 Z1402 123)⟩,Z2313,Z3710⟩,⟨⟨(R Z484 u9 9),(R Z6338 u58 58),(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u32 Z1575 32),(R Z7329 u58 58),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u48 Z2471 48),Z4050⟩,⟨⟨Z761,(R Z6753 u74 74),Z761,Z761⟩,⟨(R u116 Z1854 116),(R Z7532 u18 18),(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z3108,Z4334⟩,⟨⟨(R u118 Z1134 118),(R Z6952 u18 18),(R u118 Z1134 118),(R u118 Z1134 118)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3412,Z4686⟩⟩,⟨⟨⟨Z286,(R Z6035 u74 74),Z286,Z286⟩,⟨(R u96 Z1445 96),(R (R Z7202 u18 18) u74 74),(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2341,Z3827⟩,⟨⟨Z567,Z6422,Z567,Z567⟩,⟨(R u96 Z1607 96),(R Z7398 u18 18),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R (R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117) u121 121),(R Z4106 u120 120)⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6797 u18 18),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u34 Z1942 34),Z7581,(R u34 Z1942 34),(R u34 Z1942 34)⟩,(R Z3182 u54 54),Z4438⟩,⟨⟨(R u119 Z1194 119),(R Z6989 u58 58),(R u119 Z1194 119),(R u119 Z1194 119)⟩,(R (R Z2188 u74 74) u98 98),Z3463,Z4760⟩⟩,⟨⟨⟨Z334,(R Z6122 u85 85),Z334,Z334⟩,⟨Z1502,(R (R Z7230 u74 74) u85 85),Z1502,Z1502⟩,(R u112 Z2375 112),Z3872⟩,⟨⟨Z628,Z6597,Z628,Z628⟩,⟨(R u96 Z1656 96),(R Z7427 u85 85),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R (R u119 (R Z2838 u115 115) 119) u120 120),Z4172⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z6838,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z2007,(R Z7642 u85 85),Z2007,Z2007⟩,(R u123 (R u119 Z3248 119) 123),Z4522⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z7057,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R u123 Z2231 123),Z3557,Z4896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5116,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1360,Z7098,Z1360,Z1360⟩,(R u112 Z2281 112),Z3663⟩,⟨⟨Z395,Z6242,Z395,Z395⟩,⟨(R u96 Z1547 96),Z7299,(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2428 112),Z4002⟩,⟨⟨Z697,Z6722,Z697,Z697⟩,⟨(R (R Z1814 u67 67) u115 115),(R (R Z7501 u18 18) u85 85),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,(R u123 (R (R Z3051 u115 115) u121 121) 123),Z4246⟩,⟨⟨(R u116 Z1034 116),(R (R Z6914 u58 58) u74 74),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u112 Z2058 112),Z7769,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3328,Z4642⟩⟩,⟨⟨⟨Z185,Z5473,Z185,Z185⟩,⟨Z1407,Z7157,Z1407,Z1407⟩,Z2319,Z3724⟩,⟨⟨Z522,(R (R Z6354 u18 18) u85 85),Z522,Z522⟩,⟨(R u32 Z1579 32),(R Z7336 u85 85),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u112 Z2475 112),Z4064⟩,⟨⟨Z765,(R (R Z6761 u58 58) u74 74),Z765,Z765⟩,⟨Z1871,(R (R Z7543 u18 18) u58 58),Z1871,Z1871⟩,(R (R Z3127 u53 53) u57 57),Z4374⟩,⟨⟨(R u118 Z1141 118),Z6962,(R u118 Z1141 118),(R u118 Z1141 118)⟩,(R (R Z2135 u73 73) u121 121),Z3430,Z4704⟩⟩,⟨⟨⟨(R Z295 u69 69),Z6050,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u96 Z1452 96),(R (R Z7207 u18 18) u74 74),(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2345,Z3831⟩,⟨⟨Z591,(R Z6462 u85 85),Z591,Z591⟩,⟨(R u32 Z1642 32),(R Z7403 u18 18),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R (R u116 (R (R Z2677 u114 114) u115 115) 116) u120 120),Z4130⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6806 u85 85),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u118 Z1960 118),(R Z7602 u58 58),(R u118 Z1960 118),(R u118 Z1960 118)⟩,Z3191,Z4458⟩,⟨⟨(R u32 Z1215 32),(R Z7006 u58 58),(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2204,Z3500,Z4775⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R Z6158 u58 58),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1511,(R Z7239 u74 74),Z1511,Z1511⟩,(R u112 Z2385 112),Z3878⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R Z6619 u58 58),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7437,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R Z2866 u52 52) u54 54),Z4190⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z6855,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z2016,(R Z7659 u85 85),Z2016,Z2016⟩,(R u123 (R u119 Z3255 119) 123),Z4536⟩,⟨⟨(R (R Z1306 u73 73) u121 121),(R Z7068 u18 18),(R (R Z1306 u73 73) u121 121),(R (R Z1306 u73 73) u121 121)⟩,Z2237,Z3564,Z4910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z5144 u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1388,Z7106,Z1388,Z1388⟩,Z2292,Z3670⟩,⟨⟨Z405,(R Z6294 u18 18),Z405,Z405⟩,⟨(R u96 Z1557 96),(R (R Z7308 u18 18) u85 85),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2432 112),Z4018⟩,⟨⟨(R Z720 u74 74),(R Z6734 u18 18),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u34 Z1819 34),(R (R (R Z7509 u18 18) u58 58) u85 85),(R u34 Z1819 34),(R u34 Z1819 34)⟩,(R (R Z3078 u52 52) u58 58),Z4270⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z6924,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R u112 Z2071 112),Z7781,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3339,(R Z4658 u120 120)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5955,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u32 Z1420 32),(R (R Z7185 u58 58) u74 74),(R u32 Z1420 32),(R u32 Z1420 32)⟩,Z2329,Z3758⟩,⟨⟨Z544,(R Z6370 u18 18),Z544,Z544⟩,⟨(R u96 Z1599 96),(R Z7350 u58 58),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u112 Z2480 112),Z4074⟩,⟨⟨Z772,(R Z6767 u85 85),Z772,Z772⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R Z7565 u18 18) u58 58),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,Z3135,Z4398⟩,⟨⟨Z1159,(R Z6973 u85 85),Z1159,Z1159⟩,(R u34 Z2154 34),Z3445,(R Z4718 u120 120)⟩⟩,⟨⟨⟨Z300,Z6074,Z300,Z300⟩,⟨Z1466,(R (R Z7215 u74 74) u85 85),Z1466,Z1466⟩,(R u48 Z2349 48),Z3861⟩,⟨⟨(R Z612 u74 74),(R (R Z6482 u58 58) u85 85),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1646 96),(R Z7411 u85 85),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R (R u118 (R (R Z2782 u114 114) u117 117) 118) u120 120),Z4146⟩,⟨⟨Z920,(R Z6818 u85 85),Z920,Z920⟩,⟨Z1977,Z7611,Z1977,Z1977⟩,(R u118 Z3201 118),Z4474⟩,⟨⟨(R u96 Z1232 96),(R Z7019 u58 58),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u123 Z2218 123),Z3521,Z4827⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R (R Z6185 u74 74) u85 85),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R Z1516 u85 85),(R Z7257 u74 74),(R Z1516 u85 85),(R Z1516 u85 85)⟩,(R u112 Z2389 112),Z3882⟩,⟨⟨Z654,(R Z6643 u58 58),Z654,Z654⟩,⟨(R u34 Z1727 34),Z7461,(R u34 Z1727 34),(R u34 Z1727 34)⟩,Z2991,Z4210⟩,⟨⟨Z1017,(R Z6866 u58 58),Z1017,Z1017⟩,⟨(R u119 Z2020 119),(R (R Z7670 u58 58) u85 85),(R u119 Z2020 119),(R u119 Z2020 119)⟩,(R u48 (R u32 Z3284 32) 48),Z4554⟩,⟨⟨(R (R Z1333 u18 18) u58 58),Z7075,(R (R Z1333 u18 18) u58 58),(R (R Z1333 u18 18) u58 58)⟩,(R u48 Z2248 48),Z3614,Z4996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z5064,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1351,(R Z7086 u18 18),Z1351,Z1351⟩,(R u48 Z2261 48),Z3619⟩,⟨⟨Z379,(R Z6205 u74 74),Z379,Z379⟩,⟨(R u32 Z1521 32),(R (R Z7269 u58 58) u74 74),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u48 Z2405 48),Z3974⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R Z6707 u58 58),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u50 (R u34 Z1732 34) 50),(R (R Z7489 u18 18) u85 85),(R u50 (R u34 Z1732 34) 50),(R u50 (R u34 Z1732 34) 50)⟩,(R u123 Z3031 123),Z4222⟩,⟨⟨(R u116 Z1024 116),(R (R Z6903 u18 18) u74 74),(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u48 Z2032 48),(R Z7702 u58 58),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3319,Z4594⟩⟩,⟨⟨⟨Z160,Z5211,Z160,Z160⟩,⟨Z1398,Z7121,Z1398,Z1398⟩,Z2304,Z3703⟩,⟨⟨(R Z480 u9 9),Z6318,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨Z1572,(R Z7320 u85 85),Z1572,Z1572⟩,(R u112 Z2437 112),(R Z4034 u120 120)⟩,⟨⟨Z747,(R (R Z6750 u18 18) u74 74),Z747,Z747⟩,⟨(R u34 Z1831 34),(R (R Z7519 u18 18) u58 58),(R u34 Z1831 34),(R u34 Z1831 34)⟩,(R u123 Z3088 123),Z4318⟩,⟨⟨Z1098,(R (R Z6947 u18 18) u85 85),Z1098,Z1098⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7831 u58 58),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3394,Z4672⟩⟩,⟨⟨⟨Z262,Z6002,Z262,Z262⟩,⟨(R u32 Z1432 32),(R Z7191 u74 74),(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2338,Z3763⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R Z6404 u85 85),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1604 96),(R Z7380 u58 58),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2485 112),Z4098⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6792,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1924,(R Z7577 u85 85),Z1924,Z1924⟩,(R (R Z3156 u117 117) u121 121),Z4422⟩,⟨⟨(R u119 Z1184 119),Z6983,(R u119 Z1184 119),(R u119 Z1184 119)⟩,(R Z2185 u74 74),Z3455,Z4751⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z6110,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1489,(R (R Z7224 u58 58) u74 74),Z1489,Z1489⟩,(R u48 Z2361 48),Z3869⟩,⟨⟨Z618,Z6570,Z618,Z618⟩,⟨(R u96 Z1652 96),Z7422,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R (R u119 (R (R Z2834 u115 115) u117 117) 119) u120 120),Z4162⟩,⟨⟨(R Z934 u114 114),(R Z6828 u85 85),(R Z934 u114 114),(R Z934 u114 114)⟩,⟨(R Z2002 u55 55),(R Z7635 u85 85),(R Z2002 u55 55),(R Z2002 u55 55)⟩,(R Z3234 u59 59),Z4510⟩,⟨⟨Z1254,(R Z7042 u74 74),Z1254,Z1254⟩,Z2226,Z3540,Z4858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5091,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1357 u74 74),(R Z7094 u18 18),(R Z1357 u74 74),(R Z1357 u74 74)⟩,(R u112 Z2275 112),Z3647⟩,⟨⟨Z389,(R Z6230 u74 74),Z389,Z389⟩,⟨(R u32 Z1533 32),(R (R Z7291 u58 58) u74 74),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u48 Z2409 48),Z3990⟩,⟨⟨Z692,Z6718,Z692,Z692⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7494 u18 18),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R u123 (R (R Z3046 u115 115) u121 121) 123),Z4234⟩,⟨⟨Z1029,(R Z6908 u74 74),Z1029,Z1029⟩,⟨(R u48 Z2047 48),Z7711,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3325,Z4626⟩⟩,⟨⟨⟨(R Z165 u3 3),Z5277,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u123 Z1404 123),(R Z7149 u58 58),(R u123 Z1404 123),(R u123 Z1404 123)⟩,Z2314,Z3716⟩,⟨⟨Z512,Z6346,Z512,Z512⟩,⟨(R u32 Z1576 32),(R Z7332 u85 85),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u112 Z2472 112),Z4054⟩,⟨⟨Z762,(R Z6755 u74 74),Z762,Z762⟩,⟨(R u116 Z1863 116),(R (R Z7536 u18 18) u58 58),(R u116 Z1863 116),(R u116 Z1863 116)⟩,Z3109,Z4342⟩,⟨⟨(R u118 Z1137 118),(R (R Z6956 u18 18) u58 58),(R u118 Z1137 118),(R u118 Z1137 118)⟩,Z2110,Z3413,Z4690⟩⟩,⟨⟨⟨Z288,Z6042,Z288,Z288⟩,⟨(R u96 Z1446 96),(R (R (R Z7203 u18 18) u74 74) u85 85),(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2342,Z3828⟩,⟨⟨Z568,(R Z6450 u85 85),Z568,Z568⟩,⟨(R u96 Z1608 96),(R (R Z7399 u18 18) u85 85),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u116 Z2674 116),Z4110⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6798 u18 18),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u118 Z1953 118),(R Z7585 u58 58),(R u118 Z1953 118),(R u118 Z1953 118)⟩,(R (R Z3184 u54 54) u58 58),Z4442⟩,⟨⟨(R Z1195 u85 85),Z6991,(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2189,Z3464,Z4763⟩⟩,⟨⟨⟨Z335,Z6134,Z335,Z335⟩,⟨Z1504,(R (R Z7231 u74 74) u85 85),Z1504,Z1504⟩,(R u112 Z2376 112),Z3874⟩,⟨⟨Z634,Z6599,Z634,Z634⟩,⟨(R u96 Z1658 96),(R (R Z7431 u58 58) u85 85),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u119 (R (R Z2839 u115 115) u117 117) 119),(R Z4174 u120 120)⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z6848,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u119 Z2009 119),(R Z7652 u85 85),(R u119 Z2009 119),(R u119 Z2009 119)⟩,(R u123 Z3250 123),Z4526⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z7060,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R u123 Z2232 123),Z3559,Z4897⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z5139,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1362,Z7099,Z1362,Z1362⟩,(R u112 Z2285 112),Z3665⟩,⟨⟨Z401,(R Z6246 u85 85),Z401,Z401⟩,⟨(R u96 Z1548 96),Z7300,(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2429 112),Z4006⟩,⟨⟨Z705,Z6723,Z705,Z705⟩,⟨(R (R Z1815 u67 67) u115 115),(R (R Z7503 u18 18) u85 85),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,Z3052,Z4250⟩,⟨⟨(R u116 Z1035 116),(R Z6916 u74 74),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u112 Z2061 112),(R Z7773 u58 58),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3333,Z4646⟩⟩,⟨⟨⟨Z186,(R Z5743 u120 120),Z186,Z186⟩,⟨Z1413,(R Z7175 u74 74),Z1413,Z1413⟩,Z2326,Z3735⟩,⟨⟨Z531,(R Z6358 u18 18),Z531,Z531⟩,⟨(R u32 Z1580 32),(R (R Z7340 u58 58) u85 85),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u112 Z2476 112),Z4066⟩,⟨⟨Z766,(R Z6763 u74 74),Z766,Z766⟩,⟨Z1873,(R Z7545 u18 18),Z1873,Z1873⟩,(R (R Z3130 u53 53) u57 57),Z4378⟩,⟨⟨(R Z1142 u85 85),(R Z6968 u58 58),(R Z1142 u85 85),(R Z1142 u85 85)⟩,Z2136,Z3433,Z4706⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z6054 u85 85),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u96 Z1456 96),(R (R Z7208 u18 18) u74 74),(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z2346,Z3854⟩,⟨⟨Z599,(R Z6463 u85 85),Z599,Z599⟩,⟨(R u96 Z1643 96),(R Z7404 u18 18),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u116 (R (R Z2678 u114 114) u115 115) 116),Z4134⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6810,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u118 Z1966 118),Z7604,(R u118 Z1966 118),(R u118 Z1966 118)⟩,(R u118 Z3192 118),Z4462⟩,⟨⟨(R u32 Z1219 32),Z7008,(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R Z2212 u59 59),Z3505,Z4799⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R Z6174 u74 74),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R Z1513 u85 85),(R Z7240 u74 74),(R Z1513 u85 85),(R Z1513 u85 85)⟩,(R u112 Z2386 112),Z3879⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z6627,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u34 Z1723 34),Z7443,(R u34 Z1723 34),(R u34 Z1723 34)⟩,Z2984,Z4198⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z6856,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R u119 Z2017 119),(R Z7660 u85 85),(R u119 Z2017 119),(R u119 Z2017 119)⟩,(R u48 (R u32 Z3274 32) 48),(R Z4538 u120 120)⟩,⟨⟨Z1307,(R Z7070 u85 85),Z1307,Z1307⟩,Z2242,Z3566,Z4912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5145,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u123 Z1390 123),(R Z7107 u85 85),(R u123 Z1390 123),(R u123 Z1390 123)⟩,Z2295,Z3680⟩,⟨⟨Z471,Z6298,Z471,Z471⟩,⟨(R u96 Z1558 96),(R Z7309 u18 18),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2433 112),Z4022⟩,⟨⟨Z721,Z6735,Z721,Z721⟩,⟨(R u34 Z1820 34),(R (R Z7511 u18 18) u85 85),(R u34 Z1820 34),(R u34 Z1820 34)⟩,(R u123 (R u116 Z3080 116) 123),Z4274⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z6931,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R u112 Z2074 112),(R Z7795 u58 58),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3352,(R Z4660 u120 120)⟩⟩,⟨⟨⟨(R Z190 u67 67),(R Z5962 u74 74),(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u32 Z1424 32),(R Z7187 u74 74),(R u32 Z1424 32),(R u32 Z1424 32)⟩,Z2332,Z3759⟩,⟨⟨Z545,(R (R Z6389 u18 18) u58 58),Z545,Z545⟩,⟨(R u96 Z1600 96),(R Z7367 u58 58),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2481 112),Z4078⟩,⟨⟨Z773,Z6771,Z773,Z773⟩,⟨Z1899,(R Z7569 u85 85),Z1899,Z1899⟩,Z3141,Z4402⟩,⟨⟨Z1160,(R Z6974 u85 85),Z1160,Z1160⟩,(R Z2159 u58 58),Z3446,Z4730⟩⟩,⟨⟨⟨Z308,Z6076,Z308,Z308⟩,⟨Z1483,(R Z7216 u74 74),Z1483,Z1483⟩,(R u48 Z2350 48),Z3862⟩,⟨⟨(R Z613 u74 74),(R Z6490 u85 85),(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1647 96),Z7412,(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R (R u118 (R (R Z2783 u114 114) u117 117) 118) u120 120),Z4148⟩,⟨⟨Z923,(R Z6820 u85 85),Z923,Z923⟩,⟨Z1978,(R Z7615 u58 58),Z1978,Z1978⟩,(R u118 Z3202 118),Z4478⟩,⟨⟨(R u96 Z1235 96),Z7021,(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2219,Z3522,Z4833⟩⟩,⟨⟨⟨Z353,(R (R Z6186 u74 74) u85 85),Z353,Z353⟩,⟨(R Z1517 u85 85),(R Z7258 u74 74),(R Z1517 u85 85),(R Z1517 u85 85)⟩,(R u112 Z2390 112),Z3883⟩,⟨⟨Z660,Z6649,Z660,Z660⟩,⟨(R u50 (R u34 Z1728 34) 50),(R Z7465 u58 58),(R u50 (R u34 Z1728 34) 50),(R u50 (R u34 Z1728 34) 50)⟩,(R (R Z2993 u114 114) u121 121),Z4212⟩,⟨⟨Z1018,Z6868,Z1018,Z1018⟩,⟨(R u119 Z2022 119),(R Z7672 u85 85),(R u119 Z2022 119),(R u119 Z2022 119)⟩,(R u112 (R u96 Z3300 96) 112),Z4566⟩,⟨⟨Z1335,Z7081,Z1335,Z1335⟩,(R u48 Z2249 48),Z3615,Z5003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z5065,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1354 u74 74),(R Z7087 u18 18),(R Z1354 u74 74),(R Z1354 u74 74)⟩,(R u112 Z2269 112),Z3620⟩,⟨⟨Z380,(R Z6207 u74 74),Z380,Z380⟩,⟨(R u32 Z1530 32),(R Z7271 u74 74),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u48 Z2406 48),Z3978⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z6713,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u34 (R Z1734 u33 33) 34),(R Z7490 u18 18),(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,(R u123 Z3032 123),Z4226⟩,⟨⟨(R u116 Z1025 116),(R Z6904 u74 74),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u48 Z2035 48),Z7704,(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3320,Z4602⟩⟩,⟨⟨⟨Z161,Z5213,Z161,Z161⟩,⟨(R u123 Z1399 123),(R Z7125 u58 58),(R u123 Z1399 123),(R u123 Z1399 123)⟩,Z2309,Z3704⟩,⟨⟨(R Z481 u9 9),Z6322,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u32 Z1573 32),Z7323,(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u48 Z2456 48),Z4038⟩,⟨⟨Z748,(R Z6751 u74 74),Z748,Z748⟩,⟨(R u34 Z1833 34),(R Z7521 u18 18),(R u34 Z1833 34),(R u34 Z1833 34)⟩,(R u116 Z3093 116),Z4326⟩,⟨⟨Z1103,(R Z6950 u18 18),Z1103,Z1103⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3395,Z4674⟩⟩,⟨⟨⟨Z263,Z6030,Z263,Z263⟩,⟨(R u96 Z1440 96),(R Z7194 u74 74),(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2339,Z3764⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z6414,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1605 96),Z7382,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2487 112),Z4102⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6793 u18 18),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u34 Z1931 34),Z7579,(R u34 Z1931 34),(R u34 Z1931 34)⟩,(R (R Z3157 u117 117) u121 121),Z4426⟩,⟨⟨(R u119 Z1192 119),Z6984,(R u119 Z1192 119),(R u119 Z1192 119)⟩,(R (R Z2186 u74 74) u98 98),Z3456,Z4754⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z6111,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1498,(R (R Z7227 u74 74) u85 85),Z1498,Z1498⟩,(R u48 Z2363 48),Z3870⟩,⟨⟨Z621,Z6574,Z621,Z621⟩,⟨(R u96 Z1653 96),(R Z7425 u85 85),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R (R u119 (R (R Z2835 u115 115) u117 117) 119) u120 120),Z4166⟩,⟨⟨Z936,Z6831,Z936,Z936⟩,⟨Z2004,(R Z7636 u85 85),Z2004,Z2004⟩,(R Z3235 u55 55),Z4514⟩,⟨⟨Z1255,Z7053,Z1255,Z1255⟩,(R u123 Z2227 123),Z3553,Z4868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5106,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1358 u74 74),(R Z7095 u85 85),(R Z1358 u74 74),(R Z1358 u74 74)⟩,(R u112 Z2279 112),Z3649⟩,⟨⟨Z391,(R Z6231 u74 74),Z391,Z391⟩,⟨(R u32 Z1535 32),(R Z7295 u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u48 Z2410 48),Z3994⟩,⟨⟨Z694,(R Z6719 u85 85),Z694,Z694⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z7498 u18 18) u58 58),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R u123 (R (R Z3047 u115 115) u121 121) 123),Z4236⟩,⟨⟨(R u116 Z1030 116),(R Z6909 u74 74),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u48 Z2048 48),(R Z7715 u58 58),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3326,Z4630⟩⟩,⟨⟨⟨Z179,Z5422,Z179,Z179⟩,⟨(R u123 Z1405 123),Z7151,(R u123 Z1405 123),(R u123 Z1405 123)⟩,Z2315,Z3719⟩,⟨⟨Z518,(R Z6350 u18 18),Z518,Z518⟩,⟨(R u32 Z1577 32),(R Z7334 u85 85),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u112 Z2473 112),Z4058⟩,⟨⟨Z763,(R Z6756 u74 74),Z763,Z763⟩,⟨(R u116 Z1864 116),(R Z7538 u18 18),(R u116 Z1864 116),(R u116 Z1864 116)⟩,Z3115,Z4358⟩,⟨⟨(R u118 Z1139 118),(R Z6958 u18 18),(R u118 Z1139 118),(R u118 Z1139 118)⟩,(R (R Z2133 u73 73) u121 121),Z3417,(R Z4694 u120 120)⟩⟩,⟨⟨⟨Z293,(R Z6046 u18 18),Z293,Z293⟩,⟨(R u96 Z1450 96),(R (R Z7204 u18 18) u74 74),(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2343,Z3829⟩,⟨⟨Z588,(R Z6451 u85 85),Z588,Z588⟩,⟨(R u32 Z1629 32),(R Z7400 u18 18),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R (R u116 (R (R Z2675 u114 114) u115 115) 116) u120 120),Z4122⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6799 u18 18),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1954,Z7597,Z1954,Z1954⟩,(R u118 Z3189 118),Z4446⟩,⟨⟨Z1201,Z7001,Z1201,Z1201⟩,Z2191,Z3465,Z4769⟩⟩,⟨⟨⟨Z336,Z6138,Z336,Z336⟩,⟨Z1505,(R (R (R Z7235 u58 58) u74 74) u85 85),Z1505,Z1505⟩,(R u112 Z2377 112),Z3875⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z6602,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7433 u85 85),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R (R Z2861 u52 52) u54 54) u55 55),Z4178⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z6849,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u119 Z2013 119),(R Z7653 u85 85),(R u119 Z2013 119),(R u119 Z2013 119)⟩,(R u119 Z3252 119),Z4530⟩,⟨⟨(R (R Z1304 u73 73) u121 121),(R Z7065 u58 58),(R (R Z1304 u73 73) u121 121),(R (R Z1304 u73 73) u121 121)⟩,(R u123 Z2234 123),Z3560,Z4903⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z5141,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1371,Z7100,Z1371,Z1371⟩,(R u112 Z2286 112),Z3666⟩,⟨⟨Z403,Z6262,Z403,Z403⟩,⟨(R u96 Z1549 96),Z7306,(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2430 112),Z4010⟩,⟨⟨Z706,Z6730,Z706,Z706⟩,⟨(R (R Z1817 u67 67) u115 115),(R (R Z7504 u18 18) u85 85),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,(R (R Z3075 u58 58) u59 59),Z4258⟩,⟨⟨Z1036,Z6919,Z1036,Z1036⟩,⟨(R u112 Z2065 112),Z7775,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3335,Z4654⟩⟩,⟨⟨⟨Z187,Z5745,Z187,Z187⟩,⟨(R u32 Z1414 32),(R (R Z7176 u74 74) u85 85),(R u32 Z1414 32),(R u32 Z1414 32)⟩,Z2327,Z3737⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z6366 u18 18),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1581 32),(R Z7342 u85 85),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u112 Z2477 112),Z4068⟩,⟨⟨Z768,Z6764,Z768,Z768⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R Z7549 u18 18) u58 58),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R (R Z3131 u53 53) u57 57),Z4390⟩,⟨⟨Z1148,Z6970,Z1148,Z1148⟩,(R u34 Z2145 34),Z3434,Z4708⟩⟩,⟨⟨⟨(R Z297 u69 69),Z6058,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1457 96),(R (R (R Z7212 u18 18) u58 58) u74 74),(R u96 Z1457 96),(R u96 Z1457 96)⟩,Z2347,Z3858⟩,⟨⟨Z600,(R Z6465 u85 85),Z600,Z600⟩,⟨(R u96 Z1644 96),(R (R Z7408 u18 18) u58 58),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u118 Z2780 118),Z4138⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6815 u58 58),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u118 Z1970 118),Z7605,(R u118 Z1970 118),(R u118 Z1970 118)⟩,(R u118 Z3193 118),Z4466⟩,⟨⟨(R u32 Z1221 32),Z7009,(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R Z2214 u59 59),Z3506,Z4805⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R Z6182 u74 74),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R Z1514 u85 85),(R (R Z7245 u58 58) u74 74),(R Z1514 u85 85),(R Z1514 u85 85)⟩,(R u112 Z2387 112),Z3880⟩,⟨⟨Z647,(R Z6641 u58 58),Z647,Z647⟩,⟨(R u50 (R u34 Z1724 34) 50),Z7453,(R u50 (R u34 Z1724 34) 50),(R u50 (R u34 Z1724 34) 50)⟩,Z2985,Z4202⟩,⟨⟨(R (R Z988 u67 67) u115 115),(R Z6860 u58 58),(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z2018,(R (R Z7664 u58 58) u85 85),Z2018,Z2018⟩,(R u48 (R u32 Z3280 32) 48),Z4542⟩,⟨⟨Z1310,Z7073,Z1310,Z1310⟩,(R u48 Z2243 48),Z3591,Z4926⟩⟩⟩,⟨⟨⟨⟨Z141,Z5146,Z141,Z141⟩,⟨(R u123 Z1395 123),(R Z7110 u85 85),(R u123 Z1395 123),(R u123 Z1395 123)⟩,Z2300,Z3684⟩,⟨⟨Z472,(R Z6302 u85 85),Z472,Z472⟩,⟨(R u96 Z1559 96),(R Z7311 u18 18),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2434 112),Z4024⟩,⟨⟨(R Z723 u74 74),Z6740,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u34 Z1822 34),(R Z7513 u18 18),(R u34 Z1822 34),(R u34 Z1822 34)⟩,(R u123 Z3081 123),Z4278⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z6935,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R Z2079 u120 120),(R Z7800 u58 58),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3384,Z4662⟩⟩,⟨⟨⟨(R Z191 u67 67),Z5970,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u32 Z1425 32),(R (R Z7188 u18 18) u74 74),(R u32 Z1425 32),(R u32 Z1425 32)⟩,Z2333,Z3760⟩,⟨⟨Z548,(R (R Z6390 u18 18) u58 58),Z548,Z548⟩,⟨(R u96 Z1601 96),Z7370,(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2482 112),Z4080⟩,⟨⟨Z774,Z6778,Z774,Z774⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z7570 u85 85),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,(R (R Z3152 u117 117) u121 121),Z4404⟩,⟨⟨Z1165,(R Z6975 u85 85),Z1165,Z1165⟩,Z2165,Z3447,Z4740⟩⟩,⟨⟨⟨Z309,(R Z6090 u58 58),Z309,Z309⟩,⟨Z1484,(R Z7218 u74 74),Z1484,Z1484⟩,(R u48 Z2352 48),Z3863⟩,⟨⟨(R Z614 u74 74),Z6506,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1648 96),Z7414,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u118 (R (R Z2785 u114 114) u117 117) 118),Z4150⟩,⟨⟨(R Z931 u114 114),(R Z6821 u85 85),(R Z931 u114 114),(R Z931 u114 114)⟩,⟨Z1988,Z7617,Z1988,Z1988⟩,Z3203,Z4482⟩,⟨⟨(R u96 Z1238 96),(R Z7035 u58 58),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u123 Z2223 123),Z3524,Z4852⟩⟩,⟨⟨⟨Z354,(R Z6190 u74 74),Z354,Z354⟩,⟨(R Z1518 u85 85),(R (R Z7262 u58 58) u74 74),(R Z1518 u85 85),(R Z1518 u85 85)⟩,(R u48 Z2402 48),Z3884⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z6651,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u50 (R u34 Z1729 34) 50),Z7467,(R u50 (R u34 Z1729 34) 50),(R u50 (R u34 Z1729 34) 50)⟩,(R (R Z2994 u114 114) u121 121),Z4214⟩,⟨⟨(R u116 Z1019 116),(R Z6887 u18 18),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u119 Z2023 119),(R (R Z7686 u58 58) u85 85),(R u119 Z2023 119),(R u119 Z2023 119)⟩,(R u112 (R u96 Z3306 96) 112),(R Z4574 u120 120)⟩,⟨⟨Z1338,(R Z7082 u18 18),Z1338,Z1338⟩,(R u48 Z2254 48),Z3616,Z5005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R Z5069 u120 120),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,⟨Z1355,(R Z7088 u18 18),Z1355,Z1355⟩,(R u112 Z2273 112),Z3641⟩,⟨⟨Z382,(R (R Z6222 u58 58) u74 74),Z382,Z382⟩,⟨(R u32 Z1531 32),(R (R Z7275 u58 58) u74 74),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u48 Z2407 48),Z3982⟩,⟨⟨Z671,(R Z6714 u74 74),Z671,Z671⟩,⟨Z1765,(R Z7492 u18 18),Z1765,Z1765⟩,(R u123 Z3035 123),Z4228⟩,⟨⟨Z1027,(R (R Z6905 u74 74) u85 85),Z1027,Z1027⟩,⟨(R u48 Z2038 48),Z7705,(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3321,(R Z4606 u120 120)⟩⟩,⟨⟨⟨(R Z163 u3 3),(R Z5264 u120 120),(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R u123 Z1401 123),(R Z7142 u58 58),(R u123 Z1401 123),(R u123 Z1401 123)⟩,Z2312,Z3706⟩,⟨⟨(R Z483 u9 9),Z6324,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u32 Z1574 32),Z7324,(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u48 Z2458 48),Z4046⟩,⟨⟨Z749,(R (R Z6752 u74 74) u85 85),Z749,Z749⟩,⟨(R u116 Z1852 116),(R Z7531 u18 18),(R u116 Z1852 116),(R u116 Z1852 116)⟩,Z3105,Z4330⟩,⟨⟨(R (R Z1121 u18 18) u54 54),(R Z6951 u18 18),(R (R Z1121 u18 18) u54 54),(R (R Z1121 u18 18) u54 54)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3397,Z4682⟩⟩,⟨⟨⟨Z267,(R Z6034 u74 74),Z267,Z267⟩,⟨(R u96 Z1444 96),(R Z7201 u74 74),(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2340,Z3823⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z6418,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1606 96),(R Z7396 u58 58),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u113 Z2520 113),Z4104⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6795 u18 18),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u34 Z1937 34),Z7580,(R u34 Z1937 34),(R u34 Z1937 34)⟩,Z3158,Z4430⟩,⟨⟨(R u119 Z1193 119),Z6985,(R u119 Z1193 119),(R u119 Z1193 119)⟩,(R (R Z2187 u74 74) u98 98),Z3460,Z4757⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R Z6114 u18 18),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1499,(R (R Z7229 u74 74) u85 85),Z1499,Z1499⟩,(R u48 Z2364 48),Z3871⟩,⟨⟨Z622,(R Z6590 u58 58),Z622,Z622⟩,⟨(R u96 Z1655 96),(R Z7426 u85 85),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R (R u119 (R (R Z2836 u115 115) u117 117) 119) u120 120),Z4170⟩,⟨⟨Z941,Z6832,Z941,Z941⟩,⟨(R u119 Z2006 119),(R (R Z7640 u58 58) u85 85),(R u119 Z2006 119),(R u119 Z2006 119)⟩,(R (R Z3236 u55 55) u59 59),Z4518⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z7056 u85 85),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R u123 Z2229 123),Z3555,Z4884⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z5107,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R Z1359 u74 74),Z7096,(R Z1359 u74 74),(R Z1359 u74 74)⟩,(R u112 Z2280 112),Z3651⟩,⟨⟨Z392,(R Z6238 u18 18),Z392,Z392⟩,⟨(R u96 Z1546 96),Z7298,(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u48 Z2411 48),Z3998⟩,⟨⟨Z695,Z6720,Z695,Z695⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z7500 u18 18),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R u123 (R (R Z3049 u115 115) u121 121) 123),(R Z4238 u120 120)⟩,⟨⟨(R u116 Z1031 116),(R Z6910 u74 74),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u48 Z2050 48),Z7717,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3327,(R Z4634 u120 120)⟩⟩,⟨⟨⟨Z184,Z5463,Z184,Z184⟩,⟨(R u123 Z1406 123),(R Z7155 u58 58),(R u123 Z1406 123),(R u123 Z1406 123)⟩,Z2318,Z3721⟩,⟨⟨Z519,(R Z6352 u18 18),Z519,Z519⟩,⟨(R u32 Z1578 32),(R Z7335 u85 85),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u112 Z2474 112),Z4062⟩,⟨⟨Z764,(R Z6757 u74 74),Z764,Z764⟩,⟨(R Z1866 u98 98),(R Z7539 u18 18),(R Z1866 u98 98),(R Z1866 u98 98)⟩,Z3121,Z4370⟩,⟨⟨(R u118 Z1140 118),(R Z6959 u85 85),(R u118 Z1140 118),(R u118 Z1140 118)⟩,(R (R Z2134 u73 73) u121 121),Z3427,Z4698⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z6048 u18 18),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u96 Z1451 96),(R (R Z7206 u18 18) u74 74),(R u96 Z1451 96),(R u96 Z1451 96)⟩,Z2344,Z3830⟩,⟨⟨Z590,(R Z6458 u85 85),Z590,Z590⟩,⟨(R u32 Z1633 32),(R Z7402 u18 18),(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R (R u116 (R (R Z2676 u114 114) u115 115) 116) u120 120),Z4126⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z6803 u18 18) u58 58),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u118 Z1958 118),Z7598,(R u118 Z1958 118),(R u118 Z1958 118)⟩,Z3190,Z4450⟩,⟨⟨(R u32 Z1210 32),Z7002,(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2200,Z3467,Z4773⟩⟩,⟨⟨⟨Z346,Z6142,Z346,Z346⟩,⟨Z1508,(R (R Z7237 u74 74) u85 85),Z1508,Z1508⟩,(R u112 Z2378 112),Z3876⟩,⟨⟨(R (R Z640 u5 5) u9 9),(R Z6618 u58 58),(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7435,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R Z2865 u52 52) u55 55),Z4186⟩,⟨⟨Z967,(R Z6853 u58 58),Z967,Z967⟩,⟨(R u119 Z2015 119),(R (R Z7657 u58 58) u85 85),(R u119 Z2015 119),(R u119 Z2015 119)⟩,(R u123 (R u119 Z3254 119) 123),Z4534⟩,⟨⟨(R (R Z1305 u73 73) u121 121),Z7067,(R (R Z1305 u73 73) u121 121),(R (R Z1305 u73 73) u121 121)⟩,(R u123 Z2235 123),Z3561,Z4904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5143,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1374,(R Z7104 u58 58),Z1374,Z1374⟩,(R u112 Z2287 112),Z3668⟩,⟨⟨Z404,(R Z6282 u58 58),Z404,Z404⟩,⟨(R u96 Z1556 96),(R Z7307 u18 18),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2431 112),Z4014⟩,⟨⟨Z717,(R Z6731 u74 74),Z717,Z717⟩,⟨Z1818,(R (R Z7505 u18 18) u85 85),Z1818,Z1818⟩,(R (R Z3077 u52 52) u59 59),Z4262⟩,⟨⟨Z1044,(R Z6920 u85 85),Z1044,Z1044⟩,⟨(R u112 Z2067 112),(R Z7779 u58 58),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3337,Z4656⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5883,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u32 Z1419 32),(R Z7177 u74 74),(R u32 Z1419 32),(R u32 Z1419 32)⟩,Z2328,Z3756⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z6368 u18 18),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1582 32),Z7345,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u112 Z2478 112),Z4070⟩,⟨⟨Z771,Z6766,Z771,Z771⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z7551 u18 18),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,Z3134,Z4394⟩,⟨⟨Z1149,(R Z6971 u85 85),Z1149,Z1149⟩,(R u34 Z2151 34),Z3437,(R Z4710 u120 120)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z6070,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u96 Z1458 96),(R (R Z7214 u18 18) u74 74),(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2348,Z3860⟩,⟨⟨Z611,(R Z6466 u85 85),Z611,Z611⟩,⟨(R u96 Z1645 96),(R Z7410 u18 18),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R (R u118 (R (R Z2781 u114 114) u117 117) 118) u120 120),Z4142⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6817,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1972 u98 98),(R Z7609 u58 58),(R Z1972 u98 98),(R Z1972 u98 98)⟩,Z3194,Z4470⟩,⟨⟨(R u96 Z1229 96),(R Z7013 u58 58),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2217,Z3519,Z4817⟩⟩,⟨⟨⟨(R Z351 u67 67),(R Z6184 u74 74),(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1515,(R Z7247 u74 74),Z1515,Z1515⟩,(R u112 Z2388 112),Z3881⟩,⟨⟨Z648,(R Z6642 u58 58),Z648,Z648⟩,⟨(R u50 (R u34 Z1726 34) 50),Z7460,(R u50 (R u34 Z1726 34) 50),(R u50 (R u34 Z1726 34) 50)⟩,Z2988,Z4206⟩,⟨⟨Z989,Z6862,Z989,Z989⟩,⟨(R u119 Z2019 119),(R Z7666 u85 85),(R u119 Z2019 119),(R u119 Z2019 119)⟩,(R u48 (R u32 Z3283 32) 48),Z4550⟩,⟨⟨Z1313,Z7074,Z1313,Z1313⟩,(R u48 Z2247 48),Z3613,Z4957⟩⟩⟩,⟨⟨⟨⟨Z158,Z5147,Z158,Z158⟩,⟨(R u123 Z1396 123),(R (R Z7115 u58 58) u85 85),(R u123 Z1396 123),(R u123 Z1396 123)⟩,Z2301,Z3699⟩,⟨⟨Z475,Z6306,Z475,Z475⟩,⟨(R u96 Z1560 96),(R Z7312 u18 18),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2435 112),Z4030⟩,⟨⟨Z724,(R Z6748 u74 74),Z724,Z724⟩,⟨Z1825,(R Z7514 u18 18),Z1825,Z1825⟩,(R u123 (R u116 Z3086 116) 123),(R Z4298 u120 120)⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z6937,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z2083,Z7802,Z2083,Z2083⟩,Z3385,Z4666⟩⟩,⟨⟨⟨Z247,Z5986,Z247,Z247⟩,⟨(R u32 Z1426 32),(R Z7189 u74 74),(R u32 Z1426 32),(R u32 Z1426 32)⟩,Z2334,Z3761⟩,⟨⟨Z557,(R (R Z6391 u18 18) u58 58),Z557,Z557⟩,⟨(R u96 Z1602 96),(R Z7374 u58 58),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u112 Z2483 112),Z4082⟩,⟨⟨Z775,Z6780,Z775,Z775⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z7571 u85 85),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R (R Z3153 u117 117) u121 121),(R Z4406 u120 120)⟩,⟨⟨(R Z1173 u55 55),(R (R Z6979 u58 58) u85 85),(R Z1173 u55 55),(R Z1173 u55 55)⟩,(R Z2183 u98 98),Z3451,Z4742⟩⟩,⟨⟨⟨Z310,Z6098,Z310,Z310⟩,⟨Z1485,(R Z7219 u74 74),Z1485,Z1485⟩,(R u48 Z2359 48),Z3866⟩,⟨⟨Z616,(R Z6522 u58 58),Z616,Z616⟩,⟨(R u96 Z1649 96),Z7415,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R (R u118 (R Z2786 u114 114) 118) u120 120),Z4154⟩,⟨⟨(R Z932 u114 114),(R Z6822 u85 85),(R Z932 u114 114),(R Z932 u114 114)⟩,⟨Z1990,(R Z7631 u58 58),Z1990,Z1990⟩,Z3207,Z4490⟩,⟨⟨(R u96 Z1241 96),(R (R Z7039 u18 18) u74 74),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2224,Z3525,Z4854⟩⟩,⟨⟨⟨Z377,(R Z6198 u74 74),Z377,Z377⟩,⟨Z1519,(R Z7264 u74 74),Z1519,Z1519⟩,(R u48 Z2403 48),Z3885⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R Z6705 u58 58),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u34 Z1730 34),(R Z7471 u58 58),(R u34 Z1730 34),(R u34 Z1730 34)⟩,(R (R Z2996 u114 114) u121 121),Z4216⟩,⟨⟨(R u116 Z1022 116),Z6888,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z2025,Z7697,Z2025,Z2025⟩,(R u112 (R u96 Z3309 96) 112),Z4582⟩,⟨⟨Z1342,(R (R Z7083 u18 18) u85 85),Z1342,Z1342⟩,(R u48 Z2259 48),Z3617,Z5006⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19995 ok19995)

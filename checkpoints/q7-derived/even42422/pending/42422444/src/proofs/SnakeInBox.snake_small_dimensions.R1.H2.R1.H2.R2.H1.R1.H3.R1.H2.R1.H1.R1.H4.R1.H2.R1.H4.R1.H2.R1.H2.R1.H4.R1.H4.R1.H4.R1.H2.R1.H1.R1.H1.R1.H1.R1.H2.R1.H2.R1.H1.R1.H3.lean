import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s32498 : Store4 := (node (node (node (node (node (node (lf 17314627618) (lf 3260743) (lf 8781397866791225835556) (lf 17314627618)) (node (lf 8855234388183685070992) (lf 9372062961325334003728) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5436465225) (lf 9371846808334429126708) (lf 5436465225) (lf 5436465225)) (node (lf 132507191861423) (lf 11006148641) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1252030385236410391) (lf 3252619) (lf 137454926381166) (lf 1252030385236410391)) (node (lf 8120639543) (lf 6715326497336932417564) (lf 8120639543) (lf 8120639543)) (node (lf 135804250415303) (lf 9371864833728054919240) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204310192311) (lf 14093918290) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 999903581619609750) (lf 711654505380560924) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 12819325111) (lf 7896161312436369653788) (lf 12819325111) (lf 12819325111)) (node (lf 14832853197) (lf 88519812956168) (lf 14832853197) (lf 14832853197)) (node (lf 9445881521099197104318) (lf 747687700647411724) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 101716168319113) (lf 963883575726948387) (lf 101716168319113) (lf 101716168319113)) (node (lf 48933166964805) (lf 8855274917277769089064) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676933) (lf 141303753916430) (lf 15906676933) (lf 15906676933)) (node (lf 3277083) (lf 945863679390810132) (lf 3277083) (lf 3277083)))) (node (node (node (lf 109962438312073) (lf 3195219) (lf 8560235096289913225252) (lf 109962438312073)) (node (lf 1482805) (lf 6641539518842936737816) (lf 1482805) (lf 1482805)) (node (lf 16174948553) (lf 9372080995515052818484) (lf 16174948553) (lf 16174948553)) (node (lf 9445818464107209818288) (lf 1071947978161569825) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 31337759301641) (lf 3416479) (lf 31337759301641) (lf 31337759301641)) (node (lf 16711622809) (lf 6862963500321660567580) (lf 16711622809) (lf 16711622809)) (node (lf 1777753) (lf 9371909871923351961676) (lf 1777753) (lf 1777753)) (node (lf 2056315) (lf 1157552661676752978) (lf 2056315) (lf 2056315))) (node (node (lf 1315079681179164706) (lf 963857187447529502) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 1056825) (lf 7895963155152276619294) (lf 1056825) (lf 1056825)) (node (lf 6376054815) (lf 1062938031873163272) (lf 6376054815) (lf 6376054815)) (node (lf 3252619) (lf 163854) (lf 3252619) (lf 3252619))) (node (node (lf 33538124849165) (lf 1135039055815114787) (lf 33538124849165) (lf 33538124849165)) (node (lf 128107668906183) (lf 9372026945722454507560) (lf 128107668906183) (lf 128107668906183)) (node (lf 136905372803241) (lf 141302814277652) (lf 136905372803241) (lf 136905372803241)) (node (lf 3227943) (lf 1126027458379579412) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1216014783430770703) (lf 3408225) (lf 127555295051826) (lf 1216014783430770703)) (node (lf 31339772796967) (lf 9297969744653746339864) (lf 31339772796967) (lf 31339772796967)) (node (lf 48933972369429) (lf 7822320309438543102010) (lf 48933972369429) (lf 48933972369429)) (node (lf 16980533429) (lf 13153894433) (lf 16980533429) (lf 16980533429))) (node (node (lf 1270046982769180699) (lf 711647908310794256) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1126004373065261234) (lf 8043591149838238384156) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14564368537) (lf 9298140911126400680014) (lf 14564368537) (lf 14564368537)) (node (lf 140204578660539) (lf 1157562559697469558) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 100617059377319) (lf 1134999473396146216) (lf 100617059377319) (lf 100617059377319)) (node (lf 2105521) (lf 7379535385880762466334) (lf 2105521) (lf 2105521)) (node (lf 778321) (lf 141299189956620) (lf 778321) (lf 778321)) (node (lf 3293449) (lf 1125991174495322126) (lf 3293449) (lf 3293449))) (node (node (lf 11142112670088899641358) (lf 6420169578360718196752) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 51132458639373) (lf 8855256906177794457646) (lf 51132458639373) (lf 51132458639373)) (node (lf 59930564993069) (lf 1157540563022135318) (lf 59930564993069) (lf 59930564993069)) (node (lf 3506479) (lf 8781451902290172985366) (lf 3506479) (lf 3506479)))) (node (node (node (lf 114361021759633) (lf 3359083) (lf 130855172161606) (lf 114361021759633)) (node (lf 135801968418983) (lf 9371864807339775852568) (lf 135801968418983) (lf 135801968418983)) (node (lf 1761367) (lf 9298113878533520130106) (lf 1761367) (lf 1761367)) (node (lf 1135040162306883764) (lf 1157562556342026308) (lf 1135040162306883764) (lf 1135040162306883764))) (node (node (lf 120958896832669) (lf 1080943082922860560) (lf 120958896832669) (lf 120958896832669)) (node (lf 12685058205) (lf 8855274910680699322396) (lf 12685058205) (lf 12685058205)) (node (lf 122060556427474) (lf 9298239996915272777818) (lf 122060556427474) (lf 122060556427474)) (node (lf 9445872513899808129212) (lf 9224173752363426136072) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 57727649128485) (lf 918834384642424867) (lf 57727649128485) (lf 57727649128485)) (node (lf 116561924391109) (lf 9298086841542593069086) (lf 116561924391109) (lf 116561924391109)) (node (lf 1777873) (lf 141298384551950) (lf 1777873) (lf 1777873)) (node (lf 3277077) (lf 945838390622994452) (lf 3277077) (lf 3277077))) (node (node (lf 3288703017) (lf 7822176171160722800656) (lf 3288703017) (lf 3288703017)) (node (lf 52232104501263) (lf 9371909855430677545006) (lf 52232104501263) (lf 52232104501263)) (node (lf 1135039063399366860) (lf 1318938) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3391803) (lf 11140382746) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 40134926016521) (lf 3408201) (lf 9076599815166644076580) (lf 40134926016521)) (node (lf 1378131176279400482) (lf 6641530511643681980440) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 7583965261) (lf 9298077846437966217268) (lf 7583965261) (lf 7583965261)) (node (lf 131957436039342) (lf 1044925284308811812) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 100615985504407) (lf 3375481) (lf 9076870056433054236754) (lf 100615985504407)) (node (lf 3825541145) (lf 7600770212876601507868) (lf 3825541145) (lf 3825541145)) (node (lf 135804116164807) (lf 7896161336625625464904) (lf 135804116164807) (lf 135804116164807)) (node (lf 1144050661371592886) (lf 17248878696) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 270361) (lf 918820090991108124) (lf 270361) (lf 270361)) (node (lf 12819292335) (lf 9371900838335818137628) (lf 12819292335) (lf 12819292335)) (node (lf 16980353237) (lf 141296371187720) (lf 16980353237) (lf 16980353237)) (node (lf 1056893) (lf 11140382732) (lf 1056893) (lf 1056893))) (node (node (lf 6789194545579406164104) (lf 1144027563506122787) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 48933166964745) (lf 7600959370658021179432) (lf 48933166964745) (lf 48933166964745)) (node (lf 15369543845) (lf 10804740116) (lf 15369543845) (lf 15369543845)) (node (lf 3522845) (lf 1126007667169984532) (lf 3522845) (lf 3522845)))) (node (node (node (lf 42334217707533) (lf 3342675) (lf 8707664934791293583398) (lf 42334217707533)) (node (lf 11363464596172608782372) (lf 8043492068447412797464) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 50033618231379) (lf 9371846809433940754486) (lf 50033618231379) (lf 50033618231379)) (node (lf 2056435) (lf 1157562554328760358) (lf 2056435) (lf 2056435))) (node (node (lf 84628054252200188107210772) (lf 3539325) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 34638576115739) (lf 6862972507520915324956) (lf 34638576115739) (lf 34638576115739)) (node (lf 5973385289) (lf 9298239989218691383372) (lf 5973385289) (lf 5973385289)) (node (lf 68727732002907) (lf 1157562557281550418) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 125906229469349) (lf 1080950779504255006) (lf 125906229469349) (lf 125906229469349)) (node (lf 1564857) (lf 6862972508620426952734) (lf 1564857) (lf 1564857)) (node (lf 14967070935) (lf 1125988426656464904) (lf 14967070935) (lf 14967070935)) (node (lf 3318163) (lf 10066509838) (lf 3318163) (lf 3318163))) (node (node (lf 11068532865974057410596) (lf 1135043453861691427) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 114912455598217) (lf 7527055302971760164908) (lf 114912455598217) (lf 114912455598217)) (node (lf 1117024664621449384) (lf 141303216979988) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3375401) (lf 738672804676976662) (lf 3375401) (lf 3375401)))) (node (node (node (lf 44531361898509) (lf 3514795) (lf 137450899849266) (lf 44531361898509)) (node (lf 65424633258007) (lf 7527109335172172431384) (lf 65424633258007) (lf 65424633258007)) (node (lf 48933972254741) (lf 9371846811632964010042) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980582581) (lf 945863679390810145) (lf 16980582581) (lf 16980582581))) (node (node (lf 15944730714125) (lf 783705503086960656) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094124061) (lf 7379517370382741323804) (lf 4094124061) (lf 4094124061)) (node (lf 1794139) (lf 9372062995410194464846) (lf 1794139) (lf 1794139)) (node (lf 1135045111048782010) (lf 9126969352) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 12215189671) (lf 981879282806915107) (lf 12215189671) (lf 12215189671)) (node (lf 581699) (lf 7896044219945569435678) (lf 581699) (lf 581699)) (node (lf 729121) (lf 2105356) (lf 729121) (lf 729121)) (node (lf 3293453) (lf 13153894414) (lf 3293453) (lf 3293453))) (node (node (lf 11879702695) (lf 7600761199080276983824) (lf 11879702695) (lf 11879702695)) (node (lf 12249124504285802504204) (lf 8043618181331607306286) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 68726792233005) (lf 1071945232067444758) (lf 68726792233005) (lf 68726792233005)) (node (lf 3309875) (lf 115458787917846) (lf 3309875) (lf 3309875)))) (node (node (node (lf 46731190542357) (lf 3342701) (lf 129756465823826) (lf 46731190542357)) (node (lf 135802505322647) (lf 9371900836136794882072) (lf 135802505322647) (lf 135802505322647)) (node (lf 65427317907539) (lf 9371909862027747311674) (lf 65427317907539) (lf 65427317907539)) (node (lf 69827109511223) (lf 1157540566243360838) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 52228882915351) (lf 702645107102547992) (lf 52228882915351) (lf 52228882915351)) (node (lf 16980091037) (lf 7822320292945868685340) (lf 16980091037) (lf 16980091037)) (node (lf 137453853434066) (lf 9372081016405773746266) (lf 137453853434066) (lf 137453853434066)) (node (lf 69826975227999) (lf 127552476479496) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 89464347826477860678582280) (lf 1144014369366392867) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1630279) (lf 8043744273325080887326) (lf 1630279) (lf 1630279)) (node (lf 1712289) (lf 108862456250382) (lf 1712289) (lf 1712289)) (node (lf 3211543) (lf 213012) (lf 3211543) (lf 3211543))) (node (node (lf 7583703081) (lf 7600833256674315042832) (lf 7583703081) (lf 7583703081)) (node (lf 12322920488879407095822) (lf 9372062977818008420398) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 1135037413527748780) (lf 141301337702426) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3440961) (lf 1071954575231434778) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1188989886728962057) (lf 3391821) (lf 8781541981979301953572) (lf 1188989886728962057)) (node (lf 133602945179827) (lf 7526974227183351070744) (lf 133602945179827) (lf 133602945179827)) (node (lf 7583965201) (lf 9298113875234985246772) (lf 7583965201) (lf 7583965201)) (node (lf 62129856946281) (lf 1157532867514368038) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 100066162573463) (lf 3473785) (lf 100066162573463) (lf 100066162573463)) (node (lf 12416639145) (lf 8855148809891132719132) (lf 12416639145) (lf 12416639145)) (node (lf 122609976533143) (lf 9371927884122838220872) (lf 122609976533143) (lf 122609976533143)) (node (lf 66528440295481) (lf 17248927854) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1319065) (lf 1080949679992365084) (lf 1319065) (lf 1319065)) (node (lf 17114325167) (lf 9150566931048665137180) (lf 17114325167) (lf 17114325167)) (node (lf 16980353181) (lf 882794046778015752) (lf 16980353181) (lf 16980353181)) (node (lf 2105597) (lf 13288128524) (lf 2105597) (lf 2105597))) (node (node (lf 8560118009301034123400) (lf 1135024762163740707) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 99135164195684672269221896) (lf 9371864816135868874792) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 62129453998121) (lf 107762944606228) (lf 62129453998121) (lf 62129453998121)) (node (lf 3178789) (lf 15570108436) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1207006484530069517) (lf 3359063) (lf 127554489745446) (lf 1207006484530069517)) (node (lf 12416622771) (lf 8043537104443686584344) (lf 12416622771) (lf 12416622771)) (node (lf 120410953392339) (lf 8855364996966898057270) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880275) (lf 17248436274) (lf 16577880275) (lf 16577880275))) (node (node (lf 972865490711134344) (lf 3441023) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 11584834534455804051482) (lf 8855220867485170778140) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 5973286937) (lf 9372081008709192351820) (lf 5973286937) (lf 5973286937)) (node (lf 69827243630651) (lf 1157562558757945448) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 125355869667493) (lf 1144001175226703902) (lf 125355869667493) (lf 125355869667493)) (node (lf 1548473) (lf 8043564129339985739806) (lf 1548473) (lf 1548473)) (node (lf 14967038159) (lf 88520752545804) (lf 14967038159) (lf 14967038159)) (node (lf 3449251) (lf 747687700647411726) (lf 3449251) (lf 3449251))) (node (node (lf 12684992677) (lf 5756068777307456864272) (lf 12684992677) (lf 12684992677)) (node (lf 8560226109437932765320) (lf 9371864818334892130348) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449976939) (lf 738672810918182934) (lf 7449976939) (lf 7449976939)) (node (lf 3391789) (lf 90170020102166) (lf 3391789) (lf 3391789)))) (node (node (node (lf 44533509398537) (lf 3228003) (lf 129755526299716) (lf 44533509398537)) (node (lf 101717107957927) (lf 7896107267041817853976) (lf 101717107957927) (lf 101717107957927)) (node (lf 12544200349672429617172) (lf 9371864826031473524794) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 16980418773) (lf 1044942876494856260) (lf 16980418773) (lf 16980418773))) (node (node (lf 51129237069837) (lf 918813493921603600) (lf 51129237069837) (lf 51129237069837)) (node (lf 8389107765) (lf 9297978754052024352796) (lf 8389107765) (lf 8389107765)) (node (lf 67626341195803) (lf 9372026969911710318676) (lf 67626341195803) (lf 67626341195803)) (node (lf 14020102025499227553884) (lf 801715503818293256) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 31338833174565) (lf 927837185984806947) (lf 31338833174565) (lf 31338833174565)) (node (lf 11953868503918762827842) (lf 9297996769550045495326) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 1827033) (lf 137449758998540) (lf 1827033) (lf 1827033)) (node (lf 3293455) (lf 15838576654) (lf 3293455) (lf 3293455))) (node (node (lf 16040452263) (lf 6346391609265000529936) (lf 16040452263) (lf 16040452263)) (node (lf 1062970472298815684) (lf 7600959373956556062766) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 139104396091621) (lf 90170758299674) (lf 139104396091621) (lf 139104396091621)) (node (lf 3424565) (lf 135249997512726) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1243039678521868309) (lf 3375473) (lf 129757942218856) (lf 1243039678521868309)) (node (lf 9076653869361651925142) (lf 9298140881439586730008) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426781003799) (lf 9371927876426256826426) (lf 65426781003799) (lf 65426781003799)) (node (lf 1684415537855774774) (lf 1157554859894734918) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 86440483642843358226989070) (lf 783709902542848024) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 4228341791) (lf 9371846795140289593372) (lf 4228341791) (lf 4228341791)) (node (lf 6241869853) (lf 9372081032898448162936) (lf 6241869853) (lf 6241869853)) (node (lf 115457138711704186097745982) (lf 137448081276936) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 92919941079177) (lf 981886979388424227) (lf 92919941079177) (lf 92919941079177)) (node (lf 1468220762757849154) (lf 9371927861033094037534) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 194620672196642) (lf 1056782) (lf 194620672196642) (lf 194620672196642)) (node (lf 3375385) (lf 1125990074983677972) (lf 3375385) (lf 3375385))) (node (node (lf 11879702673) (lf 8043618164838932889616) (lf 11879702673) (lf 11879702673)) (node (lf 1071978771065200838) (lf 7896026217641687826484) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 69826572574767) (lf 141304022384666) (lf 69826572574767) (lf 69826572574767)) (node (lf 3547567) (lf 14093533210) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 110512261243017) (lf 3359055) (lf 129753378816036) (lf 110512261243017)) (node (lf 1089973376620331187) (lf 9297861658262689251352) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 14027448465) (lf 9371909858729212428340) (lf 14027448465) (lf 14027448465)) (node (lf 132507192107241) (lf 1157540564095877158) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 963870386419859607) (lf 3219847) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12416622745) (lf 6862945485923151052828) (lf 12416622745) (lf 12416622745)) (node (lf 9076798002144061571222) (lf 9372081006510169096264) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 113643749955258445145505848) (lf 16778215457) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 417827) (lf 783713199668355102) (lf 417827) (lf 417827)) (node (lf 516145) (lf 9372062967922403770396) (lf 516145) (lf 516145)) (node (lf 8523604059) (lf 17248092168) (lf 8523604059) (lf 8523604059)) (node (lf 3187075) (lf 15972810764) (lf 3187075) (lf 3187075))) (node (node (lf 1532077) (lf 1117012562409111619) (lf 1532077) (lf 1532077)) (node (lf 128106595147973) (lf 9371909852132142661672) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789388489) (lf 1318932) (lf 132506789388489) (lf 132506789388489)) (node (lf 3309861) (lf 16778215444) (lf 3309861) (lf 3309861)))) (node (node (node (lf 43433863553039) (lf 3391835) (lf 137450094542886) (lf 43433863553039)) (node (lf 12416622757) (lf 7527082313574408159256) (lf 12416622757) (lf 12416622757)) (node (lf 133055538430163) (lf 9298140897932261146678) (lf 133055538430163) (lf 133055538430163)) (node (lf 16309182643) (lf 1157554858552557618) (lf 16309182643) (lf 16309182643))) (node (node (lf 32437673631771) (lf 684626310546522128) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325107) (lf 7379508363183486566428) (lf 12819325107) (lf 12819325107)) (node (lf 16711885015) (lf 9298122896727891165262) (lf 16711885015) (lf 16711885015)) (node (lf 140204713140467) (lf 1157560360137310318) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 10846928735012546469922) (lf 918826688061136936) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1515697) (lf 7896017198347805163550) (lf 1515697) (lf 1515697)) (node (lf 14966972575) (lf 90170758299660) (lf 14966972575) (lf 14966972575)) (node (lf 3178761) (lf 1071946878649925646) (lf 3178761) (lf 3178761))) (node (node (lf 130304812884133) (lf 8043465042451602014224) (lf 130304812884133) (lf 130304812884133)) (node (lf 1679437) (lf 9372080991117006307372) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 1157522970835828758) (lf 1941613) (lf 1941613)) (node (lf 3359023) (lf 91269531746326) (lf 3359023) (lf 3359023)))) (node (node (node (lf 82209907429036952849072136) (lf 3178857) (lf 9076743947946906239044) (lf 82209907429036952849072136)) (node (lf 105015642841255) (lf 7822338305145354944536) (lf 105015642841255) (lf 105015642841255)) (node (lf 14295916741) (lf 9298086856935755857978) (lf 14295916741) (lf 14295916741)) (node (lf 1135043461781422292) (lf 1071964474259128388) (lf 1135043461781422292) (lf 1135043461781422292))) (node (node (lf 12617777309) (lf 963849490866397200) (lf 12617777309) (lf 12617777309)) (node (lf 12685107381) (lf 7600896313666168111132) (lf 12685107381) (lf 12685107381)) (node (lf 12765696389844770185242) (lf 9372026971011221946454) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 14020102025498287898684) (lf 91268592222216) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 57727649128487) (lf 1144009971319816227) (lf 57727649128487) (lf 57727649128487)) (node (lf 117111747322053) (lf 7600977379558972555294) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810649) (lf 17247191054) (lf 1810649) (lf 1810649)) (node (lf 3457297) (lf 1062964968028782606) (lf 3457297) (lf 3457297))) (node (node (lf 1450033) (lf 7526983229984559317008) (lf 1450033) (lf 1450033)) (node (lf 129757137707204) (lf 7896134300734210031662) (lf 129757137707204) (lf 129757137707204)) (node (lf 132507057627309) (lf 97867339808794) (lf 132507057627309) (lf 132507057627309)) (node (lf 3424567) (lf 11006148634) (lf 3424567) (lf 3424567)))) (node (node (node (lf 30238650343447) (lf 3482023) (lf 130857722298476) (lf 30238650343447)) (node (lf 1515577) (lf 6198817663272125448220) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215052822) (lf 9298276008120105762874) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204444672183) (lf 1126008769299300422) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 104464343359638) (lf 1080947480969371672) (lf 104464343359638) (lf 104464343359638)) (node (lf 8523341879) (lf 9298077833243826683932) (lf 8523341879) (lf 8523341879)) (node (lf 8389369933) (lf 2105377) (lf 8389369933) (lf 8389369933)) (node (lf 140204310388959) (lf 91262015406092) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 101716168335497) (lf 1080976068271767587) (lf 101716168335497) (lf 101716168335497)) (node (lf 13826064583) (lf 7896026211044618059816) (lf 13826064583) (lf 13826064583)) (node (lf 1908965) (lf 129753177489422) (lf 1908965) (lf 1908965)) (node (lf 3490073) (lf 11945787412) (lf 3490073) (lf 3490073))) (node (node (lf 16174686381) (lf 9371864802941729341456) (lf 16174686381) (lf 16174686381)) (node (lf 1071978771065200838) (lf 7822320306140008218676) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 13503521126143666798638) (lf 801730904430362660) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3293509) (lf 16509747226) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 1122313) (lf 3293511) (lf 9076545771971115532324) (lf 1122313)) (node (lf 1466419) (lf 9372080975723843518480) (lf 1466419) (lf 1466419)) (node (lf 7583965263) (lf 7822338320538517733428) (lf 7583965263) (lf 7583965263)) (node (lf 140203773255855) (lf 11006910500) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1252047977422454807) (lf 3277175) (lf 137455463252086) (lf 1252047977422454807)) (node (lf 3825639465) (lf 6862900449926877265948) (lf 3825639465) (lf 3825639465)) (node (lf 119311441649815) (lf 8855365006862502707272) (lf 119311441649815) (lf 119311441649815)) (node (lf 1144050661371822294) (lf 17248698450) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 1318945) (lf 711654507528044572) (lf 1318945) (lf 1318945)) (node (lf 12819325103) (lf 8043735265026314502172) (lf 12819325103) (lf 12819325103)) (node (lf 16980353243) (lf 88519813005320) (lf 16980353243) (lf 16980353243)) (node (lf 9445881518900173848766) (lf 11006148620) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 128105521160357) (lf 981897974504865827) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259987013) (lf 9150422822457658785832) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676901) (lf 137449758998542) (lf 15906676901) (lf 15906676901)) (node (lf 3293467) (lf 1062957271447273492) (lf 3293467) (lf 3293467)))) (node (node (node (lf 900812294652559497) (lf 3227987) (lf 9076743930354720194596) (lf 900812294652559497)) (node (lf 33538661834789) (lf 6862900447727854010392) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027399313) (lf 7822257256844736544822) (lf 14027399313) (lf 14027399313)) (node (lf 9445818464106941382832) (lf 1157555957258895398) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 48929945346057) (lf 3441021) (lf 48929945346057) (lf 48929945346057)) (node (lf 1531963) (lf 8043555121041219354652) (lf 1531963) (lf 1531963)) (node (lf 5973401685) (lf 9150566957436944203852) (lf 5973401685) (lf 5973401685)) (node (lf 69827377979499) (lf 1157554860700041298) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 1315079681447600162) (lf 981871586225446942) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 1056817) (lf 8043537107742221467678) (lf 1056817) (lf 1056817)) (node (lf 8523604047) (lf 1157554855733985288) (lf 8523604047) (lf 8523604047)) (node (lf 3260675) (lf 137447140917262) (lf 3260675) (lf 3260675))) (node (node (lf 59927477723173) (lf 1135039055815114819) (lf 59927477723173) (lf 59927477723173)) (node (lf 119310502125705) (lf 9298275998224501112872) (lf 119310502125705) (lf 119310502125705)) (node (lf 132506789159081) (lf 129753177489428) (lf 132506789159081) (lf 132506789159081)) (node (lf 3260711) (lf 1126029657402867732) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1187857) (lf 3440993) (lf 129754318340146) (lf 1187857)) (node (lf 34638307680295) (lf 9371756720948718764056) (lf 34638307680295) (lf 34638307680295)) (node (lf 51132995625029) (lf 8043681238323460374586) (lf 51132995625029) (lf 51132995625029)) (node (lf 16309199029) (lf 13154656324) (lf 16309199029) (lf 16309199029))) (node (node (lf 1270064574955225115) (lf 711647910458277904) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1548349) (lf 9297969746852769595420) (lf 1548349) (lf 1548349)) (node (lf 16711885001) (lf 9371927887421373104206) (lf 16711885001) (lf 16711885001)) (node (lf 1144052860663513306) (lf 9126920200) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 100067236446375) (lf 837764092583575587) (lf 100067236446375) (lf 100067236446375)) (node (lf 2105505) (lf 7527109338470707314718) (lf 2105505) (lf 2105505)) (node (lf 761945) (lf 108862456250380) (lf 761945) (lf 761945)) (node (lf 3326217) (lf 11945787406) (lf 3326217) (lf 3326217))) (node (node (lf 11142328850567662002214) (lf 6641530507245635469328) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 59928551661581) (lf 9150404811357684154414) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930637) (lf 1044923634303172630) (lf 68727060930637) (lf 68727060930637)) (node (lf 3162419) (lf 107762206408726) (lf 3162419) (lf 3162419)))) (node (node (node (lf 936845490254913672) (lf 3391851) (lf 135253218738246) (lf 936845490254913672)) (node (lf 135801968418967) (lf 7896161310237346398232) (lf 135801968418967) (lf 135801968418967)) (node (lf 48934106587207) (lf 9371900854828492554298) (lf 48934106587207) (lf 48934106587207)) (node (lf 1135043460841767092) (lf 13288874054) (lf 1135043460841767092) (lf 1135043460841767092))) (node (node (lf 1302559) (lf 1134986279256350736) (lf 1302559) (lf 1302559)) (node (lf 16980091061) (lf 9150422815860589019164) (lf 16980091061) (lf 16980091061)) (node (lf 1126021967399051474) (lf 9372026973210245202010) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 2089087) (lf 107761266884616) (lf 2089087) (lf 2089087))) (node (node (lf 57727112224777) (lf 981884780365135907) (lf 57727112224777) (lf 57727112224777)) (node (lf 125358017413317) (lf 9371873817837565493278) (lf 125358017413317) (lf 125358017413317)) (node (lf 2105561) (lf 97867339808782) (lf 2105561) (lf 2105561)) (node (lf 3293461) (lf 1071939182068416532) (lf 3293461) (lf 3293461))) (node (node (lf 3288702993) (lf 8043537100045640073232) (lf 3288702993) (lf 3288702993)) (node (lf 61028197523471) (lf 8855419035764380090414) (lf 61028197523471) (lf 61028197523471)) (node (lf 1135039063399366828) (lf 1056794) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3350935) (lf 11945787418) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 40134926082057) (lf 3424585) (lf 107763145932836) (lf 40134926082057)) (node (lf 1378133375302656034) (lf 6715317487938654404632) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 5436448785) (lf 9371864822732938641460) (lf 5436448785) (lf 5436448785)) (node (lf 1144046262788145326) (lf 801732003941990438) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 118208171548823) (lf 3408249) (lf 9076870068527682142312) (lf 118208171548823)) (node (lf 8120639529) (lf 7822131141761518780444) (lf 8120639529) (lf 8120639529)) (node (lf 118211661586583) (lf 9298113886230101524552) (lf 118211661586583) (lf 118211661586583)) (node (lf 1144050111280234678) (lf 17248911468) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 270353) (lf 927827290380066844) (lf 270353) (lf 270353)) (node (lf 12819292319) (lf 8043744272225569259548) (lf 12819292319) (lf 12819292319)) (node (lf 14832803997) (lf 738678858701897736) (lf 14832803997) (lf 14832803997)) (node (lf 1056889) (lf 11945787404) (lf 1056889) (lf 1056889))) (node (node (lf 8560118009301034123428) (lf 1144027563506122819) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 57729259986953) (lf 8043681228427855724584) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 90170758299668) (lf 1908841) (lf 1908841)) (node (lf 3359007) (lf 13288128532) (lf 3359007) (lf 3359007)))) (node (node (node (lf 42334217805837) (lf 3391829) (lf 107763280150566) (lf 42334217805837)) (node (lf 11363464596172608782356) (lf 6715371531134182948888) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1522263958689046594) (lf 9298077847537477845046) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 1990867) (lf 1157532868319674418) (lf 1990867) (lf 1990867))) (node (node (lf 84628054252200188107210760) (lf 3359103) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 67624193450035) (lf 7527055294175667142684) (lf 67624193450035) (lf 67624193450035)) (node (lf 8120901717) (lf 9372026965513663807564) (lf 8120901717) (lf 8120901717)) (node (lf 68727732002875) (lf 1157554862176436328) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 125906229502117) (lf 1116979577059827742) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564849) (lf 7379481342685233922078) (lf 1564849) (lf 1564849)) (node (lf 14967070927) (lf 10804641804) (lf 14967070927) (lf 14967070927)) (node (lf 3326211) (lf 91262015455246) (lf 3326211) (lf 3326211))) (node (node (lf 11068532865974057410572) (lf 1135043453861691459) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 128106595131529) (lf 9371765739143089799212) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080992018976014504) (lf 137449758998548) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3424553) (lf 10066542614) (lf 3424553) (lf 3424553)))) (node (node (node (lf 26939175854089) (lf 3539297) (lf 108864805060676) (lf 26939175854089)) (node (lf 65424633159703) (lf 7822257240352062128152) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544200349672429731908) (lf 7822338323837052616762) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16711983317) (lf 945863684692525124) (lf 16711983317) (lf 16711983317))) (node (node (lf 33537051025429) (lf 783705504496336912) (lf 33537051025429) (lf 33537051025429)) (node (lf 8389107771) (lf 7527091322972686172188) (lf 8389107771) (lf 8389107771)) (node (lf 51133398278171) (lf 9298122900026426048596) (lf 51133398278171) (lf 51133398278171)) (node (lf 1144052310303523002) (lf 1125974681820758024) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 12215238823) (lf 1080958476085461027) (lf 12215238823) (lf 12215238823)) (node (lf 680003) (lf 8043618172535514284062) (lf 680003) (lf 680003)) (node (lf 1056849) (lf 141301337702412) (lf 1056849) (lf 1056849)) (node (lf 3326221) (lf 13288128526) (lf 3326221) (lf 3326221))) (node (node (lf 16040468655) (lf 8043483056850111528976) (lf 16040468655) (lf 16040468655)) (node (lf 100344827939109294114897932) (lf 8855274920576303972398) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13429788193594314407980) (lf 1157560354231730198) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3326259) (lf 127553416003606) (lf 3326259) (lf 3326259)))) (node (node (node (lf 46732801155093) (lf 3244399) (lf 130855977467986) (lf 46732801155093)) (node (lf 135801968320663) (lf 8043744270026546003992) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232641470487) (lf 8855419042361449857082) (lf 52232641470487) (lf 52232641470487)) (node (lf 66528440148023) (lf 1044943976006484038) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 34636696870927) (lf 702645109250031640) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564735) (lf 7896107269240841109532) (lf 1564735) (lf 1564735)) (node (lf 6241869909) (lf 9298276037806919712880) (lf 6241869909) (lf 6241869909)) (node (lf 69826975227967) (lf 129751499767816) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 89464347826477860678565896) (lf 1144014369366499382) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 12027664488512367419458) (lf 8855419026968287068190) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 9445732885817342951584) (lf 141300532297742) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3277079) (lf 135247849275412) (lf 3277079) (lf 3277079))) (node (node (lf 7583703057) (lf 7379481334988652527632) (lf 7583703057) (lf 7583703057)) (node (lf 100949364644900102929432590) (lf 9372080992216517935150) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1957999) (lf 141302814277658) (lf 1957999) (lf 1957999)) (node (lf 3473729) (lf 1125997771565187098) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 92919001391241) (lf 3440973) (lf 9076689887159191650340) (lf 92919001391241)) (node (lf 133603213615283) (lf 7822122132363240767512) (lf 133603213615283) (lf 133603213615283)) (node (lf 14027448525) (lf 9371900851529957670964) (lf 14027448525) (lf 14027448525)) (node (lf 111225898279995991998988336) (lf 891803996489564198) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 117658348617879) (lf 3506553) (lf 117658348617879) (lf 117658348617879)) (node (lf 12416639129) (lf 9150296715071022415900) (lf 12416639129) (lf 12416639129)) (node (lf 135804116066455) (lf 9298239987019668127816) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872528070710259417176) (lf 16509747233) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 1319057) (lf 1134992876326117404) (lf 1319057) (lf 1319057)) (node (lf 17114325151) (lf 9298140883638609985564) (lf 17114325151) (lf 17114325151)) (node (lf 1826911) (lf 891801246032773128) (lf 1826911) (lf 1826911)) (node (lf 2105593) (lf 14093533196) (lf 2105593) (lf 2105593))) (node (node (lf 8560118009301034107016) (lf 1144031961552699427) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 99135754527527676485861384) (lf 7896134297435675148328) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66527500509225) (lf 107760797122580) (lf 66527500509225) (lf 66527500509225)) (node (lf 3195173) (lf 15838576660) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1207006484530167821) (lf 3424599) (lf 129753513033766) (lf 1207006484530167821)) (node (lf 103915996995749) (lf 7600842268271616311320) (lf 103915996995749) (lf 103915996995749)) (node (lf 133605092925651) (lf 9150512902146787754038) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577880243) (lf 1157540564901183538) (lf 16577880243) (lf 16577880243))) (node (node (lf 972878685320454294) (lf 3473791) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 11585104751533025091634) (lf 9371729701549977747484) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 8120901657) (lf 8043744299713359953998) (lf 8120901657) (lf 8120901657)) (node (lf 69827243499579) (lf 1071986464491683948) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 125356406538405) (lf 1144001175226966046) (lf 125356406538405) (lf 125356406538405)) (node (lf 1548465) (lf 6715425577628246376478) (lf 1548465) (lf 1548465)) (node (lf 17114587351) (lf 141297310679052) (lf 17114587351) (lf 17114587351)) (node (lf 3482023) (lf 891802890870751246) (lf 3482023) (lf 3482023))) (node (node (lf 15906218149) (lf 5829855753602429288464) (lf 15906218149) (lf 15906218149)) (node (lf 8560262138234951729288) (lf 7896134299634698403884) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8255283307) (lf 747686058896179222) (lf 8255283307) (lf 8255283307)) (node (lf 3457325) (lf 7748371183765775745046) (lf 3457325) (lf 3457325)))) (node (node (node (lf 82208726765350394861289480) (lf 3260771) (lf 130855037943876) (lf 82208726765350394861289480)) (node (lf 101717107957911) (lf 8043681219631762702360) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311307530437) (lf 7822347331036307374138) (lf 119311307530437) (lf 119311307530437)) (node (lf 16980418741) (lf 1157552660737228868) (lf 16980418741) (lf 16980418741))) (node (node (lf 85837127663781805736280084) (lf 927820693310300176) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4094009373) (lf 9371765730346996776988) (lf 4094009373) (lf 4094009373)) (node (lf 67626072694811) (lf 9372081013107238862932) (lf 67626072694811) (lf 67626072694811)) (node (lf 14020102025499227553852) (lf 9127018504) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 22542605918217) (lf 963865983540641827) (lf 22542605918217) (lf 22542605918217)) (node (lf 1459208065542299714) (lf 9371783745845017919518) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 1827025) (lf 10804690958) (lf 1827025) (lf 1827025)) (node (lf 3375377) (lf 15972810766) (lf 3375377) (lf 3375377))) (node (node (lf 16040583343) (lf 6641539514444890226704) (lf 16040583343) (lf 16040583343)) (node (lf 120960239378628) (lf 8855337970971087274030) (lf 120960239378628) (lf 120960239378628)) (node (lf 132507057823917) (lf 90168610816026) (lf 132507057823917) (lf 132507057823917)) (node (lf 3506485) (lf 137449020801046) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1243039680132481045) (lf 3408241) (lf 130857453863016) (lf 1243039680132481045)) (node (lf 9076626847213796245654) (lf 9371927857734559154200) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65427317907479) (lf 9150666026733141884986) (lf 65427317907479) (lf 65427317907479)) (node (lf 140204444672243) (lf 1071965573770756166) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 86441664234464075638292494) (lf 819738699561877528) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 8523341883) (lf 7822338307344378200092) (lf 8523341883) (lf 8523341883)) (node (lf 6241820749) (lf 10805583884) (lf 6241820749) (lf 6241820749)) (node (lf 115457138711701987074490430) (lf 9076743914961557405704) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 128104447402149) (lf 981894675969933347) (lf 128104447402149) (lf 128104447402149)) (node (lf 118211393167559) (lf 9372026940224896368670) (lf 118211393167559) (lf 118211393167559)) (node (lf 1990885) (lf 2105358) (lf 1990885) (lf 1990885)) (node (lf 3408153) (lf 801731996492808212) (lf 3408153) (lf 3408153))) (node (node (lf 16174686383) (lf 7600959357463881646096) (lf 16174686383) (lf 16174686383)) (node (lf 122059751022790) (lf 7527109350565335220276) (lf 122059751022790) (lf 122059751022790)) (node (lf 62129856700463) (lf 747687700647411745) (lf 62129856700463) (lf 62129856700463)) (node (lf 3178821) (lf 15570108442) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 92369178460297) (lf 3457359) (lf 130852890460196) (lf 92369178460297)) (node (lf 133053122248883) (lf 9371648634557661675544) (lf 133053122248883) (lf 133053122248883)) (node (lf 14027432137) (lf 9371927873127721943092) (lf 14027432137) (lf 14027432137)) (node (lf 132507192107185) (lf 1044926383820439590) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 117659959279767) (lf 3244411) (lf 117659959279767) (lf 117659959279767)) (node (lf 16711622837) (lf 7379454319987958022172) (lf 16711622837) (lf 16711622837)) (node (lf 9076770979996205891734) (lf 9298113888429124780108) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13872528070709319761976) (lf 16778535034) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 1351717) (lf 819741998096760862) (lf 1351717) (lf 1351717)) (node (lf 499769) (lf 9372080982320913285148) (lf 499769) (lf 499769)) (node (lf 6376087583) (lf 1157540562082611208) (lf 6376087583) (lf 6376087583)) (node (lf 3195139) (lf 16509747212) (lf 3195139) (lf 3195139))) (node (node (lf 1532079) (lf 1135026961187029027) (lf 1532079) (lf 1532079)) (node (lf 110514274869385) (lf 9298140890235679752232) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789388457) (lf 115459526115348) (lf 132506789388457) (lf 132506789388457)) (node (lf 3326245) (lf 1108000964973576212) (lf 3326245) (lf 3326245)))) (node (node (node (lf 43433863667727) (lf 3440987) (lf 107764085456946) (lf 43433863667727)) (node (lf 12685058213) (lf 7822230218754297856024) (lf 12685058213) (lf 12685058213)) (node (lf 133055538446547) (lf 9372026953419035902006) (lf 133055538446547) (lf 133055538446547)) (node (lf 16980582643) (lf 1157560356110778418) (lf 16980582643) (lf 16980582643))) (node (node (lf 50029859676187) (lf 684626312694005776) (lf 50029859676187) (lf 50029859676187)) (node (lf 138001528610995) (lf 7527082315773431414812) (lf 138001528610995) (lf 138001528610995)) (node (lf 14564384921) (lf 9371909873022863589454) (lf 14564384921) (lf 14564384921)) (node (lf 140204713140411) (lf 1126030759531855982) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 1324083581899038754) (lf 927833887450095656) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1515681) (lf 8043591150937750011934) (lf 1515681) (lf 1515681)) (node (lf 17114587295) (lf 141298250317836) (lf 17114587295) (lf 17114587295)) (node (lf 3211529) (lf 1107975676205760526) (lf 3211529) (lf 3211529))) (node (node (lf 1062952877965025444) (lf 9371630615761105649680) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 59928820162629) (lf 7379517380278345973806) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727060930667) (lf 1157533965952270358) (lf 68727060930667) (lf 68727060930667)) (node (lf 3408175) (lf 97866601611286) (lf 3408175) (lf 3408175)))) (node (node (node (lf 82209907429036952849055752) (lf 3211625) (lf 115462009143366) (lf 82209907429036952849055752)) (node (lf 105015642841239) (lf 7896125281440327368728) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564368581) (lf 9371873833230728282170) (lf 14564368581) (lf 14564368581)) (node (lf 1135043461781422260) (lf 1157560357318737988) (lf 1135043461781422260) (lf 1135043461781422260))) (node (node (lf 14765260957) (lf 981863889644052496) (lf 14765260957) (lf 14765260957)) (node (lf 12685107373) (lf 7822257242551085383708) (lf 12685107373) (lf 12685107373)) (node (lf 138003542139091) (lf 9372062999808240975958) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599021) (lf 7748380183268449107976) (lf 16980599021) (lf 16980599021))) (node (node (lf 31338833174537) (lf 918833285130780707) (lf 31338833174537) (lf 31338833174537)) (node (lf 125907840344261) (lf 8043699237328807100446) (lf 125907840344261) (lf 125907840344261)) (node (lf 1810641) (lf 90170758299662) (lf 1810641) (lf 1810641)) (node (lf 3490065) (lf 882787994900283412) (lf 3490065) (lf 3490065))) (node (node (lf 3288719405) (lf 7895918111459421437968) (lf 3288719405) (lf 3288719405)) (node (lf 1062970472298815684) (lf 8855364992568851546158) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 139104127590605) (lf 141299189956634) (lf 139104127590605) (lf 139104127590605)) (node (lf 3473719) (lf 945846087204503578) (lf 3473719) (lf 3473719)))) (node (node (node (lf 47830836387863) (lf 3506545) (lf 135255768875116) (lf 47830836387863)) (node (lf 3825655861) (lf 6346391615862070296604) (lf 3825655861) (lf 3825655861)) (node (lf 119311441748167) (lf 9372062984415078187066) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775308983) (lf 1157562556476244038) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 122056529404054) (lf 1116976278525206552) (lf 122056529404054) (lf 122056529404054)) (node (lf 4228243487) (lf 9371864809538799108124) (lf 4228243487) (lf 4228243487)) (node (lf 6241755165) (lf 137449759055994) (lf 6241755165) (lf 6241755165)) (node (lf 9445881521099734106334) (lf 163852) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 128105521160359) (lf 1135019264605519907) (lf 128105521160359) (lf 128105521160359)) (node (lf 14362935495) (lf 9371765736944066543656) (lf 14362935495) (lf 14362935495)) (node (lf 15638241477) (lf 130852689133582) (lf 15638241477) (lf 15638241477)) (node (lf 3522841) (lf 945853783786012692) (lf 3522841) (lf 3522841))) (node (node (lf 11879653521) (lf 9371873810140984098832) (lf 11879653521) (lf 11879653521)) (node (lf 130856783569094) (lf 7896107282434980642868) (lf 130856783569094) (lf 130856783569094)) (node (lf 13503584176538449985582) (lf 1157522971775352868) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3342661) (lf 16778215450) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 22541666230281) (lf 3342663) (lf 9224119724561060380708) (lf 22541666230281)) (node (lf 32439284441139) (lf 5829873772398985314328) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436465169) (lf 7896125296833490157620) (lf 5436465169) (lf 5436465169)) (node (lf 139654084813006) (lf 17248321572) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 1252047979033067543) (lf 3309943) (lf 8707908153360427843666) (lf 1252047979033067543)) (node (lf 3825639449) (lf 7379409283991684235292) (lf 3825639449) (lf 3825639449)) (node (lf 122609976631495) (lf 9150512912042392404040) (lf 122609976631495) (lf 122609976631495)) (node (lf 1144050661371822262) (lf 15570108449) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 270367) (lf 774704900767768604) (lf 270367) (lf 270367)) (node (lf 12819325087) (lf 8855392004271011168284) (lf 12819325087) (lf 12819325087)) (node (lf 14832853149) (lf 725162012505718792) (lf 14832853149) (lf 14832853149)) (node (lf 2105473) (lf 1125990074983677964) (lf 2105473) (lf 2105473))) (node (node (lf 128104447385737) (lf 1080977167783411747) (lf 128104447385737) (lf 128104447385737)) (node (lf 40136939708425) (lf 9297996775047603634216) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876165) (lf 141304022384654) (lf 1876165) (lf 1876165)) (node (lf 3391773) (lf 1071964470836232212) (lf 3391773) (lf 3391773)))) (node (node (node (lf 24740957921293) (lf 3277139) (lf 9076870031144286797860) (lf 24740957921293)) (node (lf 29140480991253) (lf 7600770210677578252312) (lf 29140480991253) (lf 29140480991253)) (node (lf 16174948497) (lf 8043618185729653817398) (lf 16174948497) (lf 16174948497)) (node (lf 9445818463007429755056) (lf 1157560355305472038) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 31337759285257) (lf 3473789) (lf 31337759285257) (lf 31337759285257)) (node (lf 33539064487963) (lf 9297933718055750565916) (lf 33539064487963) (lf 33539064487963)) (node (lf 8120901719) (lf 9298140910026889052236) (lf 8120901719) (lf 8120901719)) (node (lf 69827377979483) (lf 1157555960211685458) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 99517413531813) (lf 981871586225709086) (lf 99517413531813) (lf 99517413531813)) (node (lf 96718788214909369626001440) (lf 6862963501421172195358) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6375989279) (lf 1071945231127920648) (lf 6375989279) (lf 6375989279)) (node (lf 3285391) (lf 738672804676943886) (lf 3285391) (lf 3285391))) (node (node (lf 59926403915789) (lf 1144046255204073507) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147913) (lf 9372062974519473537064) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835670185) (lf 141303082745876) (lf 136904835670185) (lf 136904835670185)) (node (lf 3309863) (lf 1126030756914511892) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9346855575561) (lf 3473761) (lf 130853829984306) (lf 9346855575561)) (node (lf 30239992635415) (lf 7822239225953552613400) (lf 30239992635415) (lf 30239992635415)) (node (lf 51132995624981) (lf 8855337977568157040698) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980582629) (lf 13154394180) (lf 16980582629) (lf 16980582629))) (node (node (lf 1270064576834273307) (lf 756683906732064784) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 4094124085) (lf 9371756723147742019612) (lf 4094124085) (lf 4094124085)) (node (lf 14564270233) (lf 9150666037728258162766) (lf 14564270233) (lf 14564270233)) (node (lf 1144052860663513274) (lf 1107960283042791432) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 100067236446375) (lf 918828887084204067) (lf 100067236446375) (lf 100067236446375)) (node (lf 9445588753034933305504) (lf 7600896314765679738910) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 761937) (lf 141300532297740) (lf 761937) (lf 761937)) (node (lf 3178765) (lf 1044932977064558606) (lf 3178765) (lf 3178765))) (node (node (lf 11142328850567662002190) (lf 6862891436130552741904) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 59929625468941) (lf 9297978763947629002798) (lf 59929625468941) (lf 59929625468941)) (node (lf 68727060930605) (lf 1157552657650221078) (lf 68727060930605) (lf 68727060930605)) (node (lf 3195187) (lf 9076680872263355498518) (lf 3195187) (lf 3195187)))) (node (node (node (lf 936845490254913672) (lf 3178861) (lf 137452242026566) (lf 936845490254913672)) (node (lf 105015642742935) (lf 8043735262827291246616) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106587159) (lf 8043744288718243676218) (lf 48934106587159) (lf 48934106587159)) (node (lf 2023543) (lf 17248600134) (lf 2023543) (lf 2023543))) (node (node (lf 17044242358287) (lf 1143993478645309456) (lf 17044242358287) (lf 17044242358287)) (node (lf 12684992669) (lf 9297996768450533867548) (lf 12684992669) (lf 12684992669)) (node (lf 137453853442267) (lf 9298276025712291807322) (lf 137453853442267) (lf 137453853442267)) (node (lf 69827243729007) (lf 108860778528776) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 89462576903014139050622984) (lf 1080963973643788342) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 125358554284229) (lf 8043735266125826129950) (lf 125358554284229) (lf 125358554284229)) (node (lf 1777825) (lf 141299189956622) (lf 1777825) (lf 1777825)) (node (lf 3326229) (lf 1107967979624251412) (lf 3326229) (lf 3326229))) (node (node (lf 7583703085) (lf 9371702673355143708688) (lf 7583703085) (lf 7583703085)) (node (lf 61029271330831) (lf 9371927869829187059758) (lf 61029271330831) (lf 61029271330831)) (node (lf 1080994217999302828) (lf 2105370) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3375425) (lf 1044932977064558618) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1188972293469110281) (lf 3457353) (lf 7748515306650433257508) (lf 1188972293469110281)) (node (lf 1378133375436873762) (lf 6862891440528599253016) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 7583965257) (lf 7822347327737772490804) (lf 7583965257) (lf 7583965257)) (node (lf 139654017433774) (lf 1157522971909570598) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 118209782161559) (lf 3424633) (lf 9224480049914646020200) (lf 118209782161559)) (node (lf 8120639513) (lf 7895918118056491204636) (lf 8120639513) (lf 8120639513)) (node (lf 135804116164759) (lf 9298122893429356281928) (lf 135804116164759) (lf 135804116164759)) (node (lf 2039929) (lf 15972810785) (lf 2039929) (lf 2039929))) (node (node (lf 1319071) (lf 981870486713819164) (lf 1319071) (lf 1319071)) (node (lf 17114325175) (lf 9298122869240100470812) (lf 17114325175) (lf 17114325175)) (node (lf 16980353229) (lf 747686057956655112) (lf 16980353229) (lf 16980353229)) (node (lf 1056881) (lf 1062947375842476044) (lf 1056881) (lf 1056881))) (node (node (lf 8560081976655523119240) (lf 1144030862041055299) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 57730333745221) (lf 9371846801737359360040) (lf 57730333745221) (lf 57730333745221)) (node (lf 66528037642313) (lf 91270269943828) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408159) (lf 1044943972181000212) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1206988891270283277) (lf 3424597) (lf 108862791794726) (lf 1206988891270283277)) (node (lf 11363464596172608667668) (lf 6862945483724127797272) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 1522266157712302146) (lf 9371864823832450269238) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 1990835) (lf 1157533967831318578) (lf 1990835) (lf 1990835))) (node (node (lf 84628054252200188107194376) (lf 3383707) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 67624193450011) (lf 7600842270470639566876) (lf 67624193450011) (lf 67624193450011)) (node (lf 5973385241) (lf 9298276018015710412876) (lf 5973385241) (lf 5973385241)) (node (lf 68727731871803) (lf 1157560359734657128) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 98967590600869) (lf 1134993975837745182) (lf 98967590600869) (lf 98967590600869)) (node (lf 1564833) (lf 7600842271570151194654) (lf 1564833) (lf 1564833)) (node (lf 17114587355) (lf 10804690956) (lf 17114587355) (lf 17114587355)) (node (lf 3350935) (lf 97859890528270) (lf 3350935) (lf 3350935))) (node (node (lf 90673421238059478307602444) (lf 1144050653250650179) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8560262142083443769540) (lf 8043618180232095678508) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1117020815994978472) (lf 88520752578582) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3457321) (lf 6125057705276382412822) (lf 3457321) (lf 3457321)))) (node (node (node (lf 26939175837705) (lf 3162467) (lf 115461874925636) (lf 26939175837705)) (node (lf 93694038668630720082395158) (lf 8043618169236979400728) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102762089264516544363790356) (lf 8043699252721969889338) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16711983285) (lf 945863682545041476) (lf 16711983285) (lf 16711983285))) (node (node (lf 51129237069845) (lf 837748700024881168) (lf 51129237069845) (lf 51129237069845)) (node (lf 4094074925) (lf 7822239228152575868956) (lf 4094074925) (lf 4094074925)) (node (lf 67626206978075) (lf 9371909876321398472788) (lf 67626206978075) (lf 67626206978075)) (node (lf 2072701) (lf 6567716504954852261896) (lf 2072701) (lf 2072701))) (node (node (lf 1384489) (lf 1135001672419213347) (lf 1384489) (lf 1384489)) (node (lf 1613893) (lf 8855274911780210950174) (lf 1613893) (lf 1613893)) (node (lf 106390194915959185433296928) (lf 141302814277644) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3211535) (lf 14093533198) (lf 3211535) (lf 3211535))) (node (node (lf 131403519221927) (lf 9371648630159615164432) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306155323589) (lf 9297996778346138517550) (lf 130306155323589) (lf 130306155323589)) (node (lf 13429734148749316948012) (lf 1125988427595989014) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3375413) (lf 129752439291926) (lf 3375413) (lf 3375413)))) (node (node (node (lf 46732801187861) (lf 3285391) (lf 135254024044626) (lf 46732801187861)) (node (lf 7010591510958326464662) (lf 9298122867041077215256) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426781003847) (lf 9150566947541339553850) (lf 65426781003847) (lf 65426781003847)) (node (lf 69826975031351) (lf 1157552660871446598) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 52228882915343) (lf 711652306357305368) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228341815) (lf 8043681221830785957916) (lf 4228341815) (lf 4228341815)) (node (lf 6241869901) (lf 9372063014101892137072) (lf 6241869901) (lf 6241869901)) (node (lf 115457138711704186634747966) (lf 130851011411976) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 97318121824421) (lf 918836583665713187) (lf 97318121824421) (lf 97318121824421)) (node (lf 1468216364308684866) (lf 9150566932148176764958) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 876611) (lf 270350) (lf 876611) (lf 876611)) (node (lf 3293463) (lf 747687700647411732) (lf 3293463) (lf 3293463))) (node (node (lf 11879702701) (lf 7527055287578597376016) (lf 11879702701) (lf 11879702701)) (node (lf 131405666967751) (lf 7379517383576880857140) (lf 131405666967751) (lf 131405666967751)) (node (lf 69826572574827) (lf 141303082745882) (lf 69826572574827) (lf 69826572574827)) (node (lf 3506497) (lf 13153894426) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 110511187435657) (lf 3457357) (lf 115459727441956) (lf 110511187435657)) (node (lf 133603213631667) (lf 7895909108658213191704) (lf 133603213631667) (lf 133603213631667)) (node (lf 14027448521) (lf 8043744285419708792884) (lf 14027448521) (lf 14027448521)) (node (lf 111225898279995991730552880) (lf 1157533967026012198) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 963870386419859607) (lf 3539321) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16711622839) (lf 9297870667660967264284) (lf 16711622839) (lf 16711622839)) (node (lf 9076798002144061571270) (lf 9372026963314640552008) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13872528070710259417144) (lf 16509837430) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 303139) (lf 756691603313459230) (lf 303139) (lf 303139)) (node (lf 516157) (lf 9371927859933582409756) (lf 516157) (lf 516157)) (node (lf 6376087639) (lf 1157533965012746248) (lf 6376087639) (lf 6376087639)) (node (lf 2105585) (lf 15570108428) (lf 2105585) (lf 2105585))) (node (node (lf 12550791341) (lf 1080983764853276707) (lf 12550791341) (lf 12550791341)) (node (lf 114912455614661) (lf 8855364989270316662824) (lf 114912455614661) (lf 114912455614661)) (node (lf 1621357445551554600) (lf 108862456250388) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3227941) (lf 15972810772) (lf 3227941) (lf 3227941)))) (node (node (node (lf 25840603766799) (lf 3539287) (lf 130853024677926) (lf 25840603766799)) (node (lf 12685058227) (lf 6715425574329711493144) (lf 12685058227) (lf 12685058227)) (node (lf 119861130461395) (lf 9371900852629469298742) (lf 119861130461395) (lf 119861130461395)) (node (lf 16846315731) (lf 1044932980890206258) (lf 16846315731) (lf 16846315731))) (node (node (lf 7969822190145161576584) (lf 3506559) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12685107379) (lf 6715425576528734748700) (lf 12685107379) (lf 12685107379)) (node (lf 14564384981) (lf 8855401038958056620110) (lf 14564384981) (lf 14564384981)) (node (lf 67627146502203) (lf 1157560360003092588) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 125356406571173) (lf 774711499381112872) (lf 125356406571173) (lf 125356406571173)) (node (lf 1548449) (lf 6862999530218191224862) (lf 1548449) (lf 1548449)) (node (lf 14967038111) (lf 10804740108) (lf 14967038111) (lf 14967038111)) (node (lf 3514795) (lf 11006148622) (lf 3514795) (lf 3514795))) (node (node (lf 15906349229) (lf 6198790635077291409424) (lf 15906349229) (lf 15906349229)) (node (lf 8560262142083443769480) (lf 9298140892434703007788) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8255299691) (lf 1157516373765963798) (lf 8255299691) (lf 8255299691)) (node (lf 3506477) (lf 8781388851895389683734) (lf 3506477) (lf 3506477)))) (node (node (node (lf 82209907356971112272592904) (lf 3309923) (lf 135253084520516) (lf 82209907356971112272592904)) (node (lf 135802102669491) (lf 9298059816646293913624) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510330785989) (lf 7896134307331279798330) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980287669) (lf 1062957275004371012) (lf 16980287669) (lf 16980287669))) (node (node (lf 85837127663781805736280076) (lf 927820693310562320) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8389107757) (lf 7379535384781250838556) (lf 8389107757) (lf 8389107757)) (node (lf 12765696389844770185298) (lf 9298140915524447191126) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 14020102025499227422780) (lf 90169080578056) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 57727112241189) (lf 981880382318559267) (lf 57727112241189) (lf 57727112241189)) (node (lf 1459212463588810818) (lf 7600959365160463040542) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 2105567) (lf 88520752545806) (lf 2105567) (lf 2105567)) (node (lf 3408145) (lf 16509747214) (lf 3408145) (lf 3408145))) (node (node (lf 131404458746023) (lf 6862900443329807499280) (lf 131404458746023) (lf 131404458746023)) (node (lf 129756332400836) (lf 9371846805035894243374) (lf 129756332400836) (lf 129756332400836)) (node (lf 139104396091597) (lf 91270269943834) (lf 139104396091597) (lf 139104396091597)) (node (lf 3359031) (lf 747687700647411738) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1243039680132513813) (lf 3441009) (lf 135255500439656) (lf 1243039680132513813)) (node (lf 9076653869361651826838) (lf 9372026936926361485336) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426780905495) (lf 9298239979323086733370) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775538359) (lf 1157555959406379078) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 86441664369572614550798358) (lf 981868287690563608) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4228309039) (lf 7896125283639350624284) (lf 4228309039) (lf 4228309039)) (node (lf 8389369941) (lf 10805583886) (lf 8389369941) (lf 8389369941)) (node (lf 140204578889967) (lf 97859890429964) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 97318121824393) (lf 927853678659469347) (lf 97318121824393) (lf 97318121824393)) (node (lf 117661570236615) (lf 9372080983420424912926) (lf 117661570236615) (lf 117661570236615)) (node (lf 1982692) (lf 115459526115342) (lf 1982692) (lf 1982692)) (node (lf 3424537) (lf 11140382740) (lf 3424537) (lf 3424537))) (node (node (lf 11879686313) (lf 8043681215233716191248) (lf 11879686313) (lf 11879686313)) (node (lf 130855844044998) (lf 7896044232040197341236) (lf 130855844044998) (lf 130855844044998)) (node (lf 69826438324303) (lf 747687708901818404) (lf 69826438324303) (lf 69826438324303)) (node (lf 3195205) (lf 15838576666) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 109961364504713) (lf 3490127) (lf 135250937036836) (lf 109961364504713)) (node (lf 133053390684339) (lf 6198817661073102192664) (lf 133053390684339) (lf 133053390684339)) (node (lf 16174948557) (lf 9298239976024551850036) (lf 16174948557) (lf 16174948557)) (node (lf 9445818464107210014928) (lf 1157552658723962918) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1253401) (lf 3375485) (lf 1253401) (lf 1253401)) (node (lf 12416524441) (lf 8043537106642709839900) (lf 12416524441) (lf 12416524441)) (node (lf 9076798002144061472918) (lf 9371900864724097204300) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130793) (lf 16778272890) (lf 16712130793) (lf 16712130793))) (node (node (lf 29140078370853) (lf 837756396606275614) (lf 29140078370853) (lf 29140078370853)) (node (lf 499761) (lf 6715371534432717832222) (lf 499761) (lf 499761)) (node (lf 6376054863) (lf 1044923633363648520) (lf 6376054863) (lf 6376054863)) (node (lf 3219847) (lf 16778215436) (lf 3219847) (lf 3219847))) (node (node (lf 12483674284) (lf 1144034160575987747) (lf 12483674284) (lf 12483674284)) (node (lf 128107132035271) (lf 9371927866530652176424) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108474212521) (lf 141301337702420) (lf 128108474212521) (lf 128108474212521)) (node (lf 3162407) (lf 1126015363751493652) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1216014782356914191) (lf 3318163) (lf 108863597101106) (lf 1216014782356914191)) (node (lf 846777897163571364) (lf 7896017195049270280216) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1744981) (lf 9372062982216054931510) (lf 1744981) (lf 1744981)) (node (lf 16712098005) (lf 1157562555134066738) (lf 16712098005) (lf 16712098005))) (node (node (lf 50031738724379) (lf 702640709056036880) (lf 50031738724379) (lf 50031738724379)) (node (lf 16845889723) (lf 7822230220953321111580) (lf 16845889723) (lf 16845889723)) (node (lf 14564368585) (lf 8855419053356566134862) (lf 14564368585) (lf 14564368585)) (node (lf 139105067229403) (lf 1157562559160598638) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 1324087979945549858) (lf 981877083783626787) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 2105529) (lf 6863008537417445982238) (lf 2105529) (lf 2105529)) (node (lf 778333) (lf 91270269943820) (lf 778333) (lf 778333)) (node (lf 3227913) (lf 11140382734) (lf 3227913) (lf 3227913))) (node (node (lf 1433647) (lf 5829873768000938803216) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 7600878309163263246382) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722712141) (lf 10805755926) (lf 62129722712141) (lf 62129722712141)) (node (lf 3440943) (lf 8560090973405255712790) (lf 3440943) (lf 3440943)))) (node (node (node (lf 96767761850504) (lf 3309929) (lf 127556637229126) (lf 96767761850504)) (node (lf 135802505322675) (lf 8043699234030272217112) (lf 135802505322675) (lf 135802505322675)) (node (lf 14832804037) (lf 7896161328929044070458) (lf 14832804037) (lf 14832804037)) (node (lf 1135043461781291188) (lf 1126007667169984545) (lf 1135043461781291188) (lf 1135043461781291188))) (node (node (lf 120958896832669) (lf 981863889644314640) (lf 120958896832669) (lf 120958896832669)) (node (lf 16980091067) (lf 7896044218846057807900) (lf 16980091067) (lf 16980091067)) (node (lf 138003676356819) (lf 9372081014206750490710) (lf 138003676356819) (lf 138003676356819)) (node (lf 16980598973) (lf 97865662087176) (lf 16980598973) (lf 16980598973))) (node (node (lf 57728185999399) (lf 981883680853491747) (lf 57728185999399) (lf 57728185999399)) (node (lf 125908377215173) (lf 8043708244528061857822) (lf 125908377215173) (lf 125908377215173)) (node (lf 2105565) (lf 91270269943822) (lf 2105565) (lf 2105565)) (node (lf 3522833) (lf 891795194289242132) (lf 3522833) (lf 3522833))) (node (node (lf 3288719377) (lf 8043492064049366286352) (lf 3288719377) (lf 3288719377)) (node (lf 1695823) (lf 9150512897748741242926) (lf 1695823) (lf 1695823)) (node (lf 139104127590573) (lf 108862456250394) (lf 139104127590573) (lf 139104127590573)) (node (lf 3522871) (lf 1125990074983677978) (lf 3522871) (lf 3522871)))) (node (node (node (lf 47832447000599) (lf 3539313) (lf 137454792163436) (lf 47832447000599)) (node (lf 3825655849) (lf 6420178592157042720796) (lf 3825655849) (lf 3825655849)) (node (lf 135804250415315) (lf 9372080998813587701818) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204310421719) (lf 14093533217) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 999903581619609750) (lf 1134990677303123992) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 8523341871) (lf 8043708243428550230044) (lf 8523341871) (lf 8523341871)) (node (lf 8389369885) (lf 88519812939784) (lf 8389369885) (lf 8389369885)) (node (lf 9445881521099734106302) (lf 137447140917260) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 128104447402121) (lf 1144026463994478627) (lf 128104447402121) (lf 128104447402121)) (node (lf 14362984647) (lf 7379535391378320605224) (lf 14362984647) (lf 14362984647)) (node (lf 15638241445) (lf 141303216979982) (lf 15638241445) (lf 15638241445)) (node (lf 3195163) (lf 1107983372787269652) (lf 3195163) (lf 3195163))) (node (node (lf 16174686377) (lf 9298113855443775946768) (lf 16174686377) (lf 16174686377)) (node (lf 1712209) (lf 8043681235024925491252) (lf 1712209) (lf 1712209)) (node (lf 140203907735759) (lf 882795697723179044) (lf 140203907735759) (lf 140203907735759)) (node (lf 3162439) (lf 7305658340891777351716) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 40133852274697) (lf 3375433) (lf 97867541135396) (lf 40133852274697)) (node (lf 11289668611578937106466) (lf 6198808653873847435288) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 5436448841) (lf 8043699249423435006004) (lf 5436448841) (lf 5436448841)) (node (lf 139654084812974) (lf 945846092506480676) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 1252047979033116695) (lf 3342711) (lf 9076843034835289964626) (lf 1252047979033116695)) (node (lf 8120639541) (lf 7526983236581629083676) (lf 8120639541) (lf 8120639541)) (node (lf 122609976631447) (lf 9371873840927309676616) (lf 122609976631447) (lf 122609976631447)) (node (lf 1117028513516011702) (lf 15570575464) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 270365) (lf 837755297094647836) (lf 270365) (lf 270365)) (node (lf 17114325179) (lf 9298113862040845713436) (lf 17114325179) (lf 17114325179)) (node (lf 14832804045) (lf 88519813054472) (lf 14832804045) (lf 14832804045)) (node (lf 1056895) (lf 801731996492808204) (lf 1056895) (lf 1056895))) (node (node (lf 128104984289417) (lf 1135020364117164067) (lf 128104984289417) (lf 128104984289417)) (node (lf 44535120453641) (lf 9371783751342576058408) (lf 44535120453641) (lf 44535120453641)) (node (lf 1876133) (lf 88520752545812) (lf 1876133) (lf 1876133)) (node (lf 3490077) (lf 1107993268392067092) (lf 3490077) (lf 3490077)))) (node (node (node (lf 42333143965709) (lf 3293523) (lf 97867675353126) (lf 42333143965709)) (node (lf 93089501971846011145191444) (lf 7822131139562495524888) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1728595) (lf 9297996782744185028662) (lf 1728595) (lf 1728595)) (node (lf 2023667) (lf 1125991177113255974) (lf 2023667) (lf 2023667))) (node (node (lf 48929945329673) (lf 3506557) (lf 48929945329673) (lf 48929945329673)) (node (lf 67624059232283) (lf 9371720694350722990108) (lf 67624059232283) (lf 67624059232283)) (node (lf 5973401625) (lf 9150666036628746534988) (lf 5973401625) (lf 5973401625)) (node (lf 69827377979451) (lf 1157560358258262098) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 125905692598437) (lf 1080950779503992862) (lf 125905692598437) (lf 125905692598437)) (node (lf 1564861) (lf 8043555122140730982430) (lf 1564861) (lf 1564861)) (node (lf 8523603999) (lf 1107974028146950152) (lf 8523603999) (lf 8523603999)) (node (lf 3293443) (lf 801723200399654926) (lf 3293443) (lf 3293443))) (node (node (lf 11068316686594672459788) (lf 1144046255204073539) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 128107132035269) (lf 9372080988917983051816) (lf 128107132035269) (lf 128107132035269)) (node (lf 1117024664621449416) (lf 130852689133588) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3326247) (lf 1126035154961088532) (lf 3326247) (lf 3326247)))) (node (node (node (lf 26939175854093) (lf 3490145) (lf 135251876560946) (lf 26939175854093)) (node (lf 65424633258023) (lf 9371765728147973521432) (lf 65424633258023) (lf 65424633258023)) (node (lf 46734814781461) (lf 9298059835337991585850) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980582613) (lf 17248583748) (lf 16980582613) (lf 16980582613))) (node (node (lf 1270064576834289691) (lf 774698303698001936) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 4094124077) (lf 6863008536317934354460) (lf 4094124077) (lf 4094124077)) (node (lf 16711884953) (lf 9372026966613175435342) (lf 16711884953) (lf 16711884953)) (node (lf 1144052860663316666) (lf 675614712372822024) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 11678318759) (lf 927836086473162787) (lf 11678318759) (lf 11678318759)) (node (lf 565315) (lf 7822257243650597011486) (lf 565315) (lf 565315)) (node (lf 1056857) (lf 1318924) (lf 1056857) (lf 1056857)) (node (lf 3244301) (lf 1071954575231434766) (lf 3244301) (lf 3244301))) (node (node (lf 91277957943850287122137102) (lf 7379400270195359711248) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12249124504285802504260) (lf 7822257252446690033710) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 62129722466349) (lf 1062938032812687382) (lf 62129722466349) (lf 62129722466349)) (node (lf 3277107) (lf 108861718052886) (lf 3277107) (lf 3277107)))) (node (node (node (lf 29139004497941) (lf 3244397) (lf 127557442535506) (lf 29139004497941)) (node (lf 135802505322663) (lf 9298113859841822457880) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426915254343) (lf 9298122885732774887482) (lf 65426915254343) (lf 65426915254343)) (node (lf 69827109511255) (lf 945864784204152902) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 34636696870935) (lf 1143993478645571600) (lf 34636696870935) (lf 34636696870935)) (node (lf 16980091053) (lf 9371783744745506291740) (lf 16980091053) (lf 16980091053)) (node (lf 137453719216338) (lf 9372063002007264231514) (lf 137453719216338) (lf 137453719216338)) (node (lf 69827243728991) (lf 115457848393736) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 89464347826477860678582308) (lf 1135007169977540662) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 125358554316997) (lf 9298113863140357341214) (lf 125358554316997) (lf 125358554316997)) (node (lf 2105553) (lf 107762944606222) (lf 2105553) (lf 2105553)) (node (lf 3162391) (lf 1125982378402168852) (lf 3162391) (lf 3162391))) (node (node (lf 3288670225) (lf 6420241635954756255760) (lf 3288670225) (lf 3288670225)) (node (lf 12322920488879407095878) (lf 9372026949020989390894) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 1135039063399170220) (lf 115459526115354) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3408193) (lf 1062947375842476058) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1188989886728896521) (lf 3490121) (lf 108862657576996) (lf 1188989886728896521)) (node (lf 102816619602099) (lf 7379400274593406222360) (lf 102816619602099) (lf 102816619602099)) (node (lf 5436416017) (lf 7896161325630509187124) (lf 5436416017) (lf 5436416017)) (node (lf 1974385) (lf 882796797234806822) (lf 1974385) (lf 1974385))) (node (node (lf 118209782210711) (lf 3449251) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639157) (lf 8043492070646436053020) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068487) (lf 9298140907827865796680) (lf 135804653068487) (lf 135804653068487)) (node (lf 66528440295513) (lf 15972966510) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1319069) (lf 981870486714081308) (lf 1319069) (lf 1319069)) (node (lf 12819226783) (lf 8855419025868775440412) (lf 12819226783) (lf 12819226783)) (node (lf 14832738461) (lf 801729253485199368) (lf 14832738461) (lf 14832738461)) (node (lf 2105599) (lf 13153894412) (lf 2105599) (lf 2105599))) (node (node (lf 8560118005452542083208) (lf 981902372551442467) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729259970569) (lf 8855355982071061905448) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642281) (lf 97867339808788) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490079) (lf 14093533204) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1207006483456327693) (lf 3539285) (lf 115459861659686) (lf 1207006483456327693)) (node (lf 101716973740197) (lf 7895963151853741735960) (lf 101716973740197) (lf 101716973740197)) (node (lf 1522266157846519874) (lf 7896134305132256542774) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 16846348531) (lf 11946696754) (lf 16846348531) (lf 16846348531))) (node (node (lf 828750302635278472) (lf 3408255) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 67623924949019) (lf 8043564128240474112028) (lf 67623924949019) (lf 67623924949019)) (node (lf 8120901705) (lf 9372062994310682837068) (lf 8120901705) (lf 8120901705)) (node (lf 69827243630683) (lf 1126027460996972648) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 1026919682631073957) (lf 1134993975838007326) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 2105535) (lf 7895990176750040891422) (lf 2105535) (lf 2105535)) (node (lf 14967070879) (lf 17247141900) (lf 14967070879) (lf 14967070879)) (node (lf 3416479) (lf 213006) (lf 3416479) (lf 3416479))) (node (node (lf 11879686309) (lf 1144052852273938499) (lf 11879686309) (lf 11879686309)) (node (lf 7969930299079227113608) (lf 9150503889449974857772) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1117024664621220008) (lf 738678859641421846) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3375405) (lf 7305649325995941199894) (lf 3375405) (lf 3375405)))) (node (node (node (lf 44531361882121) (lf 3195235) (lf 127556503011396) (lf 44531361882121)) (node (lf 93696104730989123407855654) (lf 7822320290746845429784) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12544200349672429731860) (lf 9298077849736501100602) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16711852213) (lf 1157540566109143108) (lf 16711852213) (lf 16711852213))) (node (node (lf 33537051025421) (lf 918813493921341456) (lf 33537051025421) (lf 33537051025421)) (node (lf 4094074909) (lf 8043600157037493141532) (lf 4094074909) (lf 4094074909)) (node (lf 52232909905947) (lf 9298239993616737894484) (lf 52232909905947) (lf 52232909905947)) (node (lf 68727732019261) (lf 82472499068936) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 26940786663461) (lf 1144008871808360492) (lf 26940786663461) (lf 26940786663461)) (node (lf 46734412161093) (lf 9150422816960100646942) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827037) (lf 141303082745868) (lf 1827037) (lf 1827037)) (node (lf 3244303) (lf 15570108430) (lf 3244303) (lf 3244303))) (node (node (lf 12819226791) (lf 6198817656675055681552) (lf 12819226791) (lf 12819226791)) (node (lf 130306960629957) (lf 9371783754641110941742) (lf 130306960629957) (lf 130306960629957)) (node (lf 13429788191944845393964) (lf 1157562553255018518) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3391797) (lf 130851950936086) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1243022086335823893) (lf 3309935) (lf 137453047332946) (lf 1243022086335823893)) (node (lf 9076653869361651925158) (lf 9371909843336049639448) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 47834326425623) (lf 9298140900131284402234) (lf 47834326425623) (lf 47834326425623)) (node (lf 1684412239320891446) (lf 1062958374515998790) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 52231030431771) (lf 756688304778575896) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228341807) (lf 9298059818845317169180) (lf 4228341807) (lf 4228341807)) (node (lf 8389369947) (lf 9372081028500401651824) (lf 8389369947) (lf 8389369947)) (node (lf 115457138711704186634616894) (lf 135249057988616) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 101716168335525) (lf 918836583665786938) (lf 101716168335525) (lf 101716168335525)) (node (lf 1468220762355195970) (lf 9298140884738121613342) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 876579) (lf 1318926) (lf 876579) (lf 876579)) (node (lf 3326231) (lf 11006148628) (lf 3326231) (lf 3326231))) (node (node (lf 11879702697) (lf 9371765723749927010320) (lf 11879702697) (lf 11879702697)) (node (lf 131406606491847) (lf 7527091336166825705524) (lf 131406606491847) (lf 131406606491847)) (node (lf 69826572574799) (lf 135250735710234) (lf 69826572574799) (lf 69826572574799)) (node (lf 3522881) (lf 13288128538) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 110512261177481) (lf 3490125) (lf 127554355527716) (lf 110512261177481)) (node (lf 102266796671155) (lf 8043483061248158040088) (lf 102266796671155) (lf 102266796671155)) (node (lf 16174948559) (lf 9298122882434240004148) (lf 16174948559) (lf 16174948559)) (node (lf 111225898279994892218925104) (lf 17248337958) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 117659959230615) (lf 3187075) (lf 117659959230615) (lf 117659959230615)) (node (lf 12416622761) (lf 9371657643955939688476) (lf 12416622761) (lf 12416622761)) (node (lf 8191327264458147414166) (lf 9372062992111659581512) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13872528070710259286072) (lf 17248993398) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 319523) (lf 774706000279396382) (lf 319523) (lf 319523)) (node (lf 516153) (lf 9372026939125384740892) (lf 516153) (lf 516153)) (node (lf 6376087631) (lf 10805641224) (lf 6376087631) (lf 6376087631)) (node (lf 3162371) (lf 15838576652) (lf 3162371) (lf 3162371))) (node (node (lf 1433773) (lf 1117012562409111587) (lf 1433773) (lf 1433773)) (node (lf 119310502125765) (lf 9150512894450206359592) (lf 119310502125765) (lf 119310502125765)) (node (lf 1621361843598065704) (lf 141300532297748) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3260709) (lf 16509747220) (lf 3260709) (lf 3260709)))) (node (node (node (lf 43432789811215) (lf 3359067) (lf 135251071254566) (lf 43432789811215)) (node (lf 12148170917) (lf 7379508360984463310872) (lf 12148170917) (lf 12148170917)) (node (lf 133055269994707) (lf 9371909859828724056118) (lf 133055269994707) (lf 133055269994707)) (node (lf 16846315699) (lf 1157552659529269298) (lf 16846315699) (lf 16846315699))) (node (node (lf 972878685320454280) (lf 3539327) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16845873339) (lf 6862999529118679597084) (lf 16845873339) (lf 16845873339)) (node (lf 14564384969) (lf 9150548944137946316878) (lf 14564384969) (lf 14564384969)) (node (lf 13946306040904549089338) (lf 1126029660020228204) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 1368103) (lf 783718698635870248) (lf 1368103) (lf 1368103)) (node (lf 2105533) (lf 7527082316872943042590) (lf 2105533) (lf 2105533)) (node (lf 17114587343) (lf 17247191052) (lf 17114587343) (lf 17114587343)) (node (lf 3547567) (lf 945846087204503566) (lf 3547567) (lf 3547567))) (node (node (lf 130304007577765) (lf 6862873421732043227152) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560262142083443753096) (lf 9372026947921477763116) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1630370142700273771) (lf 801729254424723478) (lf 1630370142700273771) (lf 1630370142700273771)) (node (lf 3522861) (lf 9224110709665224228886) (lf 3522861) (lf 3522861)))) (node (node (node (lf 82209907429036952849072140) (lf 3342691) (lf 137452107808836) (lf 82209907429036952849072140)) (node (lf 101717107859607) (lf 9371846792941266337816) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832804051) (lf 8043708259921224646714) (lf 14832804051) (lf 14832804051)) (node (lf 15369674933) (lf 1157554859760517188) (lf 15369674933) (lf 15369674933))) (node (node (lf 85837127663781805736230924) (lf 954842291477438480) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8389107741) (lf 7527109337371195686940) (lf 8389107741) (lf 8389107741)) (node (lf 12765570287955625000986) (lf 9371927891819419615318) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 114852675792889672121417788) (lf 7748371176069194350600) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 26940786663433) (lf 1080959575597105187) (lf 26940786663433) (lf 26940786663433)) (node (lf 1459212463857246274) (lf 8043681222930297585694) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 1826977) (lf 10804740110) (lf 1826977) (lf 1826977)) (node (lf 3440913) (lf 16778215438) (lf 3440913) (lf 3440913))) (node (node (lf 1071961176731410598) (lf 7379409277394614468624) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 129757137731789) (lf 9371864819434403758126) (lf 129757137731789) (lf 129757137731789)) (node (lf 139104396091565) (lf 141298384551962) (lf 139104396091565) (lf 139104396091565)) (node (lf 3408183) (lf 882795691481792538) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1237015) (lf 3457393) (lf 137454523727976) (lf 1237015)) (node (lf 9076653868811560468630) (lf 9372080980121890029592) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038939215151126) (lf 9372026955618059157562) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204444672215) (lf 1157560357452955718) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 86441664369572614550765582) (lf 981868287690825752) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4228309023) (lf 8043699236229295472668) (lf 4228309023) (lf 4228309023)) (node (lf 6241820701) (lf 10805583892) (lf 6241820701) (lf 6241820701)) (node (lf 140204578824383) (lf 114700) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 128104984289447) (lf 981896874993221667) (lf 128104984289447) (lf 128104984289447)) (node (lf 117661570236615) (lf 9371729708147047514152) (lf 117661570236615) (lf 117661570236615)) (node (lf 15906709733) (lf 127554154201102) (lf 15906709733) (lf 15906709733)) (node (lf 3473689) (lf 882803388063301652) (lf 3473689) (lf 3473689))) (node (node (lf 11879686289) (lf 7600977371862391160848) (lf 11879686289) (lf 11879686289)) (node (lf 130856783577295) (lf 8043618184630142189620) (lf 130856783577295) (lf 130856783577295)) (node (lf 69826438094895) (lf 747687706754334756) (lf 69826438094895) (lf 69826438094895)) (node (lf 3227973) (lf 15972810778) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 109962438246537) (lf 3162451) (lf 137449960325156) (lf 109962438246537)) (node (lf 133053390700723) (lf 6420178589958019465240) (lf 133053390700723) (lf 133053390700723)) (node (lf 14027432081) (lf 9372026952319524274228) (lf 14027432081) (lf 14027432081)) (node (lf 9445818464107210014896) (lf 1157554857747251238) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 13745439023113) (lf 3391869) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622825) (lf 9371702679952213475356) (lf 16711622825) (lf 16711622825)) (node (lf 9076798001593970114710) (lf 9298122895628379537484) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445854497302006923448) (lf 17249026170) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1315075283132653602) (lf 927828389891694622) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 466993) (lf 6862945487022662680606) (lf 466993) (lf 466993)) (node (lf 8523604055) (lf 1157552656710696968) (lf 8523604055) (lf 8523604055)) (node (lf 3227907) (lf 1108013059601661964) (lf 3227907) (lf 3227907))) (node (node (lf 1417261) (lf 1144034160575987779) (lf 1417261) (lf 1417261)) (node (lf 114912455614601) (lf 9298239969427482083368) (lf 114912455614601) (lf 114912455614601)) (node (lf 136905372803273) (lf 127554154201108) (lf 136905372803273) (lf 136905372803273)) (node (lf 3211559) (lf 1108013059601661972) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1216014783430656015) (lf 3375457) (lf 115460666966066) (lf 1216014783430656015)) (node (lf 1499191) (lf 8043591147639215128600) (lf 1499191) (lf 1499191)) (node (lf 48933972369477) (lf 9372080996614564446262) (lf 48933972369477) (lf 48933972369477)) (node (lf 16980533461) (lf 891820489163980868) (lf 16980533461) (lf 16980533461))) (node (node (lf 50031738740763) (lf 702640711203520528) (lf 50031738740763) (lf 50031738740763)) (node (lf 16845856947) (lf 7896017197248293535772) (lf 16845856947) (lf 16845856947)) (node (lf 16711885013) (lf 9150566958536455831630) (lf 16711885013) (lf 16711885013)) (node (lf 139105067032763) (lf 1126035157578367094) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1324087980348203042) (lf 1080956277062393896) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1450145) (lf 8043600158137004769310) (lf 1450145) (lf 1450145)) (node (lf 778329) (lf 97867339808780) (lf 778329) (lf 778329)) (node (lf 3260681) (lf 1071947978161569806) (lf 3260681) (lf 3260681))) (node (node (lf 61026049777679) (lf 6198808649475800924176) (lf 61026049777679) (lf 61026049777679)) (node (lf 59929625468997) (lf 7896026214343152943150) (lf 59929625468997) (lf 59929625468997)) (node (lf 62129722712109) (lf 17248206870) (lf 62129722712109) (lf 62129722712109)) (node (lf 3457327) (lf 8707664925995200561174) (lf 3457327) (lf 3457327)))) (node (node (node (lf 114359947894920) (lf 3342697) (lf 129755660517446) (lf 114359947894920)) (node (lf 100617327796375) (lf 9298077831044803428376) (lf 100617327796375) (lf 100617327796375)) (node (lf 990910679573217476) (lf 8043735281518988918842) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1117025763797401780) (lf 1126007669787672644) (lf 1117025763797401780) (lf 1117025763797401780))) (node (node (lf 120958896832669) (lf 1080943082922598416) (lf 120958896832669) (lf 120958896832669)) (node (lf 12685058221) (lf 8043618171436002656284) (lf 12685058221) (lf 12685058221)) (node (lf 1126021967399051474) (lf 9150666044325327929434) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 16980484285) (lf 8707664918298619166728) (lf 16980484285) (lf 16980484285))) (node (node (lf 57727112241161) (lf 837769590745808950) (lf 57727112241161) (lf 57727112241161)) (node (lf 1026937276964864197) (lf 8855364983772758523934) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1810593) (lf 91268122460174) (lf 1810593) (lf 1810593)) (node (lf 3178773) (lf 10066509844) (lf 3178773) (lf 3178773))) (node (node (lf 7583703087) (lf 6862945479326081286160) (lf 7583703087) (lf 7583703087)) (node (lf 44535523106831) (lf 9150548926545760272430) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104127393965) (lf 270362) (lf 139104127393965) (lf 139104127393965)) (node (lf 3359035) (lf 801731996492808218) (lf 3359035) (lf 3359035)))) (node (node (node (lf 47832447049751) (lf 3211639) (lf 135255903092846) (lf 47832447049751)) (node (lf 3825655833) (lf 6641539521041959993372) (lf 3825655833) (lf 3825655833)) (node (lf 119311441748119) (lf 9298077857433082495048) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204310421687) (lf 14094180434) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 122058542678175) (lf 1143997876692082712) (lf 122058542678175) (lf 122058542678175)) (node (lf 8523341855) (lf 8855364982673246896156) (lf 8523341855) (lf 8523341855)) (node (lf 14832853205) (lf 141296371073032) (lf 14832853205) (lf 14832853205)) (node (lf 9445881521099733975230) (lf 213004) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 97318121808009) (lf 1144026463994478659) (lf 97318121808009) (lf 97318121808009)) (node (lf 1646665) (lf 8043618178033072422952) (lf 1646665) (lf 1646665)) (node (lf 1941733) (lf 135250735710222) (lf 1941733) (lf 1941733)) (node (lf 3244315) (lf 13153894420) (lf 3244315) (lf 3244315))) (node (node (lf 16174686353) (lf 9372026932528314974224) (lf 16174686353) (lf 16174686353)) (node (lf 5436465229) (lf 9298059832039456702516) (lf 5436465229) (lf 5436465229)) (node (lf 140203907735727) (lf 891802896977936420) (lf 140203907735727) (lf 140203907735727)) (node (lf 3211591) (lf 91270471270436) (lf 3211591) (lf 3211591)))))))
set_option maxRecDepth 524288 in
private def p32498 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x465e16b84fd0d361b648cac88b2327228444f518fa31e27bc0029191816e291a8c7c56706860d04032518d889e211c445518b8f321fe641e87f8847b08f48c4c57f230f18ac2ba477b8e6e1dea11ec7150e2215fc2f191870aea18b42b1855d08be1c3c3898c3d0e2a30ec2c78b7b0e220cf419b823d0cc5461e38a87110afe17842f1870f18761c4c61e858d1852163c5bd833d066e0d6432c86630c5a08f6092823ca30b02f43568df0a3070d4c8c0c5710fe645fe44b884ca2fb160c2f1517b8aba0d0c19b80e0a2f303845695177866e0cbc38e82c0a2eb15cc10f50c38b0e337e31690c299471c543898ca30b86337a8b9c42f0e470004412886d0e4545c60078ddb8f3a1ce644b8738827f43b409f47a78f4e376c1b7516f89160df28b6c7150e2217828b5c70f0a6e15aa282c50501bd45a618280fe954b45a416582c7154945a655082d515c90bd6252870b05020bd433583250d32453c3f45155883645528a6d14d01ad459e197855501fd459608780dca28f451c2a651638a9a451c22851618a9a448489f883e915722ac456889c943f00e401b8a1ea2bf18a42ba515586b20eba519c52b14664552312c715084218928aec3590a0e0f4a8adc7150c4928ce27f850106cd28965128035146545663f383248bf318442fc5155882a45542b54b55886a10dc31a84e496572d5401c803716552d565aa803517a145068a08324a2af04940c95155872e0fca8a9c737109545460a0826ca29f1cc4446514d8a9a1e144508840889b13ac226514b91421ec2226c51508994526087850f01bd113625184290a9a11348a3c841108f228441547358e6a211c2a651458aa20fca8a1c4f90b9206b41e587b5102f212440b51418fca44fe45688aa8efb1df43b4c8990ed144f645087cea27708b419287cf11421f9a89cc4c30d3d208e411877f91021dfa89bc57b06c944d615d82591a7718dc10f4d399a7634e41a25133822202d42b183448fa3223c3e851318c5e15d2897c5770ae944b616f81f5068902be08880ae81f3043407c512b821a044450e51298c6e15d205ac1110169449e086830501f11e863d086f391021d3a235c7070a3e1bca232c46b08ca1532892c6f50d151f7e45687dea2471c1c29186f2a2431c1c379511f8e1213f419280d70fce44764508784a2371c3430a9119864a21dc43c87eaa22f161c2ba51158c6615d2418c8ad10612066456881890cb225c4325113a1da04ea5ebc84f0ae12e0e3d1876b90da1daa5c0c7150e221c3c5f58be70b862f5a355c56706860d0403046a98e221c3c35486ab0d621ad46744b7d8e2a1c4c5c18b7d0b1a2e02871c63121c51aa6388870f222631c43548c7ca2271abc3518c6e8e3b1c4438790f90e39442641e8802a20b433c3ce472d8e5a1e9a873c7a721b70dc46edc72d10091c7609b87110e1e15742aa871d0c5e1b0c87184e08e3b1c7409b87150e221c3c2ae855506860cf4197826f220a15cc30286070d861b141ee81bd09920a8c07f90e721b6376c6b284e1222636e4875c0e5018e01043be874d91321d32873c32f220a04dc19e826f1c761554197834301fe1c74388870f0ae61b1415186c309921c5430381bd0c0a045c87090eb22263a9c1a5910921cd444e2b3855507e64446245809aa1c3045c870813ea20b38c438e87150e221c3c88286c70546181c0de8e9721b7045c12390db21a9443e08b90aaa21b0d2408b87150e26169c2d4837f029a0db409d8803107a1e92885c7c722131c94883c723000144162ae855509c2440e31a8574a2030dc421790ff8ffe2264410471d8e221c3c38e86290d8543f61ab90fb8fe61c6438bc7170001435608b90d48f371cb43cd50f98c6e0afc36250f7869610b287ad0bd103d43be38a871121dd42c600090b102451d7e44b875e8e3b15742aa871d09c143ce06480c4986317dc2f88c3092cb045c4b24827907a209a878c86d104943be0d985e2a1db15c43cf8899109d439e1a587130e221f1c412820b085a088421e865ca1730d2c217820d2143209c41e87c892cb06fc09f471d826e1c44387833d065e18d436282a3057e15d4871826f1c621c7485c90eb21ce3a5c08b87150e1e4394106896512d61f1474885f1214143ae12390d6a1cf045c87090e6a1d3055409e50e7822e3a442d88e8b027a160c2bb90c08e3b045c84a8e911d2e091c872820d0b621f14745871d0b0615dc3cf90c10279439608b8247219b15c4866820ca1c71c4c387833d065e1a0c342848d04d943863cf871d0f8a083286fc199026943760648074a1b704fc84c87c4a1b308243e2871d0f3e04f286bc2451b954356123820ca1a7214c2b850d18f86433e44b87908e8b225c3a250cd90a6432e43687c68e3f220438f50c98cda2fa2863c66d218b19ac66450c38e261c4411b865aa18338140aa8e88a17f1c7c00050bd912e1fca85dc7130e1e122434150b98ace155424590b787ee0df285ac13f215342a43cf47298ae22154393c7290e4e0002859c00121631e4444b8716a15f032401950ad86e242ae3ff90a98e3a1c6e38d8000a14f15c41b8884f214b22643ff47218e42428e4288570a1431c743cf813ea13f1a0c1318496a13b122c21d509b9102214284cc8990f3d425e38a870f03a2181a84ac3491cc9424e08b813e840f0464103509182320822847c1410315) (ReplayFast.packedGroup 6 0x1cce3998758995722b43c54ca1815a2b4c06b4c9d8e2a1c443878b750b862dca640c7c510ff226443f4c51855e433261ec115023237ea5d8c7130e1e2ec261dc7130e1e1a1261bc5870cb530b64f7884c98531c4c387833d065e09b413786271763124c3414891822e4362426c7150e221c3c426889119dd2e4608a90b302410d4671c8eb5067a0cbc1a84b8d8b262e825c0c587026527e62c78b8c92fb1c4c388870f19e219ac66e48918b8e2ee2426c7150e1e2132429ce3b21ae3892426c5c30b922eda3e7c7cf1142222a392c3ab06c51aae38a871302fa16a2104c20916f61c543878cab0e2232c419b834103762ec43558724904b1cdc3ae47f38c5a15d2392c9f9112245ec57d45bb8e261c442b1855d0cb61974315845e8413046c5bd87130e1e32bc3888cb10e2a32ac2b1855d06860d0419e83370412162c2c6858f19022e4438c89f9021616ec0928c0b05a2038457d8725032202dc530909700ce36a43088da48e4b0a1c001801914c212cc03380ad045a44f43b945bb8e1e1c4c6578715195608242c68c810b1e2e4438c89f916f61c44658855d06860cdc5d888910b751c662b383430682005c03245bb81c22bea17ac2470e3a3b02104c2090e1e15f438987150aba0d0c19b80e115f616a438782f5181608245bd871119621c54655856706860d0409281851762019444889f8885b15f438a871302e616a217ac2090afa2dec38987110e2a0cf4197822105ea430c32d8e390c4e16a475a817306a330a470f42f58e261c3c3888cb1044208242be897d12fe1c54655856706860d0419e832f0b76430c32d86270c5616a42d3818502e6019413789f903d2042c0f5857106fe088438887130cba10f43878715195632c42e28bb105a225fc65785630aaa213442987190e4a1fcc4128351085a0814628819517020bd4650842b092a0e64727442d887a38ec2168e32985309bc5d5c24703d108262c38208885b19ac215420996f61c3c38a8cab0e2232c475585bb12fa25fc38990c31c6e082432d8659044210f42168ea108b2394c8c083568f8f21342b8442d8e221c3c2b888530e4a1f1c412820b085a0a8c35686c51d61082638787110e26158c2ae8343067a0cdc3158209181619745d580e11b4204cc1b18afb00ce298400c80b69757158c2ae845e841318ac750870f1b42190c1048c9d088e394a5bdc7150e2215fc2f04ad38f0a22843b948778e6621da523c56706860d044f7812500c2007a4f7c341066e06ea448c5c5004a353a406c7150e2616a400c85a68cc71a6c1c9889110f2203232ec6630ae6197211ec185026107a611e85790e261c540f485a6847b1c3c38a8c3b0e2630f40f48c290b1a1c4461f823d1d56170c61689698ace15741eb482b8b0a0d92104c58506cd07a63878209185a07a4001856706860d040328ad313dd0826387820916f607a4001856306860cf48c7420983d2000c11e870f0ace158c2ae8343067a0cdc41582090b160edc1ac8c35148e3692104c82b047a0ee4755859d17560dfc11e870f12d225ac38987110ac6155433186590442189c315862d1d6a3a8c71c82090f861c643f983531cae0e64738849508da30da5d5c23d10563aac2ce85630aba0d648c3845e905708f42b3855d07b61c3c3888c3f232207a40018713187a1c142b1855d06860cf419b834d06b230d425584f51756162c34d888b0e5e20ac2288a47816e291c034917897571c443878c3f06b21c4c1ad8715187607a400185c517560d0419e91a1032507a611e870f0e2630f438a8c3b0e2230fc2b3856306820cf40f4858b0b1e2dec8cf8d23076e064c2e285c30b122eac616812506b2198a8cfc70f0e2a30ec3898c3d03d2163c5bd801713de467c6168ad38e1e1c5461d8711187e170c11e8d4f004e2b4a8cfc70f0e2a30ec3898c3d03d2163c5bd801713de08f42b3855d07b60d641ad919f23462eac0128ad3a2f62b4a8d1c70f0e2a30ec3898c3d0b1e2dec11e871106820cdc0dd91a1824a198a8cfc7110e1e30fc389823d0e2a30ec1a083371a9e17143318bab233b04940dd41e9847a1c3c38a8c3b0e2230fc2b3855d233e170c616919103d246741e851918e1e1c4c61e856306860cf414691a3232107a638787130e2230fc38a8c3b233e17145d5823d06820cdc0f48d1f0af2198c0dd81250b5107a63878713187a30d42558711187e1c1434d88910e661eb438a8c3b233e170c61685c5175608f42b3855d06820cdc0f483db03760d6c08d816b0cc604945bd519f847a1c3c3898c3d0e2a30ec3828d231d560eac0f4919f10ea1cc444691a3234230d4255869aa3431c3c3898c3d047a348c8d18eab074a0eac72b8e7106fe25ac21e91a1094a0dbc1aa91a5a17a1ff28d1c28b051a2dec00c8a46a34308f46918eab07561c3c38a8c3b03d2467c43a8731111a1c4c61e87050d35467e11e870f0e2a30ec38285670aba185c20483db185907a60f481eb16f6005c4f7519d847a1c3c38a8c3b0e2230fc1ac8c2d0b86348c1d58eaa847b15fc3878713187a1c5438885630aba17848c3823d095612bc61a8c2906b2117a8cdc1eb0822185a8ccc2d10db108f6387855d06860cdc8bc823d0b721c3c3898c3d0e2a30ec3888c3f0e0a158c1a1833d09fa0b5c36c9197113e0c7c145828d0e5e2dec5238873016e185c00c840d1851)) (q (ReplayFast.packedGroup 6 0x1c4c3878555067a065c0cc8ea307ee16ec1a881bb0f0a15fc1e9812722ae062c44f8e8912d2202458c858f153d25a602387130e1e28042c789e4913f0e6c00f48098aba1554270834322ce1c3c74487e70f1a34dc6ac80451a111f9e02387130e1e31ec2c78b868f1b02f405c8b7086a3159c2ae90c3036630a41eb82090f1a0d443138c3a8f1b157419b834301be011c388870f0b86379464e8b1b017231f2093c7150e2616a41bc8399024d16ee2aa8567032e3a8c1fb8341067a0de40a3812707360e640c981b31d123a4402386111d15049e2b3855d07a61e1409381250b751e161a0833716f606ea398c70f15661c443878beb17ca46145e7472f817a37c22d7c02700522a9a06ace1d1d5a091c71b40478e2a1c3c2ae8343066e011c0708b16809f0e6c00e40478e1e1c542b3834306820cf419b832f008e01dc06a8065226627fc53a804f0412009c67f809f1a5d14fe2f3884d1a9d03ce1a083371bf604942ce916d0375013e2b3855d07a60f5c2c085b90e1e1c4c38a8ced06820cbc19b833d008e01dc06a913314ea0a34259834300ca27fc3888cef05ae13f408387050ac615548ab86d9113e1cbc420888b0d2e199424c8cd908e211cc6a58d1b009e153206ac7150e1e000c0798cd101aa3792252c1070949035602380770e2a1c3c2b1855506860cf419780fd16e602ec06a8ce281e7011c03b87110e1e1c5467782d709fa1c4c67687050ac615742aa8343067a0cbc255853f01fa2dcc05d8ce309ca138435084270daa228c398882d089e01a4079453f8e1e1c4c38a8ced0e2233bc023807705ae13f42b18343067a03cc2558107051a01a4252c0ad15a6034a1c8c20f0581035606a80f3816629d206ac70f0e2a0cbc2aa804700ee0d0c07e8b730e2233bc3898ced0e0a158c2ae84b3051a01ec66c84310932138c33286a105ae13f436a91950d2d011e388870f0e2a33bc16b84fd0e0a011c397889f01e625a406a87150e1e0d0419b820916f606ec5db884d0056353a06ac7150e1e1c4467782d7008e1cbc44f84fd0e0a0354079c5b90db103562b3855d07ae011c3978209113e1e14388870f0e2a33bc16b84fd0e0a159c1a183410daa0354013880881ab1a84388870f0e2a33bc16b84fd020e0cdc19780d521860b048598d4081e316241b3408b8b120d92024c84d0411011e388870f0e2a33bc16b81070e2633b438285670ac60d0c1a087731116011c60f804914ea12cc14680ab0152000c034806519a227fc002800717423254078811b024a2edc01280f301160eda079c1e3069a0d64104840b228503c63828341067a064c045c58b0d3501262b18343067a02cc445870f0e261c5467687050ace0d0c1a0808b19b2129407889ff00ca03cc0098015174216bc1458d4d1b421a64064804881e31c3c389871519da022c66c8391051603c45d043918e1e1c540458cd90fce041c388870f0e2a33bc16b870513de0c9442080f106860cf42b180b70086007c38787130e2a33b4252871119de13f408387050ace15541c88b730a42153420584050412331c729839b07e50e4638a870f0aaa0d0c04481e905da45a463b40f186860cf42b180b70e1e1c4c38a8ced094a21043888cef09fa041c3828019192a103c2a6852122ce2dca045c70f0e2a1f9c3888cef05ae041c3898ced0e0a022c0468b7303d20a0417b83250e1e1c542b38343068227bc40440478fce1e343b987110e1e1c5467782d7020e1c4c67687050ace0d0c1a0828722f629d4078853f094a12bc66c8c951cae022c0468b7303d20bdc192806113fe0e4438a870f0ac60cf418c81e7008e2e8407b801916e6022c05a43918e1e1c543898ced01e212bc64a84a519b214fc3b9917b14ea0a1c3f3878d0e2233bc16b81070e0a34cc045808d16e607a417b832501ee079c0258ba1003233fa078c70f0e2a1c4c676877322f629d4143888b0eaa041c382856306860cf434d839100da02dc668800301e203cc4ff8be713de016a5f3c7150e1e102c2078209192a0d6472949ef8e2a1c3c0f181dd176e065c5f340f3802600544fc40f186860cf438787150e2633b43b9917b14ea158c1c880b3050e1c44677870511161a5c3f3878d05ae041c2b383410192012466c808b011a2dcc0f482f701e20c940238808809321043c687110e1e1c5467784fd020e1c4c67687050ace0d0c1a0866b03d202245b985210a9a03cc024880980c227fa1c8c70f0e261c5467682870e0a222c34b869b0ee645ec53a82211a5e1c44389865d06860cf42b180b70006199442088090e1e1c5467784fd020e33b4382855513de0d342c284591b3a463c1ac8c9513f2004c4ff840f0a9a0e442348369092a33628c7c70f0e2a08241b18027002a27fa4f7c5bb1ca6161c2bf820913de21346d2517b850e041c2598067015145e6389870f04c218cc34247ad90f21eb2650c1091941455e389871108b218ac32c50d9864a02ac3f48775911e1dd286bc7e9064942ce1578c769d6b15ec2d34ea38e2a1c3c30347b18e5e1ec40d34e71821202b402d87dd8eea223c3ab47378e6e1f723eac8ad0fa9395e1a1833d0ac602ca729c5670aba0f4a727c8931c7321243bc4e1f83be185a5c6c2d701ad27e638a870f13f216345c649f98e2a1c3c4fc8c949bf70d0419e91569b5332ac41f4d238a9a32be3ba888f1085) (ReplayFast.packedGroup 6 0x1c8444d4bdb823243325ecd0db0f952efe08c8c5097731a9c8704ba7865e0cf41378e751cf639dc70a8ba71c592e865d08bbf1ced2e865dc8ba097a317c46624b878e2a1c3c5c38bd8979730bc3348cb6977f39a42388dba977311b423a8dc0972f097c04d4853972e36d442982491c192ede4fc87150e262dcc3538b7d18e6164c6224b738e2a1c4c3888b7297433a9c2378dca93f31c4c387804713f22e842c88c96976b0cbc19e826f1afa35846c08d65174f1b945d54b998e261c3c0238cdb0b1e2e625d2c34921592e5e4298247049636e25cad0ed02792e265ca8b970b1a2e225d0c7130e1e27e45d245fb8dca17ea406c7130e1e20325c6c7150e262f745ed858d17a12e1e65d85f1196920364068b870cd2199c5df4b878e1e1c4c40681e90cd62f8206ac33d065e09bc06a81e896f733543538cd690af215c2b84b75a18638125b9cceb173e164c6494b5f8e2207a461286a5184d2cb635986ad00252c6658b8cc30d4e330258bc7110e1e315c62d86a518b12a9e2f78be293ef2eb43538bb48e5f1cbc4f6c5f70be6011a397c7150e6217bc5e58ab10d661cba4ecc9ed13ee00ec4ec4a77822e444a501c6e51d2d27ce01b8039166127be38a870f16c62d7c2f88b2c93cb2f4464385f119051d3e59589f28e3f039402080010e3e1d3a4bec10700d20a24056488d8c7e19442ba487583ee0182407c52d0e0520365e190c917bd0ece21281ff00c50ec61d885610765202617486e0900f106c280856a8c2b1c3430a47a7884601823c5c2d70dad1c962bd87248ef316041b1475d8b020d9a3adc54f0aa60f5a3acc10507fe00ec38cc54d1b5203da34ac0bf0d5a08147f540d78216009c27d80d68d27041c169802501ad198e38484f50db114fe14684b30a9a32bc05444af897602ca239c62f0d8911963d3813c881b16bc40444098e2a1c4c1cc8eb487b703fc04842818b0643ba0b5c28b02d503ce31890ba81c301a427b8ca081bb34540228d4480cb21243ad401583d6104402b40138026162c1ed87110e1e1c4c67887150e0a0d0c2ae833700ca00540708b1b01e629dc14684b30d362234447875710ea037438c85a881bb041c001858b008e1c44387870506820cdc501801b03d610448cd818501ba016a079c01300ca0f6c40640dd804a16e40dd8bb880cb159c2b1801500ca049c1d740658e221c3c3898cf106860cf42b180b714ee12cc14680130b161c1434d889310921de4084828100ee02ac00a85670aba0d0419b80dd06b232c407080651636280c8bd8005004e30845d380f30a7d0376388870f0e0a004c2c58343067a158c05b8a770e2633c41408077154e157419b8cd300d2037458d4281824e0054388870f0e2633c41a1833d0ac602dc53b828d0026162c38284b30d362234447887507b6011c38a85670aaa0cbc1d78a01092e0a0466f862d0cb20d646588409081a25f461f82750b5205045f58e1f0b7230b2206c7130e1e1a0a140c5630aaa125c389870f0502189c34142818e221c3c19e832f13dd0056389801307b61c542d340138686157419b80dd0026159c2b18b190e1e1c4458d871319e2011c64c858d13c9004e38787111636041c3898cf1008e1c141a18563067a0d345008015193210342c684af1b423a8423280030cc60e4c18b831f05020a2c1468807101e202c61f8ba714ee22b4424888f002602cc3c588930eae280c03b808d01121a4c02d8cdd16ea032423480f488cb011c388870f0e2633c42c683430ace158c1a0833d016e347c53b800700ca280a00ac70f0e222c6c2b38563002a049c1da40158e221c3c3898cf1002a0a2c1468ba7003229da00ac39b00062804388870f0e2633c402387050ac6155400a8a77096611942c78ba7002e280c0f584110d2a1a5c332849519ba11cc658835919a601a46ce8b171b2d11ce08384fb004e016c3ae87590fe221e442587770a9a11cc0554695808e10440f587110e1e1c4c67884b3020e2234449888f10921d5c3bc805b015a009c0348cb106b2334a232c7110e1e1c4c678801514ee12cc1cd80031402041c02387050ac615546d08ea10d3601a4446889319a6223c424835910861de465880ab081213ec03b8465092e337200ac39b0006280408383db0e221c3c3898cf1008e1c1400a801914062e9c0f584110b1e3a847368b171d5a1a54313888d0cb2223c1ac87571962009c02d4b178e221c3c2b185550cca11b424a8cdc8cc710342c684af0cc527be1388b1687b71614388870f0686157419b89ef07b603845dc8cb10a7e00ac58d4b19824e0eb258bc97d187d2c563138ae78af215d254bc4fd171a2a5c36c4ad38916024a29fc7150e2214fc1044ab387360d8a1edc5670aba1e141ed4a018b0a455a4bec7110e1e25f45008cdc954f042414684b30152393c34d4a9f89fa0b5c36c80d3152f229c3c3c8490f0d29d63138574940301f46e549ff8b0a15d23c6c78d162a2b9c05f8a968f1b1e345a980bb18e127be1a083370b0e15fc0dd49e59a9a37ac0648da092d30d641ed484d8c564272404c7110e1e1b1a2d7c7110e1e15742aa84e509c218d43624127824e159c1a0834300c2157419b80df0e1e1e141eb8209109a20246a785af139920266f68d4f019236923c2c7150e2216ee2bf85e286a3446430b41278686459c2b3834100c2157419b80df008e))) (q (q (ReplayFast.packedGroup 6 0x155424b86890ace0fe43548c771d222c645c38b1706da0a8c3ff88990f8a0834719846f1b7111ce08080df19661e7c75e8e291b0a2c64239479f865e04043548337174111ce0df8c92841b046411f820c8203040423980df085a30f46598b190f3e30ec5d2479f99662c642ae855509be159c1fc86b7866e0cbc1608b1688e704046598e9117323a7a080ccb3065e0d040eb85550ace0fe42b1849502023af461d8b19170d040665c855d0aaa137c2b38cb307e2158c24a8c771c2e2df42da8117020215c21aecbb31d2d040642788990f3e040458b8c1f13da424c6138e9682032144440889b0b6a0a8c60f8a030d6d037e732880306ba1c4c38786310d061184342823f069232cc06f8c7b08e60a8c58c83710ffe22643e28c2f1c61037e401835d0c62037c65c87130e1e264434140df90060d74389870f0c621a0c24680df19660d0c2b3855506820cbc8bc8e231b6a0fe40eb8d6102020f8c4f780e51bad200e1ae80df0e261c4438785630aaa1aa4401862f08e61b0c34286830546132411f8461092e09ac7068e1916ab046485c480386ba1aa465c88031323118474f85b519660d2458c8ba71c61200e1ae8991197232cc38787130d1209ac2aa856707f21aa42ae84df1632200c1518b171d52373c2378c33170d26461ae86a901be0cdc1978ba11c51200e11f834910063aa471e8dcf023211bc5ec4803847e0d242da8bdb06921c443878e331b7211bc88083710ffe2264427857113221a944c946a98e261c3c2b1855518f90d7640180df1966159c2aa83f11c2e32e43548b9316323a7c31a85751d2e0d742308e3102322e921aec55d0aaa2d541ae8e8917961c543898b8917ca05045c38b8d0cce2f425c9ce971006159c659855507e2037c70b8cb9163230e438787110aba138436185730d8e158c24a8bcb17262ece2368e8297271c543898711196e2e1c65a8141032a2e4c5d985e3188931562aa8563092a0cf4197827118a32f2c74b4c398ac6155424a87150e263b047588c3b179632dc5c38cb50b1e05045c946a990061aa2619c14118a92f2e61987130e1e2f2a5f2c7130e1e011c664858d190d200e3508cb30ace15742aa83f110062c642728b169007200c6394ba78232429a401c0df1006155470b86a10ac6157431c8ba7043e097c24e8720974f18e42b1855d0aaa139421d849d04be066c0a54803900633125d0c2c11975200e65c88031733158c2aa849506862df45d0825f22ce026a5bec55d0aaa1a8426f870f1d2e307c3728cd69007158c2aa849501be0d0419e8e1d1c4a31443728b992186062a06fc0df0e3b1c7474f472189ca10ea354cc7b1d3d1a8e2da86e50e41037e73281370d46037c8719177197504fe2c88b7c81bf158c06f85730e261c3c35186830aaa1a14131849708c208fc6598ba7212a159c1f886a1022e1574272843906ba200c61f8d7d13da04fa351c6a30d512e9e2da8e908d4742542b38cb30aaa0fc435080df0ae6157427286a3087210ec1ae84611632200e2b98137022e0dc4401883d0f4a3a245c4814d190604f411f821a8d4732cc2ae86a10aaa139460f8b190ac6155424a90950ace32cc1f886a10e221c3c5f28cc3198230e462d86a31979037e66380df174e11cc74f4cbd8e2a1c4c3878cc3197e32f42c785f114ed11ce388870f08e52e9e5d39176998f2e9c06f813721c633166398cbb8aba155435084df0ace32cc1f88b17163330fc6b94b17962e2cb458c4cb999663a42639c6a1066e0cbc1604ba7a22a037a58cc7110e1e2c6206fc0df0d531c7474f855d0e3a15542728cb3026e2e9c1a49177022e1aa42b8884f11321ffc6598137065e0cf413791770aba1c742aa84e516be159c1f88ba7176a3a5c61f8c7281bf037c5bdc6390ae9037e65c87f3026e32cc38e8ba70aaa15742718563092a32cc3878343066e459c74f80df1d2e2dec61c846d0dca1e346f44cb98fe645da659c7150e1e32be2b3855507e618125eccbd9041932765af82a321c1324e88685731925325e855836c99271c4c38786850d0608fc2308be68ea320f43a84791822a1e42642c47506e1320e1a0833d0252062a1aec5670ac60d741d64c7d8c66427c3424c7181ca31c263dc7110e1e43e263bc349069639a2619c7130e1e30cc86281e89867199c3368c3298e70d24389870f218e0dc25c4c715171231cc2c9858f190531ce38a8713198a1644642488390da220a091c115024531c62698b6898d313843614c558e2a1c4c388870f18aa32d465d8cb719722e4c2c786a71d612f2e5e58cba987330e475c49db807200ec4ed4b898e2a1c4c5c44c3b9cf630ec7604c5198a2389217ac2f51c792ece38a8711196a32e42e28bb298b739b4756846d1d4130fe61f8e9097cb15742aa84e317c9316605b809298a338542368e18988b163c7554c3f87c6399261dc46d1d5130e673a846d1d4930be08c820c985b0d241b64791824615c48bf8790983f3a0c2698de4973b1c4c387804719ce163c5ce4bb5976a36125afcb5f165a307a613c7130e1e1b943358ce6983f1c440f48b5f0d4e30e25f5c7150e22011c67086a718d52f9e1a490e721252f96388870f197232ec3528cb296f71c443878b7b165a31a43528c6697c322044354bdfa1321fd25eec5c30411012674b8e8b0dca01225bdc7110e1e2dec63247218d6e) (ReplayFast.packedGroup 6 0x7e43104d2f848e04f40a68d1a9a3f220c3d14d1b990604ca62ac47118a93456236836e9a13105c1bc4cff82e6051a678d1410de133be14b819099db08dc10d4ce78b1218940fe81f90261338e0c18cdf84722e0266dc57d030a0e942d54cd988560dfc66bc46106f5334623083709993122c8b7837b082a332237bc2910dee09c2664c37b196a0e8426e4cc787da3112662c6c90d8a0c344014cc387da0e741bc4cc186a609de8c5811e84e709dc194827288cf0e0c1a943818702119c1b74cbf837a424a65ec15f027932ee2bd839906c532e62c2845906cd137626d84dd0ad532de22c8436996b18d421d4cb386fe0de2649d0fb06a5321e884837082f705ec12b8148990708848484c7d882e188263bc2210cb931ce308859498d318a45734c5b875644da62cc43d21ed315612580868e971d2c3fd4c5187360d92622c39506f130fe1cc8378987b054c08f4c3b88260d8a61cc78f0649206e40d880e98670e641bd4c278af615d25f2c37f087a0d925ecc66f0b2604f25e8c23f043d2f2e1c1836e976b0e2c1b7487590ea15c25d9c36f21fe10aa5d3c09f174302143b5910697331c9c5c9c7c921211b7631486cb0d921bdc36e8344971b08e40b78b8097131ae42ba4b878ae604d25bec58902692c6628882e922c92c5e4458a9fa3261b5254bc1cd02da051a018c04500612896848843d143f088432f49ff870a0dba4fdc46d08e23eba4f7c41703fa456a4c8c163023d25f611f814a915b089444c48a188564284848489b837a183c3044899a122434409148978c6e097c10f488f8c5227fa3acc2fb0eb1220639a88b490f30d2c0004875904e10aa436c71b214a0dba435c629222d219e309886390ee203a430c671085e1b8c26486ca8e5f1324397485b820e453229fc1090a7d21660838a9690ab1c248cb4851820e447a070c4ad01c1213e0838a9e9097287c5124849895a25f23c5c7090f1520f63859198903b0a5c89647f1852245421abc34706ad1a6e385869a8d331c2c34c40d3820e034a377c7070ddd1bc638386f08ddb1c1c37640538216014a02ac10b00a90d561a3835486a70d1c1a946978e161a5a369c7090da5047e08a811e86d70d241b5436f86920dba090c1150241016e085805a80af042c02b46178e1a185a056c109015902a608480a88157042405546d58e121b5236cc7090db11b4638486d08daf1c2436b46138e1a184a3dbc7f10f6d1e263f887888fc7212440e478f90921e3a000c7e300011f2e3f187ca8edf1f8c3b747658fc61d923a5c7e30e951d0e3f187428f0720f43c1476d907a1db23b1c83d0ec51d2641e87488e8320f43a0481b90f2206a40ac87910291efe43c87be8f6721e43d94833911e20ca416c88f1059202e447880a8fb3223c3ec483f914220fa41cc8a11071204645088108fc322843f045b7915a16da41bc8ad106d1e0643687808ec321b43b048459102219a3a3c8810e8d210e44c885a8e77226439d4841912e21622dbc8610b6d20fe43185b68ae321542b8454d90961532407c8450a992026421854c8fdb21042a647eb907e1532192c7ed06491cae3f5832480031cac000442b869610aa217c34b085d03d608280f480b3042c02c420b8232082a09ec117027904e608b81388277045c09d437186920dc207bc10501ed200e387880e8fff1c4c89c47ef8e2220223f4c11310e91e9e08987a6895f0444257466385a2198a00ac10b00291f96386919a8f7312f48aa4505821e14123d5c10d22d11c8620d915c80bf044c02f405d82260172031c11300c50186089806081b7043c06d40d9821e036207ec10d01f9188e38a86228c431c54310461f8e2a187a30ec7150c3902de08880b68163044405840b3822202ca381c70f0e051a7e389869e81f7043407d40ff821a03fa380c70f0e011bfe38786fe8dfb1c3c37e46fb8e1e1bea370c7110dc10ece08983b28d6f0c943f486ab911e1eaa354c3250a9a454c3f744978fca0c921fdc3250fe21fba1fac11721d10fc62b8909b10d50f6e1fd855307e9037e0df83e30e3d026604c8b1501bd037627284388133037404c8635092d0d0e2d88e8a81bb037c659870f0686159c2aa834107e20fe41ed8d6b1cea39ec73b86e50af21aac0318c3f01ba27ea239c55d0aaa1c821edc0df07e210b42398c3d19660cf419783db04e232e458c86a908c21adc74f479f962e3a7a354c0df0af2037c1a185630aaa0cf419786ab01fe31621edc55501be0fc41a18563067a0cbc354814902fa02dc1ed46b7869216d485345fb8b6a17ea354c5550ace32cc1fc8563093a2c64628449795ce037a1b6c34906d90fc665985670aaa0fc42398bb5187e3a7c35b855d09c911ce06f80990c722b9a080c8ad0f710266388870f0aba155408080990c5e31a204cce650aaa1574270809886bb42943c94099996611cc0808c7b19722c642b3855507e2037c2b184950e2a1c4c388870f06860cbc361857301fe31542d486ab013205041ae8b8681330d0c2b1833d016e0262239c10108cb1a8438e8e1682030404732436d822e1192080c10108e61aa406f842d187a32cc389870f06da09ac344846116322e921b6c55d0aaa137c2b38cb302020fe435480df0e2a1c4c3878563067a0cbc24b86830d1215cc2d385a906fe45441b68ebd1d52373c58c846f170d0db6389870f0ac6)) (q (ReplayFast.packedGroup 6 0x3a7a19bc13f067a004c1a0859d032600640c5833722f202642b385630aaa0cbc1fb80ff06fa12641a1c25f01210cde09f833d00260d042ce819301320a0400c818b0ae61c4c388870f0ace158c2ae8555066e0cbc1fb84e101fe0df436182c1033a0504342809109310a0619b834101aa06ea0d1c0d50ace15741ad83d0802716142bc8e9105023a243088e47068e161c70281150026026406a83430ace155485187c717c221042fc81bd101a3a241bf8595028e430470b411da29e2022009ce9107ba026414085870e2a1c4467c8e05171e004c2f78523173e0de41bf8bb91c8e04740b0c5791d11047638a87110ace157406a83d119520eec1df871319d60a2c1a18161034610f432b8355183a1fdc08e88450b95068e38887130e2a33ac4d180130e0a333c32e84ab04421cd42a688930d2e1bac3c881a307f52ee62bd839b1d12058c68c4b8f8b0a0a0474880d50ace15741e88b8f0bde2f725c7ce910b0e381472383470ace157406a83d1022a0f7414083430e2a1c4c2bc8e89177217245c78ca70b26460a5dcce470b0e381404c80d51d220d0c1a381150e261c443e38791217a088432e843d19660d521f8c3f10bf52ede8698bafa19642425b9c5c106ad16462c8811e84ef09dc1aa4b2d887a19723bec0e5018e1df40434a47822e43b44b249f996922cf403e8a2290a71a945a94127887a0d52023c099008e3a7c093837f10a526a62d88e9090cb0cf419780f3091609c23f3c3470fce391a232c3d7156510360b88020824f425c2324047881a049c02386a50d4215742aa8337065e13945f587f30581103609386a10e2a1c442ae8555230e10322e7c7150e2215743508555081b137c60f8ce085030354745413f90a60262093c58d06fe162c06a87130e22159c2ae8e8b024e373c72383d1071e34641bd813f195a08261e18d48827f035474586a10e261c442e285c3175e08243528ca31772291c32e412781aa3a2c2c6837f0ace157409f85c3024e0f5c104413f81aa3a2c3088e910b661634350837f0b161c4c388855d0aaa26ac4d48b7310ae1f1c3e588651402137c6728b2d06c60ee42e7819f027e04d48618221041638c209fc341067a425c0c5412781aa3a2c2d986a10e2615742aa86a50fce280474184df132e434c8788c5906c9035638a87110ace157406a840d06fe0a047448ba31d3e15fc2f085e3032a0f4c09389f916e62edc353813e974718a42f34b7386fe1c4c3888b730b2216345d14bbb82e204c2140c40d06fe1c5438985770b4d049e14080990ace15541a0833d0316064c84b8126977315742aa843109bd2e76706820a9737055408f910502751e7e396885e8bcf15fc2ba440d881a179c3cf8e9e970b08fc110821a8f3f159c2ae83d30f3d10362f38e9f081a1c5438885810bc6065406a47e7869628047414785970a1f9a2f3c78501aa065c2f347e78fce2cb45ce45e78e2a1c442b3855d0bce178c1ad83d2970b1c54389871117362cb43528c7518f2163c5c24b9b8e222fac5dc858f17361a9c5bf4bb98e261c4467286a718d91e162bf86a101aa1c44387855d0aaa1e142ba81950c56137c5dd8b2d17712eee388870f188632443538c8e977331243528c46975737a43094b7781ca0102091d18b02452a9e13881488f3f035438a87110e1e179c2f081950ae61b12397c7c9185d16be0df813a81ab3a8c74887150e2203542ba85810ace15741e985e71d461c3c2aa83370332459436285af07ee1cbc3cf4a03a3020d524f6c5830ae91cc68c987ec85eb04642b841278736203206ac0990c5a1cc461486270c52035470c8ea3024e0bd438a85670aaa0fdc61847319c32387c04c8731081227b2398c731024d27b604c81470e2a1c442b985e313da178206ac5730e221c542f08e1d0132102406a81470bc627b675187131bf6214e2b38555101b0fdc1bc47318c52189c73086e51cb5035631387130e1e1cc45f480471c3e02641a0833d01aa396c20488531d590356389870f0e622fa40238e1f01320d0419e880d081218b406a88538b1e16345bb8d3717a920363168e11067a0cbc1378bab1c551cc62328e9f1c321cc43198a028e6302646148e1f1c32026438a87130e22203455384610926122c4298bc317822f142f78731177a39841b9840913da2eea553c0991d46159c2aa90b690a7386404c849305eb280c17a8e288e633864398834b0e2a15742aa86e50d4a38ec08c84df085e214c5f1480d9c3e3864313880c90a7209c2f6480d8e22158c2aa8853178a2a9c372880d1cc2280424c4aa790a63b0471d8bb91c4927b62c68eb08e633a9c3728ea88e5f1c544f6872f154e1cc270fc34d1c3b15cc38887151ca617822f6c5ed0ae138667518e909c2b124c3444e0da14243da6fdc7210cba0e6c6fd4df1823e37b63c99099027937ae854813c9bd321dc4594dd782e2051a6e7ce891cca0e0c7234dcb85ae13f46e2c8a70db1370e30187029b830a5434f4dbb8216203c40487330eea016418f80ac9b7313fc2724db583e618826d4c30f01fd369600c829d016d36860f880629b3b06f44be4d9788da0dc26c2c28f04e136066e28dc3068935f636a919322b135ae238842a9acb08fc0a44d61848e04f26acc24b0279353e21e84369a9b09246174d4b85be07b41a24d45848e42426a0c41d22b534de1cd81909a67) (q (ReplayFast.packedGroup 6 0x4648218f0b12960f0c1718b7d20750f664a6875b07b2104c1fb43d9928e26142e2898687ab0f642ad83d484f71ec413d88df117a3c2a3d8c119128a241446380271e1509ee38681150b8e079448488cf12c225b44ad8107004a1ec413d497b85d2253428783d8929b252c4bc89450b8a25ea4a5c94b0b8e170c4a6494b9342252a5e7cb270afa04d24d0c5c91341244e5e785c512f6244c4c38025082601844714bcf930a25e445e841300c2237a5e6c7430ff52f163ec90d6978714dc6e14bc1853a02425dec09f00212ee62628da4976316940c94b9f839207f40a3476f8ede021235bc115022e001414486b702c92e560be8146971f10945bcc1ff00c111ce25b84728ceb370433a85e696ef0a44501408f8616023c29a80fc96eb0c2c29c83db07ee03f420a808f06f52c9e08a8119200d2c960e88b2512be0c2c07f4b258a7214ec3064a77a27a08a2501c1f505b60d12488c611117923a60b985ac917b2444012894a9173046445c81171c16280c58e8d0f021e044c69f8d8f1ac623a46ec48b9917a0d0c08a811711722c946aa8a77164d22e619d810d021e0cd419f832d022a22e458e8d8b1ba2356c69c80e50192240245ec5570226043408785690222045c6c68d5d1baa34f406488bd1202011407280371a1a36cc485801d01262d7e1b983f2964f36bc6828b1d8226044458e4b259a7a0d0c6984a778226043c08b8045117a23b41a18d87019236b2476cdd501923632474c0c9008a22f245cc113022223a46c48d071aae34d404f8045117123a6087811111da34ac6808d530192027c47448ed821a043c072890111da33f40648d0291db043408880e511da29dc04f8d2c868704340888342963b05c400d4a7782260434519c0e5008a2302515c2bf09c5280e08c81151bf1280631c843693df105c30081f30c4526a6884885c934717a42f18967883a188a4afc1d1029515be2b7856d0e352196210861c903b14d407d480d810e0dc43b7c76f1009201e37a86828fef181c30689ef028d1f9e04e823f012d1e7e31b821c8cd74264852836f0cd604f23c8c23704311e1631b821a8e3b045c1228dea8e0b1714382471589721a7a2a4c5430a8e152435382f31af91c4e2468631086d1c4603384a7015109ee176827b22b11c3e8a581aa8e0b079430946eb8a660c3434086fe8dbb057c2cb879f0279195e25b84c5012d16762ce85748bf3456c2e7cc690dc1172e249837c8ad719042ba45678c3218222b1c6190bc9004e0098d4a8abb004c664455580261b7226ec01309b911ce009880688cb004c519442d80262072204c0130ad50d16009834487a305845b743bf81762b921a0cbcd179e1a945e4433d86aa462c090432f829a04ca140c3470e5109b617f86f084131dac04041e98a4e0bfc35441a397ae210c639413fa27e1bc2079caf716b602e462640d594f62c9c05e8b248133045c5ca404982be04ea023cb1d16f201ec51540138132004c06a85670aba07a472384650fce068c74880f31d12004c02380d51d1626a40248d19041204fc71890d30f8e432c4208c73029a058c0a48e05047e346a09fc20903d2391c50087e7034603cc06a8e8b135201241a0833d22f218b48618e97032604fc0a44209823204545ba8e3083d307a470290c31c6204641a381a301aa3a2c0798e890026011c4d485710ff208241a941e9868e068c0798e890026011c06a8e8b13521c4c388811503d215c43fc835306aa172421e8c770f2107a608a80d5068e068c7488e8b01e63a243088013008e26a450187110e26004c21e86590c5618a42e78e9e81e710247238347009210b4702811500261c5438985a706fe16a40a680d51d16068c4d4871101e615c43cd87f902420d541108b2c8347425c024413f9d06434c8658013047e012438987110cb2196c21e822110ea4244238813f1c6103ce1a388568093385c38e80491c62026470b833d065e07a40798e9704de091c0d141e99ae601240f487150e1e09b4140860684db02646b9804903d238c470b85670aaa0cf41978e9107ee06fc1be826d066f124c1374281813238c470b81bd04da08fc87082af1bc909b62ae86a10aaa137c1368e97048e3272136c7130e1e38520f4ce310d42385c38a870f0aba155419e832f1b7e09b412281a309be2d7c1518c2f0f8a42644b28e91197e181a0d1c1e901aa3a2c2d98099022e1c54388870f01e63a5c3728e910c0e06f484990e121321a9c4b38bd682c331bc05c8b1280931fcc009c7150e1e15cc00986050c0e0f740de81611d2e068c5d88d731b7e01243798b771bc9012600990971c2e045c38787110ae601243628e9f02c23a5c0d180f31d060d2c06a8e8b0b66428a0d1c7150e1e32bc00941618026425c009870f0e2a1c442b980490d8a3a7c33280d51d1616cc30381bd067a0cbc70b811702c238c4137824703d2424c84c8bd712ce1a9c4af41619c2e004c38787150e2215cc02486c51d3e035474585b30c0e06f42ae85550346137c741834b14ee05343c2816083471c3c04c832f0e2215cc02486c50cca0cf48ba8275091611ca09fc25f1b7d012638787150026066c30340138b0e04fc0d1809905020cdc079801318f60122009c099066e159c2aa813f002616741a0833d03160a041fb837d01e6068c2b987110e1e21940a5819b0d8a012674880d50092) (ReplayFast.packedGroup 6 0x1a6202ac55f066a1a843708113021a040c0878569067e04443c687071b5a36945a589f118de2b7c526852709fa36cc6e181e303d6079c0ee89f718d62dfc1a08d3322b616842d1860118da310c62b84b3000e103c01b880f1b761ccc06480549b87043c56f855f066a1a843708c6f09fa0b5c0868b4b0a4e0bfc0888a4d022627c438381030ad20cfc6e183fb116e225489086651b9e31ac8ad858b1bb231b42cf8c43081e12c43544dd9822229346e8c4b30d35373e08183fb10fa0444526811313e2159419d84110fba1aa42c584b30d3e31b26e1c10d1696149c17f8111149a044c4f887070aca0cec081828904fe0a341428b7f184a31b45fb8dbf18d610446e1869f0c9e199433d8c5f2242319425188809b87162c2d28615188621ec25887349b7f15a419f85a122b536ce2af83350d421b84086810f0f1a36b46d285570ad20cfc2f5862118d617bc1fb8c569b5f0164399872a987301e413f8c3901ed36b6086810f0d661a9c1e84da5821a043c35283bf877e2d426c5c5570ad20fda326c64d0ae9361e319821e9afb0a3c13a4d739a7e20146164d63856a08724d1cd39134535563bf80c29a97130405b4d4998d21bfa22dc45b08ba102269fc117000134e61bd841506f934de31385e69a6b18bc3654d318c521b6c3644d1b817a082a68cc39b06f5343e29d86fe9a1308dc316866096ef0c0409a8b771701341e1cb83649a0b111c87b4d038ec21e5a67fc3990af616aa67ec1a5023d0cde19d810d065a04440488337012533e637a860499d70a8c1054ce583a21822670c47116a9333e1bf814d0b592b4e086811115a53326318857499671dd486b4caf85ae1b52656c5790d3a16b2654c62d0435329e8858c2e994742f4867835500d6048264ec06900ce0cf263ec38f0706344a63dc41912f131e614b828f029131de1a3872698eb134c2174c73874a0de262cc01b0042108c3f44c4d87c60e0c61647dd83d6104430a449f851a12cc05587dd00b1126e24f85510935312601a82fb01ed30c614881ef02820642614c28d0d2d307e29d80fc983b0d1c825408f8c72023c10f9127060a03fc2438c1c811f18e4185808f01fe3076297843a97d7134c87b44bd897a12d41bd4be989ce1394295848506f92f8e2a7855b07ed06de0dc81b706892f862158bdda1ea0d525eac30d0a661a0438146258c4a34248ad4bcf8e72003a593c265029528ce237842a934b1d943fd49a18846018a4a8c51122c924260b8857d19fe04cc5dd814906120a3c00948c98b1204ca206c40d04030a4c0a4412984022c9c08c81290366410a094c129164e2324098440d80361e9c206420191922c9c4848201039222e40e78129134207442dc861f12a20d140a4828f0265268e1db837a92a306c42dc8131025a162417183d5129904a64848201039e072459388b902de0504094834491c73d0c82283e32079237e189853b01fd234e3089044840326844848b27117204646eb8201036206bc0d9805d028e052c0b783450616099418687f70c3e234c4a888e31fce3b447f48f2d11be3f924a8c1191f7e3c9c7668fc111be3ef2471c1191e8628cc76e48df808a184446f48d382323c2a467c5030dc108060ce819b040123262c38b2684032c9c484820102de051a100c909164e08040a3816d02e20172100c19912122c9c45c82010b0604c409a816d05b20d14180814a840306644d08909117208044648b9f068a187c18387f691932c9c16c8587026908060cc8909164e22e408c88c9060208041a288cf208508060b682009193052c48448c19192247c47188c091932544464803b11a5254601a88e312a126864848b27130f05cc2be8131032e33fa4c2c1b30b0617924bdc58714e925e60f8806092b31a9c359899a92af25644bc89570bee26124bcc5f10bde25424bac52d0d821bfa4acc989134a17cc4ac496d8c521b2a4b0c53712b70c3437f49438c0a246630681f322b511ce2948472922f18442e649118366160c2f449058a6a36a2471c039006e2462463c7310da9142e28591648f6304d414b813087b312d424e4129822e04648138b27025222f4199805d164e06c4094813505c61ec44af833305b2244c30f811907b2410c4a682e1064e1d6c46380ff11c6241401b89270b8a24b2482c1191dea3d144888f4691c704644a18905122e00dc05c8f2c918f231c47185c511bd252e022800e928b108431148bd82e2251213dc037018504a659385890afa160c1998119036224244af814b029222f430f812903360f5402e904312f60b0c08c827a928f141c204494582620b7c099490b8926025a3d8c17302610f6659381b107b2160c3d8890b1227160c0d88333064e067409a813103ae0b8c0b989a28f632c9c1ec8583036204d417187b10bc5242e16c813487b3046408b83d912be409a484c119022e409a467c1b1033a0b6416e8135129a16241ea47b1964e06c408c811705b20b840ce895f1ee61804783890b01923f7a1eccb2703620ccc08c83d918fa188430f8947083a10944ba88d300523c342e48bcf05c6261a1eccb270232045c3d8814b205206c41ec82dd033922f60b881488f630ccc19381d7164e06c43d88333164e04648228f4320863c2c45e813517760b8c170805d1dba244c02288c6917b04648218b270afa162482083d50c2225e23d8cb270362))))) (q (q (q (ReplayFast.packedGroup 6 0x1c1c17986cd07f60c9406488b700ca016c2a084110de22dac2f5862089a304340e280b9022627741a080550206043c44484d1062e09fc1468285167e2db459d8dbf16d6104433c878d0dd2199433d8b690a3e1bbc45a87350c9227da374c10d021e02e433c878d0226277420882c90aca0cec08186490d3e27dc5b786c70b163afc36a88a5114e21dc39a86e90fb919e62b2855706760cb433c8d499a921a7a268c1c50172043402a810f09a20bbc17682f316622cfc3c6814113f236cc6db8dcf8aae0cec19686ff04de18dc3644db78dea3a6a6d9c557065a22024fcc14106760cd42af833f0dc21a644fc48818e0636cc38045238ad20cfc2ff862089a3071405c8889022604344ee80550206043c19a85690abe0cfc26881dd03d62cc45b58621196617ac30085ff16ae2d743c6896d081e148c37086f113ee2202268c1c5017204342688b3b0682044c4ee810311120b2486b8775064a01945d8878707f620bc4548925117236dc32a8b6509ee035e03480d7192611426dbc1c5059202e402a810d13ee33de36a8b6e996715a419f85a322b52ec6003840f162702b4588c0c900b52226086870d0e162dac6df8b6c89a304340e280b9066a15a42af833f09a21c343848b6b0bf22dba268c1c5021a02e41a0811313ba019c1648103021e0c943c380d701e615a42af83d6838b0d0419d8113021a040c087833f151e272c17884d116260714324864715822c0c162828500d612b467b86cd153a36fc58781eb21ae1dd43e880ad045a000c003811b17622bb2366c00503ce32cc05641c58abe0cd408784d116261b840868a8f05e20d042b4833f16221b348ad8b0f1112071416382c5054a2a8c5608db7153a163c71a8237037536de19a833f233907160878113139610440f584b3051a1c2c0868a8f0aae040c19683fb092e0c9444a810100ca1a6c614858d0b1e19945768a9d0e06373c0e28035006e2abc5e18afc838b17ac086810f151e040c61c81c5159e36dc5574dcf821e044c4e5810d151e15942b485250a4203b457e8b0b00b20dcc00183b49b6f0cec19f814113f321ac0c54889821e1344589855f066a1bb64b686e08d9b157c19a86e10c521b2c34cc557065a2c546a444d1821a043c54782f10226272c1a085690d9a0b2c2688b11051a12cc37686c70d32162c44481e303ba07ac5518aaf161e17fc699488989660a34384810313f11a66366828d09661bb43638709021e044c4e58557020615a419f832d22b62c3c0f5841107f622544448699223619942f58702911322a402a88890da536ce31786c89113043c19f856922b62c3c2c68aed1152043402a85c301e6222436a4c658eca4372444c10f0ad2157c27a896916051bb6384810f0226272c0868a8f00aa155c0818569067e0cb475b86ed0dfe1e3429388890b16456c58781eb0c2233c2444c10f0e12044c4e5810311122c3c0f589f987f6225434d4889821a043c54785270ad20cfc31085eb0de222c4419d14f0d351bb6384810f0226272c02a810d020615a433288330b161a644448895227e0fec0f181dd03d62a8c5578b0f1a6617fc2f586ed0f1920ce3328709021e044c4e581030ad20cfc8ad8dcf161d134616587090d9a04340878a8f05e2044c4e5834100aa159419d81030ad20cfc26886c70f1a3adc419915b0d3e3abc58786650c2207ac37688af116e464c1fd86d5050a13d456088358c9e2c0a419c055021e044c4e586cf1a52001c0028aed0b4a2a72367c113022219cc2d2801a8ce7044c088801c8c9b008c0028d2889a31b342ab832d09a21bfc31486c889a31b34086810f151e0d0402a81110ce619e433b8acf012a01e43648dcc80ab155c086810f065a044435080550dfe36cc33986790cee025426886cf055e0d0441980b916162b3c03f864c906704340888095167e2da403e864d9b6e193410c46cf821a04442af83350d421b840898103021e15a419f8b4b13e231bc56f8a4d18ca309438484fd05ae129c290827f05ee1a748ad8c6b03d6104435444d18d42155c19686ff0cca1c042af83350dc204340818111099a134c2688dfb1bb20efc38486cf017637944fc8b49094e202423bc83308ed1b3e384810d022202540898103021e2a0c4e28ac715ba01e413f82f7094e11dc6e3883510621b3c3bd84970fd601440554dfb821a043c7024db380aa157c19a86a10dc204340878db31bf6381605f80bd0d5a2a526fdc6a10aae0cb437f86650e02044c0878ae31bf6379405d89c50822101457085fd15b137ee6ec84b3051a157c19a86a10dc20efc38484d1099a36ee0818dba9bf3044c08689d503d62d32571c10d021e2d3c05d8ae2877f043408783be9bcb044c08689d5082210145a685fd16893766086810f0222283405d8a229b771cd444986969b671a842ab832d00aa1bfc332855f066a1b84089810d020615a419f81111b66456c6f28dd9169627c46378a4d18da31ac38482d7051a12cc0f58dbb104a1dec1fd80eb01ce37a600a80c901513766089810d02060a9c156834101722db45b789dd1bb22daa6f2c1130206043c0888adf16262c444e58a17161e0a9c1568dd98e120a342598dcf83d6370e1fd8dbb912a1a5a6d9c6a10aae0cb402a8b150dfd28a658880b916d927de05c84fd16dd0d06086810f022228a405c8a16823b1c2c14684b3023a) (ReplayFast.packedGroup 6 0x148e259810d021e2a0c2ab832d0e061c04332867d0d9215d43298651166a30a45a38067231905ae2c580e7021a05846ec80d715c612cc146810f150613c402a85cf077e0b5c58b41698ad20cfc2fe862081af071408680e702c2043c0b5816901ae145428c8b490cee1e320e2c10d01ce043c2b4833f0e1a1c1c5a6878d0d32456a0b4c10d01ce043c54181611bb2159419d84ad094e12c45a38b49168219dc3c681391bf207140b4869f0c9e19ec3238b35167a0efc1688067050a0be44284169827237e40868b4d02d6044c4ea833f065a162c2d28b1f000a0a2402d875700ca1aac43d81690c2a04dc2f585f103ae2ca20e2c10d022627540878a830ad2157c0138969168504e62b4833f027105ae086811313aa15a419f8411081e2d345a081398b3e456a06bc161021a043c0738a8309e2044c4ea8dd9020615a419f87350fda1534453911d108e20943bd80d7169a456c6df859f163e2d040f382891761035e0b0810d021e039c54184f1022627546ec805503d6043408989d5021e2a0c48e88b9195e2d443238649168e2cd414282cf1762035a073c1390abe0cd437680e70226043c0b080bb138a05ac5708411021a04e43c687070a36376402a8103077e1b1c2778eb71d76184475781c515c60a34259873511261a6a0e2c113021e27143678d29000e001456a85a51531039e089810f02c202ec4e2816b15c2104408681390f1a1c1c073851b1bb2015408183350abe17ac37888b512da1b841df84ef0e6a12cc57188af232622d4081810f09de1b5439a82d1095a2adc3278ada82d7043408781390f1a039c08981610176271428d8dd900aa15a419f81110c42456c2f5858b0b9e1bc436388b1229e05ac5718dbf0b3e193454c416b851a374209cc113021e058405d89c500aa15a419f813915c2456c2918aa9006a31a46c1413981ce043c0b080bb1bb201542b28557067604341968111027207140b58ae30cf219dc563809500f2373437a8d4882d717ac089810f017627145548035082207ac38689070a36376445c8103096605ac39a87eb0f8221ec65581c70c2a31242c780791bd507160b080bb0aae0cb40e2413981ce058405d8557065a04e40e2c7030cca0714571816b02c23764259828d0226043c05d89c508221c3428d8dba838b155c1968703021e02ec6ec833b021a0cd419f81110cf219dc563809500f2371c6e486110d3a360209cc113021e02ec4e284110e1a146c6ec81030bd6180c56c803702d604e457186790cee2b1c56e8079094e1c6209cc4b3027105ae08784ef09d62b944468ada8273044c08789c5082207ac3868565020615a439a87eb0a9a21ec40c88250c2a0fac02c858b0b1a0da400183b515a9039e089810f02c202ec4e289071bb2015445c810d06320bfc07580e705f60bdc3c68aa9158e148c33c8ae115c6104424f80050e4e2a643d289f9028204e46d98e270dea373a0b0c10d021e05ac5a5853f18d6058417f82fb0f1a148c5e44161821e05ac56f810d169615a419f853f18d618848ad85cf02c20b5c27e85eb022229340e28c6d09660a342a3811313e201540818b6d0f1a149c37888b5116e1cd41fd840503ba315c3008bc896db15a419f8621022627c40868b4b0206148c2fe8bc918ae077429284050d5109b6293826c962f2c5c34d45cf866a157c2e7453f822205ac52681c518da12cc1468547021e2b7c08989f1021a2d2c08183350abe07ac208853f02c21b843148b6d01de0b3c5fb8cf58ca615d25b6c111149a044c4f8810d1696043c17f80eb01ce0bec17b878d093e2f246128699000600146188b7e81df03bc20881eb0d520c9406680d100ca38e400a80e5015103be0f580ee8a7f07ac259828d05ae14fc077c0ef01da03a419280651c7237a229fc2d709fa10440f584b3051a1aa42a680eb01ce209400a80c90a7d07162a3816b02222934087811313e204345a5805519ea0714144827f050a2dfc6128bf71b7e19e4635878d0822149c0888a4d021e2b7c0868b4b0206193c3248c5f02c213dc25688c68a8f05ac02a8569067e1c3467d8c6b18d2456a0e2c16b19ee33d40e28111149a043c56f811313e204345a5805502060c948ac8e3923262db45bf80051092151c62f4b6d82d633dc67a81c5022627c402a8dbf16da10446354cf7821a2d2c08782ff05ee1e3433c8c2499eb043c0b58adf021a2d2c16782d717ee19240b04b6d822229340878adf021a2d2c081832522b238e48c9854718be13dc25680690d5203a40544b119c7201942588bb08a8f191c0b084fd0da9071608989f103ce07ac5bf8dbf18d505ae02a8113021a040c1a081c501720b244ee816b0a8e150c25684b109662d945ab8b6d09a220cc44483fb03ce07ac5918cb316d5222608682850c9e2cea419c10d1152191c67b46778aca155c19d832d0cee3522268c10d021e0bb41798b3f0cf21e320b5c10d038a02e408989dd05920d0402a8103021e1344591800503ce0a24444878d19ea2dac38684110d9a0bb459f867916da163c0b5805b10661d5a0b5c28903ce0014086810f066a0cfc01280c901aa02b40dd877702361eb40b546cd8512079c00283250d9a01945884cf5822604344ee81030ad20cfc31085fd0a462d74598840513e60bbc67a8dae91130d041448113021a02e44ee81e7000a0b240818569067e)) (q (ReplayFast.packedGroup 6 0x18fc3208b03158201ac6c748538aae0cb453a86fe90a317546d248118822218c3f247dd8816009c3f6881107911b460868de10fba1b3c05d8dd90c8e2d1c0348d988d9f37843ee8dd900aa34c42dc810d021e1a643c686cf0c8e192456d8ab700d63662367c10d021e2a0c17f851b022627146ec8565067604441df8da509de1b4444e88a5227e21dc37786f10cca17ac34f858b0fca2b842d0859f0d9e2a623eec0551a6237842dc85650676044c086810f022202f405f89bd140a1a643c686b30a320bcc3ee8a9505961b4c44e88a5227e21dc37786f10cca17ac34f858b0fca2a442d0859f0d9e29e23eec10d0222043c50286470c922a2c53f875780d636aa382c10d021e2c3c05c8b6a8d5b04340878de10aae0cb437f878d0aca0cec34f834100aa044c08886190b42167c01186ed0d5a001400589f48ddb04340878a9d01722c8a36aca750aca0cec34f811313e2044452680550c3216842cf8b7f0d9f008c00286ad9a52349c3728d248d33155c1968d370dfd176e6f085db18d90f466f0810d021e0f4233ec1bd0339194619f832d03ae0672326c1b3033917e605c8ac08bb704340878a288b9f3784086810f184a2cf405d8ac68b4f176c5c4456b8d921b1c3178bc28a93180c6d9453f88c2024a291c6190c0d12c6318848908750dae0f58612838b07ac208886682d71b943384169843a195421c41618c06362a09cc5790d3a169a08ec1d1028d039e2bc869d0b51035e06b86ad0d4e2dc206bc853169501566f0810d021e0cd42af805502c2035c05f80bd027204742f580e70f1a25b417986e10de22a5445784ef05962a7a073c11d0bd604e4087816101ae02fc089810d017a26f40738a9108221c34081816b02d21f7443d82190e6905a60b080d7017e02f40b5811d0272043c089810d137a039c54884110e1a015408183350abe05a437a86e1152a13bc16588c682d3162c087810d022228142b2855706760cb437f869f15260a342c68a85038a05a410cc4ef09d62a544468a8a82d305ac2f5810f022604344de841103d61c340888a05120622e40818809101e1dd43998877015a016c30990bf0e8e086454a8169111a29fc0358a8a84331c142e18032838b15942b48003111e0eda0b5c10f021a044450284a709662a3433b8a92823b04e4087816101ae02fc089810d017a26f40738a91082207ac3868111140a0154081811d152a13bc16586d5114e1cd425684a709662a2c5468a930c9e19dc53f878d050a152208ec3350abe1b843148cf50abe0cd43708139021e058406b80bf021a02f40738a9112da043c0868a7f0abe0cd43708629022626f42088111140a155c081832d0e0619942ba888d0c8a2a2c54984eb00d6368c08e86111b4d04e60b080d7017e043c08680bd022228142ab832d0a2a1464546878d02721c0c38086810cfa2a042ba86c90ca2194c5458a7f043201ac1028d8e8273043c0b080d7017a02fc086813905960b1454a8a7f02d3194c2b5413981ae058405f80bd021a043c28c878d0a2e2a243018a7d05de17ac0888a050a2a2a3433b8a93051a044c4de80e7152210440f5890300aa040c88d858d150a0dcc29f86eb1cf2052c1b5910f1c4d039e0b080d7017a02fc086810f0ad20cfc31080e70a32145c3c685fd1511039e0b080d7017e02f409c80e7021a043c2b4833f22b6173c54a82cb09de1c2402a8103118d04e60868111021e281425884b3150a04e454940e781ae04340b080bf017a043c2b4833f0c42456c2e78a9505961c242f58113137a0444502805502061504202840f15122a140b4860102721e3453e8a9305e607741468cf081af058402a8113021a040c08783350ad2157c19f8dd901ce2a0c4ea81c501ae2b8c146816b0a8210442028b4d168a18840b486010bf217ac3c68b29077e0bf40ee82d719e105ae0b08dd901ae2b8c259828d038a043408780e7150613c408989d500aa040c2b4833f02d61e3428c87350a9a22d4412877b0a4618842f586f106322ec42a38b41000a32cc58f452382c2376406b8ae30966040c086810f01ce2a0c27881c502d61e3428c873510f6229c45a811313aa247402a88b9066a157c5a687270c9a148c2f5896d0de21b8418a86d5077d19362f687dc8a47043407381611bb2043c54180d715c612cc0e284f1020605ac3c68519169a1cd402a83350abe1bb41df86c71b96184475d416b82c2376406b8ae309660a340e2810d021e039c54184f10aae040c19685230e6a224c0b587030cca1a5a0b5c1c502c2376406b8ae30966043408780e7150613c408185230e6a224c1468569067e05ac8ad858b0d3505ae08680e70c9a2d142f581c502c2376406b8ae30966043c54184f10206148c2a6877b104a1fac40c828d022627542b285691bf205ac5d885471682000c1da836907cd19362f581c502c2376406b8ae30966043408780e7150613c408185230a9a1dec412873510f60a3408989d5123a22e42b28557067615a419f832d02d2180c5a68df902d618545d8858f16822c7c2a3800303260edc0c887270b12052c3e48575047e19fc61786ff0c6e38ba2a3c77b104a2c4a291c16101ae2b8c086810f01ce2a0c2788dd900aa1454267851716922d140b48b4d02d6148c2a38e9b0a7f1bd429f4547821a0dcc5a0858d1d0d14fe2b28557092a18d4364888d0871) (ReplayFast.packedGroup 6 0x44450b8de10cca03bc2ed849f00f201ec0748acf16161bbc340878c81df0344087805315be043454782f1020603cc0d68325058a03ba0d6c10f00a62b7c6f08055021a1c343838cfb0e0a1e3435c85d10ae903ce088810f00a6285c14280ef8c922b02068c0cf021e014c6f0810d0226272c1e880d109f213d40798b0301ae03bc36381ad04fe071c02c427f8222043c50b81131396243c45c800715da324c136c3591cbd071e06b810f00a62b7c1e882cb00aa16e43aa91930da506b6086810f00a62a3c08989cb0aae15a401b8afd07ee014c087810d151e044c4e5803715fa00d45578de101de1e3406b80cf15be01542dc85eb0c0209b45d5870481df043c0868053151e044c4e580ef15fa06b401a8549155d06b6029810f01de2bf41e880d109ea2c0c0868de109f203cc29e8adf05961c240678a8f05e2044450b81131396040c61c8acf0cf2176c146872b064a1ccc3c7805901ee000c003807b15da2c2c1b987b881df043c02983d101a213d4581810d1bc213e4079853d15be0b2c38480cf151e0bc40888a170226272c081803718722b3c33c85db051a1cac3998059000e1c8457640d187a2034406bc6a10aae0cb4086810f1bc20f440298adf0d4e1e3437f8d3700a90346087805315be0b2c38480cf021a2a3c1788111142e378402a85b902061b5c45388a907f609fc1468285159e176c56086790f1a149c39a84ad1069033e087805315be043454782f10222285c08989cb1bc201542dc85650206152c2a2840b08221014079870515fa17642ea83d1154a033c36b88a907f60a2413f828d153a2b3c2ed85a10ce9033e6f08557021a043c19686a10d4e1e342fe870080a7378402a85b91172044c08680cf068202e44ee892501ae03bc0688317055a0bbc26885db096606b41e889f70f16228c45288a90eea1ccc0e380ad0a8e02ac06484050e3e014a0e3cde1019e02e4086811313ba0d0406b80ef01a20c5c02a85b9055a06b44fb83d10f16229c5888b57114a21dc1778b3105da2cfc0018005164630c42c585a30fca1c120d6cde1019e0d0405c80d701de0344086810f05e61e341778b3105da2cfc08989dd059201542dc81c70e0a104419080d50bbe17745ad802709f606b443d8817079106b6089810d13ba10442ab832d06d617ac0d64321882200940d587b522960194439805b0c2e000c002858b18622c8a0e3c557065a17442ff81ad8e0244c438140ef822604346f080cf0172277402a870d0e121c145b785d516b6009c67940d7822604346f080cf0172277402a8557021e0cb40f181dd03d6035459887050bae035c2ff888081af044c0868de1019e02e44ee81eb0e0a015408781e301aa17645ad80270bae0f4436380d71aa103460868de1019e02e416483410206043c0688543094e12b42598b6916ca176c33b88890f1a0fec41986471b5903460868de1019e02e41a080550b72043c068827f051a0a1459f85db167619e43c6864907a227dc3638dad0f16229c44e913f01de147c5b4867b0d5a1ba438240ef822604346f080cf01722774081873508221bbc38286650d590346089810d1bc2033c05c89dd05920d0402a85b90aca040c08785690e560fec8ac83250f66205443b88a9223a38e45888b5701de1b3406881ad0d5227dc27d80cd09ee03cc0568b650baa000c1ac8705076e162c1a841ad9bc2033c05c810d16462d5c08989dd059201542dc8569067e14f40e386130e0a168c31181ad07a21b5c06b85fd0bfe27cc5ae41ad822604346f080cf01722774164834100aa16e408785d70baa03545ad8025035a1a4c64e83ca838f04346f080cf0172155c2b485eb07ca0fdc5ae40d18206033c164915901de0fec454872b10ee1ccc089810d1bc202e44ee80550b72155c087832d01a2015c29e8025004e035407985df0bb20f4438286d706d61a8406b85eb0e0103be089810d1bc2033c05c89dd059201542dc810f0816104407987050bb20354012870e819f378402a833b02260434081810f0ad20cfc1968111169629344f880cf06421b542ed870b096615fc69888530f1a0bfc29380ef18d621542c586230bd625a462b89ef179234dc2ba81dd006a18b43958c390f7e173c0e3813704dd25a60818de1021a2d2c08989f10222293436a85db0e1612cc19080cf021e01542bf8d3110a61e3417f80ef18d6149c2dc8405006e03440f18bad0bae0f4427e87351b89034639586a90e66034402b48c789fa1b6242ac70b0b72215434d8c6f112a175c1fd81e317591b566f08cf70642033c08989f1022229340868b4b00aa16e4081810f0afe34c4429878d0e0e1b5463581eb01de0fec2a184ad1152317c36c864718dd1b56086810f1bc201542bf8d3110a61b543c64321819e044c4f88111149a04345a58de100aa16e4081810f064209fc14682850b9e176c5fb86790f1a149c324864f07a2317c27e84ad00d21b6442c88a7004a009c39a8bad01e610442ec8c6a819f378402a831b063a0b4c06782cf01960b5c5d68bf718de175c63588c7022627c42088111149a39c425684b318be193c2ed48c7975a2fdc08989f10222293419d833f000600140038b7f188604940c986410b3922d6416845090cf1b64205873086a307ac208835090c7043c08989cb15be378402a81e303d62a8c2eb87048c7f04440878a170c5a))) (q (q (ReplayFast.packedGroup 6 0x12cc146857f1a62014405d84f113aa214c3c6851900b2001c20780ed019e1cd418e81e3114e1b6406a85d7077d0166025810d021e378402a857f1a62014405d88530f1a146408989d509e2014c6ec84b30e1616e408187dd0096378402880bb021a043c02a857f1a62214c3c685190226275427880531bb20a34259870b0b722d0c02c80cf0bb2035416980251942019c59a80e10aea190c5a340cf821a044c4ea8103169a37e420880e880b304345a18b41123a044c4ea84b30e1622e42b285690006001458f87271926033c06883b711160d644238b4700d21142028c0551a6237840258dd91172044c08789c5120e01640038ad500a213b427584cd15ae324c1368ada80a3012c6f0810d021e2a0c45c8113138a376402c89070e4e001c00280550afe34c4429878d05fe146c029828d09661c2c2dc810300a2034444988950e6a0fec205841115ae2b842ec85d51549034642e828d09661c2c45c81030d3616542f681c480a3043c08989c51bc2012c6ec8059000e2b540028a99021a2a0c02a857f1a62214c3c682ff0a36014c259870b0b72040c0f581e303ba01445708aa115521fac39a85a30bae1f5445383bf107a034202cc10d021e378402a857f1a62214c3c6804b1506146c08989c500a6376414684b30e1616e4081812502c22b8402c831d03c62a842ec85d715ae219c1df4059821e040c6ec8113138a0434541851b02c22b8417f8059081603cc4288ad682c307ac2088058824b378402a8d310096133474d40d1821e012c6f080bb120e014c6ec828d11720cec19f8003032230c439381370b9e1f2403c820b04990166068854d104a0162079c113021e27142dc81030a8a102c56b85d90baa2a941df83fb11521b5a077c58f0fc9033e086811313aa040c2c585a3019d03b6003840f01d3151c2a640cf90222d32029c0e90096378402980bb021a02f45a784f100aa16e40878569067e15fc69888530da21e341df85191b4a0b5c36c889d227e033c18c8df90de216842f58622819f014c6f0804b017a02ec0868b4f0da20efc16b84f100aa16e436c88a510ee227489f810f0afe34c4429878d1b4a1464074811313aa159419d80ed062e1bbc332869f0b1616840678617169903b60298de1009602f405d810d169e1b441df82d709e201542dc86d91152229c087857f1a62214c3c6870701d2040c1fd80ed05f2173a076c10d0222288c08989d50aca2c445a085a50ce903a60258de100a602ec08680bd169e0444511811313aa13c402a85b9021e2c7c002857f1a62214c368878d077e369416b86d911461dd44248b470c9e2cd40338daa819f10442078b4d0b3e2d02029c04b1bc21b3c086810f15c602fc549404b9bc201542b2833b0226043c0298adf1396033c0f181e703d62a8c54e87050ba6012c2ed85a101af29d434f404b80aa014c0678de1021e2b7c08989cb03d61c14025886307a2078c55185d915ee13e420585d303ce2a740ee8aaf063e0c8c0868a8f0222285c2dc8103065a12cc06b80ab00ee01e40748acf0e6a1fc4453883d035a2b0206bc053019e218c1e8810f0226272c0f18aa300aa378456f81eb0e0a176457b84f9063a16e43b9919301ae1b5a068c0e501da013669180aa8097043c08989cb009a012c69540cf821a043c0298a8f0222285c08989cb15be378419d833f01a203bc07280f306360b1c15282c515462b0432485db0966033c0558003000a001c54e8aed024a064c31f859c819f0154087805301a203bc0868a8f0226272c01a8aaf006e2bf40b08adf01e60b1456086490bb637841638aa30bae1c143c682ad01da033c17885b90ee21ddc89f8877064a185c2c786ec81e704340878de100a603440778a8f0226272c01a8aaf006e2bf40b0878d0e0e039456f82f10222285c08181c704fe176c07990d70eea02ac2568647160509fe259828d21b1071e156810f00a604345478113139603bc01a8aaf1bc203b40688adf05e2044450b890f00aa22e419d8103067e000c0028007153a2bb439381c70bb61c2c146849721ae44fc8a7827f064a0c843c64325821e0cfc19686ef0de219a42f58acf0282075a156c10f00a604346f08adf121e015445c82ac81df043c0298adf1bc204344878055117203bc156c6a10afe214c3c686b10e5103be087805315be044450b81131396243c45c80ef000a2a743938799055a0b1c1628aa3023e2b040928d5a855b04440878053142e034408989cb01de001454e800715da071c2ed828d0e162b7c0868a8f1172243c393800305e2015419d8103067e0c9424b90d70f1e44fc8a7827f055a0c8635c859d13da064a156c10f00a62b7c0868a8f05e2044450b8de10676040c196878d1a6a1b2c293863701ee30e403b8271159d09fe088810f00a6285c0e385db051a12cc42e8adf021a2a3c178890f1bc2015445c857f10a61a6c3c685270de217b42ca41c78222043c0298a1700aa34c4324864715821d5c58140ef81a2033c087805315be043454782f10226272c02a810300b2019407781c70bb603cc3248d31158233ec1628324838f043c08980531396033c02c806501a22b7c0868a8f05e2044450b80550676040c196870b051a127c192807700f20b1c1628acf15462b0413885dd035b08442ba40ef821e044c02989cb019e01643a9913f00ca2b7c0868a8f05e2) (ReplayFast.packedGroup 6 0x2114867859106a5173636a85cc8f6f0b9c3704797a1fe10ba3cacd0300e51e4622383548f1b0e1422387328f170e146164777934a0d5a3b9c15502c63b6a3abc44702c6027c1c781c5179a00422c8c5910b991d5637a891919f11d4e87d81c48e471c8c5194743888e0e0c399c355234a02ca395c383219e42f4420811f08ce171c2ca40b388de0dba057c0af0166131400f47118a5636e2387ccd906a91c16245837a867b0e3c0b1833c8df309440a246ef8e821e62376c14d02411ba6519838517b907a608281e88dab21143ca464f8ae6193a369d0a10855048e091835682ef0cac19c8177154d1b4618083448d9f0e7c00e46cd86021b32363c5730d8d17e636785f914fe02f459d45f9817e17e2367cab717ee02ec59a46cd8606052a363c47b097a10da360c4751e751ae612b8bc102911ade0bc81488d671fec1aa46b197e22ccc03d8a348ceb15dc2b985510df21a2c33a86828d371a6c59c807914791ab614980b28d3701fc03e8a208d3316c47a84693824219e65d787968cef0c44380466b8ff619463cd87cb0c85193e37a86848c8f1e643e48643824205346b290908c7f098410d461783a2034230ac25f0435180e1a381150e5117d6151826c8bbf0e141aa45dd8742120c1bd459987421664204852d0c09176e3a1885e8baf1ff41b745d1857e09b22e7c3550b4f46941b745a5857e08722b5c3dd18e5155627f84088a9b0e941bd454b97be0d522a4c2b50689151e7ab85b31ea115160aa83830679150e1c28153067914f6301868a8a2f0abc2698b5489e3138c02544ef855e134c5ce44e990522faa0f4c70703d1139e08c8bb689ab0d2c43a44d1868e324a266c11922e512ce08586b6834716c40d141c78b06071a079c1e301e5127e08c8000881b05c4206440f8b0e2dda205c1150e4d0fee025855487cb0b5c42c4125882604921e8c62b196d014e0ef805287970d2469f43c9850a1c421dfc709109d0dae1a48c8486a3161c684418f8c7210ea0c6c18f067206321a0c57d11d10c963179124864718bc40343218c5a1e4218fc1d10c190c7627e878a80a30c1c02843138626343a18cc313183d0c5e1a48c1c862b2c7448442ef860e25d2156c639043d09fe2c4836284db18e410e42198a221fba0f5c66b0b2d071e0d98134838b0e3c1aa41ad883201820d5c2e70a121b820b4c587047604ba0b0cc790435049620a80ef8b0a0d8a076c3e3037e2f9a074c4e90a9e139a070c1cd0295035623a836e81a309ac0a540cf8c66098c10d405986620ccc847405582120a148ac40538be61852028c6c10a5a1c02025c557021a043c19680550b7237840258051017a02fc02c878d019e014c29e85410a2e2a240688a9505961b5c45288771102043c089810d137a17ac2fe836b15210346086810f1bc201643c6804b00a202fc05e8055022626f434c86b90b4e15d454385dd01aa00a46a340cf8d421a62029c10d021e378402c878d00a6012c02880bd022202fc50284b3022626f438580550b72155c081832d01a20c541778a7d01de033c54a86d7114e1cd4208840515222a242ff856b0e01033e02a80530e1637840258051017a02fc0868111021e281425980d1062a01643c682ed15020bbc53e80ef01da1edc18c8113137a16e42ab8103065a033c407887701c22a1c07980e901a903ce01481aa81c3033c2dc810d021e17542ef80e1152103be086810f043103860878113021a26f4077861314f217ac0a0865081a304340878de100b21e34029804b00a202f408880bf140a12cc08989bd0e1601542dc8557065a034443e80e101aa0b1c0f180ed0a8a13bc2768a95150e175454886130bd6169c38040ed915216e40868103021e153436b80cf152903860878113021a26f408180e10a9a102c2088a870bb22a42070c10d021e03b2068c0531bc2012c02880bd021a044408780bf140a0a3408989bd0e16015408180e101aa0344076c4ef09da2a542ef8a8681a33784087810d0096014405f810300a61c2c05e8113137a0444502828d01c2035402c878d096601542dc8557065a034454a80e98bae177454881c50bd62e2438040e1858e078c1fd40d180a637840258051017a0434088810f017e281414684b3022626f438580550b72040c16586d707f6229c0f581e30e6a2a4406a840b0bb22a1a02cc0531bc2012c02880bd021a044408780bf140a0a342598113137a1c2c02a85b902061acc28c82f300b22a5427782cb0dae229c454873507f6102c20881e3150e2a442ec80d480b30144179804b0a321acc0298de1017a0434088810f017e28141468113137a1c2c02a85b90aca040c2b4805909da13ac5438a8b0baa177c54880d503d60b1c1a883fb0b16163445b8a850de21bbc1ac85ef0cce0eb454483731519016602a8de10096014405e80bf019e0bcc28c86b300a60434088810f140a12cc385810300b22a143f5913f106e1bc437786650cce2a34068842709a90346086810f120622e42b28557092a0dcc54485f50e51033e0878113021a26f42058411150e1754548405980a20bcc02585190d66014c6f080bd021a044408780bf140a0a342598113137a1c2c2b285570676040c1968007081e1fac2a6913f0ef61bbc05586650cd2199c03b8a81151a1264138863902d10146029870b0096378402a85b902260434081810f1bb2)) (q (ReplayFast.packedGroup 6 0x45c43c43e58e120f9231fc6310c7d014e2018052817f056c0ab913a8103020405f838316a102fe04080bf0c9e1c8a448c135112204c243dc1bd0c991d560e58344810302045a146f783fa1892327c4471f21020604080bf00ee080c08c83470c9e1d5424f8adf0e1e457c2bf88e90dee211483f46f783a2257c0a386f70fed1d563aa8a9515be420a3aacf5515ba3d5a327c081017e04641a3864f2262127c38788e90b7221144298f948c9f0d1c327849f152a2cfa33ac6eb0fed193e7ab864f01020d1c33a8b3d088e3c8233ac119108a3d4a327cd371ea1020632780bf068e19d456f9037010241d233ac64f068e2b7c7aa464f868e21ec24f8829152a02fc08c8965010240e431785750c9e0a8c51a862f084e1bd436586c50992140c21784e108c2154c1f786750ea9193e1a381190c9e28d681a87290b6227c2327c347152a193c81c408182320d1c38d90990ed2127c072824513f2020438e8a35197a0a8c04e814d037a067462c870f1d91259608c871b213240c483b824513f225943178575151e0a8c83984610dea0c8c32286c490f702fc5a78f4f1e7a21ac79a887b1e412d3e5a782af1ead2d3e1a389f91e792d0e5a183471e962a54832862f017e2d5c08c8b4f20c221142f3905e969f18bc0e88b4f0dea2d5430382a3082e2e7c063915b09922d6e36d86c296af0d1c7a580e5017e046438d90990ed2417481682450e3a28d44fc8081197a05340de82a3013a3b9462c819c96ab18bc0e886f50d8a1b6c3fb4a35823228d25a2ccbd17be07124a5c38f02c6252a3c6c1551be1193e37a8119220e432c2b980c7185e132411f864f0d8502fe58a8347168a046456f80bf08de2d54777878d1f2d2d565a4823f151e3d525a8c11912112d3e37a831e8f2f134c3cb4421884212dc1d740bf868e2d1405f87231697111c7ba40bf848a11bc08c9107099a02fc4fc44b98af212e25a2c34715be2d1225ccc730a9a0e940be85310b5a12e424c4b45962a2d141a3857922be3d5424f8a950e1e3e9a54ac11915292d260be8148968b2c545a1c34715be418a510c11914412d060c28132967f1c3c7cc4b3d855e2fac41487cb10a230ba59dc37f17c12ce6400880521961cb469746d388da1b4a376c2210dd902fe3b580bf010d2cd6640866e8da71b4c2158821105242643e58b311a892cce1c1815506d92cc61108205065d1b4e23686d321a918860fe8620965311b42154b2381923dc258fc22100e92c768c986d8962f0d1c0004b1384923382588c3cb0d652c3e2699064961718643024afda03e16d480d4af7822e04547ea4aeda19e1f72572c1fb00c52b8e29986fa95c318642d54891844205344484adf88e2092408c9107099a1dac8658087017e353256ec24908e2145a546c5b51519208e41190f295b31fd484c896495af1b6c3304ad5848e259241bd0a912c91f3641b87cc959f027c0424ac789c2012a542c62715092abe1228aa9844a42443e5870e954f1d943874aa5a0fa16d483c49f9823227e2551c8311f312a862da8ffa906316d47ca4479906211e2278c32d0abe0cd416084f0953f3f4c2da8fce8b9b173408f47958f2a048254cc5b121012a1634e8a850cb6142422f46798cf220f2547c0e5151e441a54ac4d3055e031e07280c7220d2a4e3bd88b6943f1a3450f4a8f8ed6021a546d0d3110605aa45ecb1d11792a1e1578c2e950b1a7432f4a838c5e18cc824470f888e1c3a341c69d0d0522f645e8dd702e22eec0a4813303da0c24540cc7906890cbe197813c802731e40094a7f8cc229f632c829b0e2929e608b8728949b10f43594a35848a42d2514c447038a21e43fd49f5822a05544fa4a238a720fda35bc2570d6d16461a383c3034a1642510c245173127e61228ca6824f0dfc09349f7871e2ef243bc14d10ed27d685485ae871b0e34224835493e70fbc1be49f18afe40ca4f7c57f20850fc62da83f08067069401949ed84a20d12019c3c3019200cc1ab49dd8ca61b12439c34710e527561a390fc818f1e0406349c5890226961d1837a8e1f20a43fd870e92eb1fe4413870e903711c426a4819848a25921f3c81b07cd204e2bc905c87430e84240837a81fb0c1407e464f8c8a193a405c80b0b12160480c480ba0a2160c80543e98fd620641f443938726202c409496d8b6240d24b4c5870afe4062449c5871125246603f80c681670e0c05949039232160c4814919a0e215f480c490f905a113a484c349215602ca481c577202d23a62bf8f92915315e42bf9070914b3e442bb8f928eef0f0c3bb90dc8e931d243cc48958b663e62449c579202d22262bc8ff2910315e47c8474b8b0e16147eb40338e9600ca43ec3dd19a121ee3f281550f3a21de867883c90eb0f0c0d2803290e70f0c87e472382320d24391486783f606b2431c3c309a121660fc915a90ab1dec45448538dea07443fb44678786119a428c23f12bd20de41b84d8909f1d3401e47838f061f22424c7c90415211e6f6883c81bf0d2406f48458b621ca240ac349102920f61128120906b054c419cded024120962d98bbe902f0d2439348158fe2215a408c1550241203e7c285b11f051f960aa87e4900f052c14881468fe30d2400047ef829a35823f2c24502791f7611081208f2f11bc3cb80b28f73027403946d5828e052c14881928b2315c485187c70ff2) (q (ReplayFast.packedGroup 6 0x2c8c7ee4101825201944b1804303a2005445c8115056a449c4828da911be0d140bd898f0aa614e44ce80970c46260c33682a1132a1a242f790248113019402180151172075c2f580891246042c4b18101068a24146d488df131e14e44ce898305f219b40d491230e6e22da080c043020224144c74101822a045c080890d15ee3c040e0c0c91ed9042e0328043002a075c021812901f236a4131853a8203010c0948115022e0b846b186331b52237c801855116ee2672044c065002a04a445c8115022e2bdc07280eb1f5a02241298345056a25c405c890d05c202be316821c811304a457b8115022e37dc6f9806500ae010c00a88b912c6022415a8195068a252413c80f50faa125c166823112b902264b18115022e37dc6f98129117204644b882171a7602e4802890d054e0b841a28279178a0932032c0430252045408b832705720c3c18481cf062225c44918af7133a02e44868d3b12a22564802405780ae236c0f18949032e010a02bc04300ca26540f281971291010e4aa804303be07744ca806511b5010e4aa8057002a04a445c8115022e010c46d8089124600d40e087bd0d561f6405782b505720d1413c80f512c60a44149893d11ea00140b240f584f204a408c8117049a093c03f80790cca263c47a82a1132e19a44ce853316dd02be4aa811700ae010c46d8089124600d40e087bb0fc204040858015117204644b8805b121a03d44a8899b0e120b2c24b8279015e0d1207ac2e5033902be0ec897112aa015c02188db0112248c01a8129002a014c08a8117061a09644ce8f311e563d0432680b9015e2562044c95500ae010c46d810b002a03d408b88df133a02240e185eb0be217dc4ca8983082e288a044c8df133a1c1c4b888b902321ef43dd81010fb21f840d481d9061603e41a28089058623d424b82b3051a0a144ac89970c9225720ecc1290c5a087a0d4c1290232045c194827901f201dc129841081eb015c00a81291172046408b82b50572449c1a280ff00ee09e4129853912c6260c12680390fb61efc0e0405785fa0bec4ce88df1245010e02b8955022e010c0e14065802a2dc202bc01500ae2552029c129117218dc15f86cb033a1b2410e821f05ce0a3c18683448087255400a8129020221c40d680610f4e260c1fe841f084a25cc4bb89950be6014c309858d0b86171c4cb899b1292192402181990f3d015e02b8b711329016e05c82c90561010e2ad83fd083e10944bb89950c2616e42e187b713350056094811706560764199805b12aa005446d81ff03ee07ec49e806501ea248c07c8b7f11be03dc29c899d0c160bf4710804281eb255408b810505f6010e02181c2815f08644864065802a236c0ff899500b6255402bc5eb0be217cc4ce8983083214dc1fb4043932a1c344a481150f7604048a58043121a0b4c24b81a905060a2c2e2895d132e19244cd4043929204548b2850f0a22266c4a682d50351005602d89550666076408b8043127a07d40fe8949132a015c491803505f607043e08065002a0094014890d229225da021c32b01ea03e40a6805b12aa045408b8923006a010c0a38f308087016c4aa811703b2248c01a82fb038204040a6810b066606bc4a48b6d1abe010c4b1827d0f6a125a021c94900b6255408b81d9124600d417d81c1020203d40a6810b008604a46af80af041e257416682c78506125a057c94900b6255449182fb12e20b1c05740f5829a016c4aa833303b204a408a811701ee0fac79881af1292015c4918d5f01e90fae02d8955006a015c49140f784be050a07ac7b501e9015e02d8955065604a404788df01fe267428985390a6a0fac4c1898f00ae243207ac0770216045c01a82fb03820a243e0810111ea1e3c24b80f704fa14844b1808d131d016e1958129039607cc0f881ef03da26544a4870d00b603fc49180f5133a1c0c3808633057e25c417882c7043e098c05740f58656016c0e581ed03e2236c0f7893d03e6265438680ff124625240e48129022a045c17f819b12e20b1c057807701ea033c3cf812d0673400c80286e5200103d619981d901ea079e06c890c815f236c49e81e711ea0ce405740f58a4e0bfc0858129022a00940d387af229632ac8ac80f504fa02e44b1820f12e11ed616a82d313361ea64a8890c851304a408a8119022e001414481e702ca0b3416387a912ba25c43ea820f082309344b1405b83e2236c0f98995082207bc0f685510a9e252449e83390666076408a9165121a009416981a70f6a019402d8003000a02dc47a43eb8a9e0ccc8b24057880a076408a811700720bf42fb81c30f821efc03287e31166015c1f59123004a11b44a481af1e6d2dfe19580fe8a77154408b853b164a14d44ce898f206e2dde09486650cce19b44cb8963146a37024f6c12905720ad445c8b9f13da257a5b8c42500c12dbe15c82bf0dfd2db60e48146881f103c10e4b6b8e72054c651801096cb18ac21c4b5da1221f1485280d496af0c240f9834496ab18a4330865909860a6c34f4b51816e02425a7c38b192d2d0e27f84b50a52102259fc36506ce11cc21c4b3d8a56102256fc14d0d25251e1b28363096a251a56ec4d3018d20de08b8836946b15e43f94a29870a054c1b647598a4a1d624b2c1171451037e08b80de899b0d2c26644b3869235ca0f3c1e70965103619c840c90f3) (ReplayFast.packedGroup 6 0x1c9a0e0c87f21324294236824717b23452096c1d5164d04a665e815f1bb627da08bc69b0d61045668d90f68217074c3aa40659fda014e82684d320ad005602980150259014e0858129057e019200ac0150252042c31b82bf1172014c0e781c9068a094410f40158252042c31b801509920afc36482e31ac5014e09480150992042c15f8053033a07d40a3410b822e07040a581290382045400a810b03860ab415c82b50086045c45c81c91501070608a810b03823f620ebcb9f0c0d07060948115002a042c0e18639099210ec375811704be016c0e081d71f623cd407289310d4a223449641d7822a042c80f41c39fb2407c26990148383045c09481c104b2097c07c41c18252045c0e085350386073c0e480f9012e18b409488b90c2a087c14c85488387052c08b41c181fe36a459380fa83532dd429c8da9029506564fd846f2025045e096810b8252042c11781170c5a30dc14f8cde822f04a40858331032a1b845c68116832b08bc0e34117802a132409481170a12016c044410b825222e411b858702160ad415c8345035e04d2085c129046e02ba044d02f2072134c7f0405b8c7210e200ac195021604a402d8089057e00546dc8350832b04a402d8089057e065400a41a7882e18046da41958a061392085c10b0259050e24681a882170224094805b057203fc085812900b6005402882ef02330744130814a8217016c0cd805b021627b4303410b811204a402d82bf05720ad400a88b9029609442728147068a2f8c0fe81fb023104062ac84e4811304a402d82bf05720ad400a88b9022a153c295852d0a5e14a40d381010216010c0448be9063e2e5c0cb8251068a07240ca814312ae2e3c4608f330d823c920a1cfb5204a11d4808408980b60054295852d0a5e14a40d381010aa604a415f82b9056a0a8c45c8af7028607041a281cb0111070602d80150a5614b429781a7020204a457b810b008608fc1518115022e094c12a82951f5a400c798877d01ca24c4333892a8287045408b81c11e622de4460410b8252069c00a805b041e14ac296852f0202045408b810b052e070c0a18ffe8387066c02d410b80b60054295852d0a5e14a40d3810102520afc15c82b5054622e41a2810b0386072c0e4808915ed070e08a8117028607040ff88c11e61070608a81170c16255c800410b8a5e07bc0fd81fd02150406094823702520ae415a88b9022e010c0cc810105220d140f781fb03fa2304305895702da3cfa0d3c0150252016c15f80e8832f18cc130868a832b045449089811326254c2fb803b1e71022608a81171e62400409481bd03ae07cc0f881971f5a06540d38989011206a6131809a834f045408b900107c600dc7fe88e50b9602220cac931032a247a0cbc0e521d624c40cac5ef124d05961568d7d04d904b608a81171ffd016e02d812d022a045c7ff812900b6073c0e488b902ca0d141288c79042d05960b2823502510596094816502cf18dc6b14165825209b40748014825b04a40b282370251022608a81170671016e00a805b025222e4044819d01ea10b408a8117028e3ffa08cc129022a045c4608f391e62255c130870282170454295852d0c1623044ab8f38811304a4044830b064e016c0948115022e1414044825904b63cc457b8f011f5a03940e0890080b704a4044810b0616016a085c12901ea08bc11988b9068a06bc0ce40f584da1e7c074405b82520224326805b03390226156821f0c6e03a202dc32b0252045c186825900b6019427285530a560184460860d1e7e34cc4ab4065846e1e7a02dc1290a9e156c02d860d07e6181c312857d0aea44a431c80e880b7045c2ad8be300c234cc46089571e7d015e0b68b6c80ab0b1416340438c72086a00ac12900b6015407a805500b604a4190805b0086005409488b9057206541a2822f025a05bc14e88f5002a22e409482b9068a016c0218195045e04b40c0895d1292045c02e88db01b2243401280671df1015602d8043002a04a445c830902ce0d14117829100aa042c4b84055802a010c18488b90252016c0b38345052a265c38582530112248c117829311ea257402b8119058a0bc402a80650fc20ac20b3c23302cb066c0cb8b87043903d615a8233042d0196491810500860c2402d8057002a04a445c834504f208bc148895d00ca266c07a810b832a04062c3812e81eb248c4b880b90f51022618480f880cb045408c82d114ee456202dc05b022a3cd202dc0650086005409488b9022a02240e880f504a209841a282b512e2016c10882e30d921bf44ce8959203d016e094801500ca22e404480f504a20d140218141127a098412f81d100ae257414180f902520ad44b882c3022a0464491810505e204048ac87e100b60acc48686a105d21bf44ac899c8203374c0728db081eb022403280570086005409488b9022a04644b181011246041417b810b056a06541a2894904f203d43ed87d70faa1eb43d9913d02ca25741668497034e089c6e980c903cd059613c82f7022a045c14c829b052e23d44cb893d00f21c2c0b281670512000c2c788db07662652085c0890202248c02181d100ca00544b881291172045410f82170c6618dc37e899d18f20d1417082e3121a256405c8fdc8203019400a8129117204540808971043e085c31986370626267463c834505c20b8c48689591e0a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4445038a1d017202ec5168a31014b0afc272403b8e721412012c15322e204f2002c02306860434088800515a6024c23080251aea355c6ae8879105200ac63a84c91b060afc0254025821a04440118005012208fc049846100762b4c0128343014a37546f38def1b120d2c43c802b1052221c00a84c9085619bc0a9804b087a111c3468215041e1d2c32f40a58046044408680050126118456980a51b3600ac26484d300960afc6d540a5800a351c012810d0222008c048809300762b4c2ab8113021e157c02280c9117e26f44d889c70a0a029405383730e721d144e4800f005a00bc1ff81e109c2012c4e58b6f041e13b44e686bd059a07a2002c2e11a8636543a7849500460b846ee80c90c7235a40118343004a000c17080050aca044c0878569008a0ebc4e3402585c2008c1a18113021a04440128e131a26024411f801b0da2053400a479f89a600aa3c7c8ed1a7906662238be0804b0444086809315a6155c08985690abe13840cc804b0336345c339804f06e60f4c6b780251a8d1d5621e8a008ea7008c31c8c271b3d0ebe61383ae8e9f00ec011473782a60482394c62b086d1c9e1a486fd0275008e0118e2e8067111c019471f9b2a03246a143218e3e0c8470d471f82a6057c70446fd85e21e92015c34b0df90096089810d021e00ac4ec871f17520094555471f806a00e45ac470da14a103a37ec717085d0bde879877f09b10b56230837f0865083611290dc804708340118ad31cc508362b4856505aa008c569820d075a19cc17b82e08cf30bc45c9420d841a31a42ab855f09c908361018335065a012c1608c6900460b5456985650ad20eb4339802315a60b5417b832d066a080c02582c1196a1184151836f1002432c0868111041a024229fc2250cf110ce1a4858c85ab0b541bf82e1869204340888001100a14fc1b742d58046080c19d8113021a0cb4088809301220074230848d047e09bc1708d7f06920bc400087c9110a2014848866f06de1bf4346834105a90b86011810d0222024c56981130222007441584310866012c0cd8c2705c11bf66a982251ab51a0601f87a1027513c60a98b90866f17143e440238e1a008a16acd01071635da011c33706d212542b48565066e0da427883ad0692155c19d8113021a157c19f81110122024c13586810dfa161c2bf818b22b6008c17b84e10096066c1f9860905aa1c7a37ec2030df913c61018c6909e11c7e7288d111cb2383c72a815f034512562b28557021a044424a8092866f1c347218337021a0444048809308c208fc6cc8447085620a43e58c2f0546012c2ab855f09c11c6e1a590f70e2f00044144337821a044473383370e0308fc04846bd8226043c02280c913850cde6cd870d066e1c0472587172122088435e4717868e1c5a35ec55f0aca117c2ab833b212230bc11282a31c0e012c2c3813302e61a7c32e865f0d7a137a386c2030e191c5e17887c88e1b161437ed15f09e3155c278433784060cda359c0010d6500ee08681110e1900ae089810d0dfa1c5c38d802b13a200ec4f3471b8226043408789c1007626f238bc10d021e00a401b802714f51bf638b80270df91c5e089810f13d200ac4e442e19a2e0b847314701821a0444249809285ef1c0417b8e3e85c33a1c2b285570ad20da41c583f3076a0b82386c263012100162b2833b0226043c2b4833f022206441da8d13138e283c0028a9a8e030bdc728838b1a211bf6086810f155a00d454446e1985a000440246d18692398a364c2f10f3106662ab855f03322b1a360c2150ae9005600a8dea83b300540ec46b1802a2d3a355c01510c51a8e00a8b168d3700545464281802a0a02344c0151035192600a8a8e8c2700544224601802a21ca2c8c0150b2117de00a88148be7005485845ef802a1fc22f6c0151211171600a88168b1f00543a9458d802a21b22b8c0150e51068e00a81a289ab005426a43f1802a0fc22a4c0150d4514ee00a85ec8a4300545d04511802a2e9a287c0150e35141600a871689b3005485f44d1802a441a24bc01510ad115e00a90d2884b00543e34411802a15c2207c01517ad000600a800087f3005438f43eb802a2e921a8c3e306e10ce600a8c76818f005406342fb870a0bea190c16302be37d2185c01515b90b86089810d05c10bee00a84d085e3005439342e9802a275216ac2e905ee0cfc2b4915b069a15941d782d505e227946bb83e31cd50bde63e8d1d070a39aa178c569069a15941d78c7d0c2227945e985f719290ba62b4855707f20d342b283af022604347398d251af60e14170cb2b05c227ac01d89d685c3044c086874e85ab15a42ab83f9069a15941d78d791a4239bc759838507c62792169c4c90546012a164c57d16810b1e319821a858718b467642b1853a12ba058c4c101610a9e1bf85ac85370e2c2cb89a906dd0a6663d8022851b14b40c7428b8d3e1c5425f8436851305240f7814a850707340a381fd0c1109f646781df0dc109e630383ef0dfd096e38188030a66063a12ac4bb098210da129c4bb013508f62be823c849f0c2c04b80fa849b083c6c2422f88260f4c1ea850d0bc5089e7f78b0f20b508663f6883909b1085e2c1813083ef0d3c72441e78b1204c20f2c34f00c906be0d7817f82fe04c20f1c62d046e103a06cc2e501b1077e22b8b6483bb0a3c36841d98696) (ReplayFast.packedGroup 6 0x32f23a4c37906fa0e5c24881108ddf1bbc007472b83f60182068c26b01a21c7e6d4809a875b008400d842307591c662308d4f06a9120e24189a48e23122c06e46758cea3f4424590628ceb12242468fc68b4f074433a895e88cf0e0c2d384668baf0e3c0b1872b0bad03762b980dd08751c061be8d3902b51b462b9820f13b91b0612f814a8d7b07c44d0420984121342354c1fd052204321c8c2d906020e42339c0b901a513b625b837309d9167e1cd83788b3714ac1fb431186221bfa2ccc247108d15f61808274800b001416142db85b615a615e810c8acb0b5c463431d820e13f4398831c8abf07f42d189448abb12a41a791628aaf167c3ff43c7869e0f1a259c34f1f1112ae2cd8574880b12ac2594105820a101401b85250e311556331806b09ea22d44514473850a11ca29ac147029223240f380138612004a28ac453022113b620a83b489c30d243868d1489bb15dc57044c188621982259c2870d2d129e3868c2c89330e145b5449587da0442226c4291c9a1132127c24f01fd11ce03580ac88cb145421484a3121e202222dc4a70fd910b629584ff08a604440c48c3a8207032408140798126026c2608078842745bc2458213071110262978535031d0ffe8498b83010d0fce2da8a46875f05d40bc810c874f104c1d38362871310dc388843a870f18ac1a2c45906750d0e31a912e867f0e9400f433b867610da0f1c21f04361b3416c810c800b00140f1433b800a2cfa009c0050025042e002810a866b00144a3432d800a2d5a190c0051685077600281dc85ff00142cc42b3800a116a0dbc005036d0a4e002847284eb00145014213800a15720f4c00509b90626002846482b700148b54113800a10b2088c00508110436002834481bb00141be852b1a7210dc3638554819b098c6c340a786ae42f4212407f800a13fc22f84891a722cf41be4079852602da018c7490061012e2c28a7480470bc43e48d4c800b378401186d10aae157c17f84e5014e1594002849d065a0cd402582c1031e0a8c0ad404f8b020d92023c7710fbe0aca011c04703d20cd4011832d0096223c160404783d2155c2af888f09c9008e0f480230b1215d401181e90b1218dc31c80cd0426437a011c11103d2044c02780a7000a15942ab833b067e037424c810d0312011c03f8079004504362ab80050aca029c06e8499022207a4089804f0ad20cfc1be8c330daa07441fb40478aae00142b28499022207a4089804f06760cfc19682750312011c03fcc330642347468581551a19011e011810d0222011a03cc07900fe01f48954079804604340888a2f00f22c8206ec2ff0c7207a42ab855f08b2037217fc88f03d1029e05382ff2229029e05382ff8b0a07a2053c557066a157c1969131014d0b862d8841085a716cc20841e983d2390a10bc46f07d507a66f083471a8e13643bf80231b3235bc06480e501820b4c08141e18f361f720adcd6f1cfe008c1858e9a82af11c4015414381ca2472087c3850965040e0728d5509b1033602585570abe138a065c3470e2e3412054c46f0055029e16084e50095029671c80a880770dfc0454023800a36f2005c1b3042d002631b82bf043d001e15f82ac800b00140038d16800b00141bf8672800f001401183430226043c088803b000e0024005878f1361001e002833f00460d0c19d8003000e0624066803b0f1d001e01183430076000c002837f1a7a363447680cd0196384c1a483850a0a383c3a2875f04fe022c1dc843d005e001c038403b9bc2000c002810d022202945698091047e029c06580cd0076001c4778014819b044c0878111137e001c50340cb821a0444011809115a60d0c2ab833b0abe0cfc0c481910afa44a427186c1009500ee0528ad3014e04340888023012208fc00183430aae0cec089855f067e00ec06589cf031206442be912909c6012c10789d300ce3662065c0230aae044c2af80bb017204f43d282f1119a28ac46e403b8226044445d803b0019029e00280230aae044c086810f0abe0444004800b136226cc05d80b9137228ac4db40a5800a008c2ab8113021a043c2af8111014a00240ad800b02be055c4d889b3017602e44dc89b7057e138c0a18b6f1376149c17f871f0e0e0014081838507120e1c05387531b21029e06680cb0d5102960028557021a15a408880a7000e029438f82e101921c9c69581bd07e6212a052c005014e001c011833f06860cec00180a503120dfc0f0838503d10b8669680451aa507a6088810f021a281447587270a0a00d43af8d531ace01c421e808a83c3029c6a180451ad1029e011833f06860cec00180a50312044c087800506fe078445f80a71b2a350c17885050e9e1e943a2875f092a00bc1dc813d04fe08fc71f8043069e2c7a0f0c71f014f0d2437e810d02221c0409e40a5814a0014011855702260434087855f014e23144df89cf017202ec17889df13c61e9415f84e30c7207846ff838b070a38246138dfc83c3155c2af8023022604344e7810f137e02e44ef82bf0176278c2718111136a00141bf871f070a04f411f80950862278404580691b21029e002810d021e04440038a07143a1c7c39380351a5603246a940a5800a054c19f802306860cec001811b0312155c089810d021e157c0538007137e273c05c80bb13be02944f140a78046155c086810f0abe)) (q (ReplayFast.packedGroup 6 0x1a5453240598bb20164509885714c501662ec84f90ba60d7c2dc8109020e019c7c38fa71f3e3df402c811719a6318c15783be822f019c08481170d4e0abc645838f10e5045e6258c5d0c8a310202cc2ed0556016463182fd178d041e58482f905e62b6a05ec29f0179034e31e857480d307f48ad85d90ba6188c2dc829f0c7610f4330835f1096189c316862b05421a7c38a85590aa206441728069017b09d42be89110173052c0c54069887a07f427c81e500d202e40698a4914be13f405e84e314b9034e034843d09f202e4069806d059e0a1416881f7189e041c05e84e31949041e63f84a5071e0e141bd8f8c81a7296c1688c9e817301b416780b905a2041c6338c8d069e11447c480d31eed041e03682cf020e045c62382cb089e3e747bd80d3905e0abc3c480d2859710a42718c8e83ef01b42288f81105e11c43bd83c8822f101c08b40b980da041c05c886314aa29b408bc34f1b26458c2348f80817301b408387090aca0f9445184e3105a11441a783bd14a211945294069820e10f427c80691472290451b8a3d0e121594203834f1146229c39a882d08d2112a034c43d09f201a40fb80b9022e0b2c1df8bf5017a138c60a40b998162fcc6048313077e02e459b42cb822e15941df88a3105a138c228844f0bf20d3c21483131921045e6108bff0626256c1a78095022e3d6a0fbc069020e10f427c870703ee30245ff8c170a3e15720fbc7070dc601a42b283e51146464c41684e308a2113c0fb84b3077a147c22d41f7980e10a460241e5887a13e40fe887103ca256c43687070a3e07dc55d8ac31572282455b840705962c7422d41f78e0e07dc084806b05a22be42ae8aee85a301ac142866305a21b5c45180030fa2064c08d822c83ef1c1c21e84f91422283c50c8a0d080e0d3c33186a71cba1cc20f2c87103ca19b443685fd06260dd404a84df08d607dc50b8a19140a1a5450641f780fa01ac7ae846d1ec107965658ac914162b442aa8ab483230a7c31d81fd22b6174c21e86610c4e0a840c882eb036e064c0fb801c83230a7c31d81fd22b6174c21e86610c4e1a7c2a8884b0322256c0f242e585ca45920f2c63b03fa456c2e9843d0cc2189c14f871503220dec34f81e50c45016619681b900b107963da860d036a0cb20c8c29f0c7607f48ad85d3087a1984313869f0aa2156438a82a10c5618b442585d906be064437f8313064e025426f831b053e1a7c2ac855109be0a848b2844d08d601ac50b8a1103ca283a235cabb1582079455c431b889a01b4034831a889b3e1c7cd8f7d1eca02047b5431b947228fc0f28a36832315442ac81fd22b617642e9843d06be188c271819083ef07f403041918bd616e40c88003095a0c6c23981f708d6113427a41f788ee07dc28c86631156448223bc4f50dae306423b8c0089eb29bc52b847788520d3c82c4473895a0c6c27a847314e6306c2aa8c9088e707dc331889d114644fc3ba912108e611da27ac4ad08d633a2256c4eb09ea13cc65244778a3e29aa0fbc477147a28fc51b842903ee21e223bc109095a1504203912117f62fb45fe88b1085201f423b44ad8e0e13ec8b08519182911ae235912111621dd442a810908e612b42038bfe90ab29b44318a7114aa10a40fb84fa88d7146428f8cd4889b308464c8cdd0212113218dc31b1816298436b8cb086370c6c6048c9f14be30ac235847286370c6c6038a5d0daf11cc42a8662863714643529121115e22c48c987750dae198c18d8c0514722fbc03e80aa85f32bcc5808b090c8a2ba2176c2f905da0bcc61a42f998c60be46114879947228dc3228a4290e70b3c43941918322064c0db81d5029521ce14284a490e32afc57a8b0d142a1554575486d95f6286c5788ac5163615561a78554878f101c1e344b398322fd455f8a3d17f61a9c03484b289fb01b41df44fb8a3e12b227cc4f909f613d427b8af889f713e457984fd193513e627984f909f62c1a431ca5f080e2952256c70722c111ce25684728abb101c279855c8543131c150869e90af041c5278a6914b2292c20387070a3e13ec17991608c8b1c1c28f840722c111ae54982f908d518ee322863b0ae91136203834f00d6113209fc70705e604fc02a46bf8d7e233a427c63904be206c10d419987060662425c6290afe2b5a422c15510651f763148b5a885b172c24986310e261c4484e842d0fb920e6021881b8fe20ab240bc45916c920561a484108fe30b6436682890fe1202621d84391007121422ac45502211fc663c810c898318ac35f84c08fdb0b841f18c868fc70e0c38c8bca8fc315ec1bd8379074e1f7e2bd87708fbb12f410989a28fb713fc08847d98b0a11641b2449587de12523ebc73b00191f5620c8da08f8f088465447c18e721d9a099c573029204cc0a3801302611efe29484e48f7b07543fb830d0295129e1c184a68f7709245ae47b7870634521ffc24b07fd16361c1858c8f6b15848a2401f82fa007a3d9c045109e143a3d7c0e308c2026a3d6c4890f5310ec3d0c4370f1f0df469c852b09fe12f408843038b6a104213ac30304e9116e084845a83bb0b640ee47718a620cd2392c57b0a9a316c5598c73096a141c29883a702211c5e2c488bc87571c5c215401f828e0eac392801f083e25e201dc43d00751d4e20c81108423083c1088cc483f707ec02e474f848e) (ReplayFast.packedGroup 6 0x12447e4848f069217f42c0846107320e6c3908ee7053e08a432c865d0c5a088481f824921221f143b48acf1f1d08a631d85ff01620f341e78111090a0d2c1cc9067091e0d242fe82290a6214cc3ee906f09223f241cd8ee7053e0c8434787211d0239f428983470baa0b5c83586e51316267c4c689a709d6100c8a3844a86430d2c4cc89ad0d4a1b944d5906b0baa181214fc34b20ce0dfc34687ff1b820a7c0a4902f04961b72058c58106ce160431d8ab30bfe0d2c1b183950642200c77382b31f1e14cc24887dd1f9202c4837809f11ee23fc352888d11f919163c9873b0c7a003a31fc09f117518f61a58f131dce01147a6463b86960d2431d905a804f25bc4668027120d0ea61e683a90ef118ee1a383490c47019c82545ff896e12d4027834706960c5c23d904c8bfb41b4242906289ab13545f284e08bf306cc5be45d99dc216cc76f407d805601f43eb45d38cfe256a22fc50708bd16ee2d186f682df012444d816e8b4b250c18886ff0c120cac6a045a1888e0ba22c7c24b1ab2347c338416f82be16520b6c16d02de0432186c6d105590aee15d82ad04da0c34368457d8e22122c8b79103071115ce2d88f188acb2a942d98a988ac70d2c8264557856a155a2b0c1bb033915762b9895b16de087a2acc5370dfd083e10784c3033a07e4303455785be06722aac5b3050115060aa80148a7b1284144c573056a0a2214ac1c9056a043212ac2950ae605c4271814904aa1ab2294c15507ea147e5c28120814b0d1c3594011871e32f46f888330f4a1e74166874116d608ac00880a50fa507862b986dd0b2e08fc42f81e1043514761a38425092e433c3968121027a13f6110823f00850efe0aa8b9086bb0efc1ae8bb489f715cc88487f90e320dba27cc35508c21d5214dc1630535065e21881970232014227ac221172113ce21b843d0b1d138e6eb8171003510e62b984390afe15e410e82dd051511fe1a6847f011a0eb20f8c155049620ca010c10902cd006e010801b03e21e9a26fc46d102a209c63a44c38dd6130a13cc10d050607340a386a904f1130e4b0837c897f039423780868967122406e44ad8d9230f214ac25f02c10a2e31c84370086197414a867b0515105e20b821a852f0a4414b804280bf107c02f4031878606940188cfc894b15dc2b144a1875e051a222c587230d0a260ce81130439078e5cf915a82c30a242b9816103c511060a5853d06f90dae1f1836a82cf059c3c28251021904162f680c9088211141a584330756134428284290f021d1417b80c3005e0aa4082449d872e11ec1bd40fb903a03ec29c837c84030a741004481a07e11e6269904888ef052c40386d5065609c2239c23f15bd11ae1a5857088cb0554232883c88d30d2c309446588161e6222dc1cf0219045608a807488a306942f9444f9efe0894226c5872015108e32d8661097e370220bc7f1043d07ae1c5815f108607aa1f2c55b0a9e0aca1e4c53116bd0f1e68c839b024a1dc41bc4125824a31121dfc16302410eae1a486e0874f15e454241f7869207da1cec3490fd9065603b819486170d2c185437186962a5217ec2fd16f90c7618e87de85c30d2417040598b420162196c6270d050c762bd83a6849b0c0412641d78392075a16ec2dd0d7d02fe0a980be85ff0e7417f431b8d0e14cc34240178846005c57242fd8b121d7432a85e8817b02f413f42f986960eaa17ac14d19f90bce211805e85db064c0c6829102950bae29885330c190b961f1907885af14c4299860485a3105c2d542cf89020442165cc2f03b21f22150c34b03b20bd2142c1e9196909d623c87ea846b14bc3d5423184223314180826e845b15642b083d284531404294811083ef0f8c2da870d06e107962448374832316c448b40cd84c603342468051022d062e31f82611035045e31c868a820314a4080849c821308c411a810c820f134c4118bea81af1fec3cd87f5213204f409080d3847e1f1a05ec00b0abe261205cc475013e0e2c3b780d4815b18dc2d2409586921ac203dc3990fc101a636d85ba80cf16141c3406189e60f1a02cc29f00b207f48ad8067098e130c0fe915b0afe07f409a819300c20072033c29f1a6e1a7a02cc1fd22b60a7c2e9806700b2128406b4067853e29d42ab405983fa456c2ec85d30b72188c14f863b00d2034c330884b0c4e18b4315869f0e2a15642a882a105ca02f427c80591822300c51d8bf9181e2af438482d70db2042420388a70e6a147c28e8c130bfa303202cc1fd22b6176431185b900b201ec0338a6914ce293c5098a6314b2292c38386a70a3e101c18e406783fa456c2ec84f90ba60d7c31185eb0b72025416280ad1936322c6698b071996101c383851f00ce216c013806113f902b616282850db22274451913f0eea1f4405c8ccd1602322435380671f423e241c780ac817302e458482f30d4e147c37840b9858a0a1403383c9077e08ac23882af1f39025627c8adb18c6312c62e8c6118820b3c383851f0db2101c8c9845a80f713e40fe85fd0bfe0c4c4ad80b909be046c0838095189631746308b4718a62f1c03d87090eb1025616280950fa61f443c388a30db22d9c58380670ce502561628285045a08a40338205159901662ec85d306be17ac02c831312b6025426f844d020e019c5668b0715162b6c34a8b02820f299c5138a4b148a))) (q (q (ReplayFast.packedGroup 6 0xc843be402781b2009a007c00f03cd0ac60d982fc83cf0d241a5905b035700f465c40f18af60d8a007c03d001e02ee1cb84bd06c1003e0f381ab1a320dec00785810b120dfc1a59069098206f40a380ba801f079c0d581bd0312003c1bd839506fe00f468c82d7069641ac77382b1205e057c303870105660d6428480f101770bcc05d4359807a24e449f834b128217842e19068856700f40c683e501e10ac61a5803d1a323b9c1be81470296201c1f7814d047e02dc7c782b1207e14fc80a82b301e10ac60a5823f069644a4360826112b63f248368dc1013e0ac447d866711fd06ae01e81ab0527161455941ab837a079c007834b0526028c0a380870162062416b803d069641a48178ee702be24fc49c85c30b8e250449a81ab0b0a0d7a16bc34b20cd0a4e1b9860920d5079e2c281e7024b0e5409283d083f701e429c916e824b00f4242812506cd079e01e80ee80c7028c1bd400f801e062403183d1031202c416b861c80c7127466381e700c60dea0f3c39b03ce13b41e841e7893a331c1be8063890a1224401845c801f06241a5906b0696419c3078cc703ce02c430d8d1906f6018c773837f03f6053431e800e83f70d2c1fe41e7998e0d2c83388590c4a078c0fe81ff03ce227c80a877300bd062601e8cba81770d2c7739015205e054c02fc63d118900f61a58349078a0a4c82d81fb186607ec1a582930692416c1e28d1906960a4c773906700be18f401e80ba801f16542ed800e81770d2c14983ed078900f602f81fb052618f446c83c508260d6446b84a306b60dfc1a58f131dce3d341a4905b07720d1c0a6800f0e7a1d1c379802f09ee0df41ee8189007a237428d80bb09ae20ec416844a88270a4c1a581fb06920dec82d41fb86960d24149905b078a028c0fd841d083e33fc44f8403a0ce0ff6773863d07db0c4c46242d78b0a116416e41fb878a07ec1cc82d685270a4c1e883c485270f14043829305ae156c2a984e5102d0a4e1e28293102d0f9e774809f1f210f56777809f1f2d0f161a383d508260f121eac3e7068e0f161ea834b209a0f141e943e7868e0f541a4904b08360dda1eac0b107a90f5e2838514878b14042838434866b18ac21d431791f223fc2f888f0859f01140af868083f70b5c0fd834905260d2c40b905a83f70b5c1ac84b703f61214244845c83f70b5c1b9835906b631441bf80a3069607ec2e582cf1dce419c7e483350627058c0af90150a6a40ba0fdc2d706e60ee404380b106961d6c83381fb0b4a113a0fdc1e319ce07ea16bc82b0a0e02c41eb41fb869640548349067205e3c4c2b681a50c1e18445cd906b037a18220a0cf93034a3bea092c4b508a902d649786a51265028e092814d01620d1c23082d7062e4144787847b091612247e190550146027414e80b5064202143b3876b219e1e8c67e8d59201605c481540a381461cac09282d7062e0d1c2458fc31e1e3d240a0837303f6007477141fb868e011420188ba8283028c16b8347024a0c5c24490551e1e3d240439057016241440a08ae320a6188411486e5134e01143088ee318e6413a0a0c2d7091e1184058808705ae049418b848509120d1c2458fc302821b8c2dd860482830c5c1a39055029a163c81583790b760c843048311028225aa051c2d7068e049418b848920aa122c7e18f0f01620f547a4808720ae41447208e4507fa106477181fb008a22ec46880a3078a08a42f583ed11aa0f9c373852511ce0c4c46143e786920f9a114c34720aa021c82b8ae30451106618b839f091e1064367448f86f20c5a22ec111063b16143158a7f0a06205a16bc12505ae1614315833a85af116409242b1959e1f045de429f910a1db4567412586960d1c2b1834920b604941cc831d091d04961a3856306920d2c82d80b120ce0ac48368125096e0dcc1ca839b0b763b9c22782d708ba0acc7c78bb90e9214cc7e4860b053e027c61888fb11fe19a447942d78696419c15880b10692416c09285bb089e0d1c2b1839b072a0dcc25b837f010e144c16b81108a270d1c2b1834b20d2153c26085a501e1113e1a5906d016241a4043844f20dd13061a58f131dce053480a864519f90496092848f86960d241bc905a824b0d2c1a385630692416c2988124889f41ac57186110dca269a158c3470ac60d241a5905b091e0ac41cd8124866b189c28686590d1a165c42e8741177a3e3a158c34b1dce07ec31e82b0824b1614092833485630d241a5905b09260d2c7e48f8f056218fa218c1bf1e990b761ca8364859f123c167428b86960d2482d4087810e0d2428983470c4509361cc87d8810f0934289848909161b8c1a38461111e41547e183211e9219c4442876d09d6021a126c51300ce0d1c2898317091241542458fc30c521184634904f0b9a10c416e86c50546113c226824d0516197481d868d04922cd46a6424d868e41547e18221049a1fc40f8902a889f10c43148a7d09810b7628980b1068e414418b848b0912173482a8fc31e1e0b741a3862910d615d48058653034a09b481d8249089e22622e6c6290d8622345b2456d8ada06940aa85cc8a270d1c447856289d703947f640b1868e02c48c485628807027c7bf4321868e158c11f824b049240ac41c903a8453239c3729052816318ec2ff80b1079a0f3c088853106f20d2c31d85ff01620f341e78111090a) (ReplayFast.packedGroup 6 0x1ae7f98ff91f5609240358fef08ea1714219888506fe0e0c3378fed1ed2164c1b2853f0e9501ae0038ff91f5609240358fed0ae216cc4478ffa80d7001c33c8eff0c021aac1bf837b08c214840358f68825709ac5a44125800e0bc207ec3830d5503be07780f189b6077a077c111092a0e7c1bc40bb87ba05ba05ac7f1043502c6112879481473d3c839808787c64172031c247048a3f42030c061069e0e4a02fc70b0446370a01fc24f012500f629b85d2802f01dc07280f916a5004e03283c7044d003e2b8800780260d1c1a4805f2096005c01e8063001e415c003902b016a02c40518489090a122c82881470292047482a86fb039e414c13886e5066225fc13e803e801f0d1c1a4805f209604ac00b4007801e001c1a3805f00c640ec87082af1fd9018e1a3834900be412c00b80872056018c0134087802e18e400983470692017c825803d004e062c41c80b1010e028c82a86eb04a209648289057028e047414a81c920a6087408686e505c625fc01fc5c9135d004e1a3834900be412c00b80bb205600fc31c8027031620e404380a320aa1bac128825920ae051c08e829520a608743728013129d00fe1a3805f20760d1c02f803f20160d2482580bb2056005c7bf88ad047e257c0a480a306fa34e402ec59b066900fe01f83470692017c82580bb2056005c02e88bd04aa05c46eb840d096605240e7827080bb0d1c02f8f0f017640ac02b83492096005c77180b50146122408e8f4900ba011411440b5868e017c0dd403f868e017c05d902b00ae0d248258017001e122c388837b06fa440c45e80b507ba415c77190551e9203bc7878045007e232c3a881d110de17ec82940ef8f4e06b41bb40bb868e017c7f6834700be001c00790930f46432c05d903b185e0d248258063002e0abc06c90568177018c007834700be001c84987a50ec6005c500843d017617447f682211e1e43747bf40bb868e017c00b80630c720d24825838906f9018e007834700be0d24825801708c2122424590551f860ffc7f680e51e91001e1a3834900be412c00b80070912122c82a824b1f85001e11f83470692017c825801700c6415412582471f8640ec8888a01000e063c2048db880c708fc1a3805f002e18c43458063016a3f0c122903b1402001c0c7852d1b7102d600b83470692017c825842d0e26172c2588d39074614ac3ed4063868e0d2402f837b2095017e0d58017816a017c031855f002e02ea031c34b0692018c82d40bb86960d2482d83470ac6017c0518d190c7a0d2c01e834920b60d1c2b1805f014632ec8338d191dce053405a906b11c203c42c080bd0bca4054031819f06fe1bbc4c8405f816a0d1c2b1834b0692416c007803d01763b9c0778581017a32ec80a906702c624dc02f85e503da18f402e88c480bf0d2c05d8ee7007a0d2482d83470ac603bc65d9067016a02f480a81630766017a077c34b01763b9c05a83470ac60d2482d803d19760d2c83580ef068e158c00790670c3e0c4c0f9893681df0d1c2b1834b0692416c67f906701e2056a05dc0b5068e158c1a5834920b600f42cf8d190176227c5f185310ea502d61a3856306960d2482d803d052603bc1ee834b1e9a0d1c2b1834920b6003c01e8ee719760b5c05a902f059e3c4a05ac0fd06960d2482d800f03a202d431e88ca81fb0d2c773834920b60d1c2b180fd0626062416b40fd81de003c49b87d500bd03be1a5834920b60d1c2b1859f1dce3d34007837906fa331c61f80b1010e028c16b8943062614cc49b893b0d7a0c4446285cb006e0c6448a40b58146005c1bd409b8926026a01ac2af0415003e00781ab0169003e14580ef006a06f40a3800f069603f2077c0b501de02c41e840ef816a00f40f3836301de02d409281e78b0a02d2077c0b5007a0a4c05a80ef006a33fc007834b01e2419c773815b862624fa078c34b20ce1844834403581e206f40a580a306f60df469c80b5072e00d468c80ef001e17ac1a5859b17c60fdc7a68ec302b610d45dc81fb1e420c5c04f8f28806b003c2f58b75002e2f8c0ad81e70be2239c01a893283cf03bc4708035125103c6007834b01e203f6218902e81e302d405183d081df02d400785eb007a03c407780a30abe09fc07e8d1918660632077c0b5007a03bc05a800f0bd600f40f380fd07320e6c4a281ff08b202d41a5840281fb003c0788349205a06fc7a540f181e203f20f3c3670eba15ec43240fd837a051a078c0b5007a003c2f5855f03fa03f4078861e81fb02d401e800f0bd6157c3bc40b5801e06f41a381e70146051c81581bf1e91009e31c87a8801f0d1c0078f49068e003c829834920960d2c82681bd016a40ec01381e701461214244848b028e41541398fc301fa40ac12384eb1235079e1a381bb8692412c1a5904d028703748c34027868e0d2c8268349209606747f68027055e415c095c08701b303748814027868e3c3c1a4904b007a036469c87e9004d03661a38fed069641341a4904b09163f0c40e8142816b0d1c1a4904b0696413431c8575016a0ab4136819d0256155c06e84b30162021c10781ba816b0d1c1a4904b0696413431c857509660d1c15f9057056a3fb41a5904d0692412c31c857d1f860394047857501b213240c780b1090a09f42ae80b481b30d1c82a82a31fda03941a5904d124a0bbc306838908c2)) (q (ReplayFast.packedGroup 6 0x9047d580991fde0ec4024843d041e11842148b8b01d20c945d18ff703463fd2024c38f02a6150c0e2804917c209dc3fa846303b6210c02f85968133124c48589a3098e1a1a042c007013101ce7f180111da601ac7f68fe1084e01cc11b82c3019e08fc7d58f69088e04a43748ff31fde0e841d340739fc619947698fe100d63f64039823f04c63eac0428ff3071e2d143c68757108a1b7421f82cd050e1a5c3e7822a810b18cc57340739da63f64319806b058e08847b48447067a0622008cfed1da63f847fc80851fc63f841238ed300d600445738ff3014e2d12008c0111fb2161c123806b1bbe378c3148ffb03da3bfc7fa85b3000e091c03984e717b6103c22382c50556426405f8d60814f111c7b44085810a3fb2050c50d07a50216008825480e7001c1e180a68023001c0a980110dfa3582008c00702a601ac0088fab08e2092c6ac858f106a37c43d29099059a1db4413840f18aa2b3c0428d6b085e149c050844304561abc3e6401180ee3f8c0a9862d00e62b9c7f9838f0bce15d47fa81e10b661a443478ffb00220afc5e84079954216c45d18ff480e7001c0a9840f084a4264867813d01a61cda035c06b12f601ca035c0b91fe20f440038fed00e601e405c806b1fde3fc408b8171062a04cc7f98437070610f43594117800e01cc08b8ff91fc20356123850f05e219e484c87c921aa161c598407984e6001c7fc8ed31fda05cc03c8ff11fe602e431584f280f33b4c0358fef070a045c03c8fab0492035203ccff10c5605ec7f880b9086e10ec03c8d4b0a5e093a06ac47503be03520b9cff1022e3fe47f08ed300d63fbc7f68385017218ac21b843d02e605342a58d6082e73fe47f08117048e001c08b80731702088433c411780e600147f1407382e63fc403986311fb202e40358fef086e10f40cb8ff31ed2089408b81e78a8a0e0c7f0866b06a9065e58a8072822f0f447f64051831e280415681170a5a014437a8db882e73fc40398fe3017228040c781971fc210f47ec806b1fde0f447f68b1502e5065e1308197055901ce03982d6835704747fb40739ff2079c7ec806b1fde06ac7f98383017201ac7f78ff10c563da411287bb1f5610dc21e83550ff61d943e580730fce42420f9c1b50339079e0f38ff91fe202e47f18a01087a01ac7f783d11fda07cc12f8fab08ea173c1c18a351fe507ce7f888391fc5079e7fc8fd91fc2079c123800704523da20f3cfd91fc23fc405c8fe3140210f40358fef07a23fb40f981739fe605541c180d706a902e60358fef1fe2118414581ff03ce02e4246847d1f5605cc7f9827d1da605c438b83ad1fda02743b78bca84fb05cc7f9806b1fde3fc405c848d1f5607fc2308bb503bf077c400417383ce261c14540b983ce3fc4315858704fa079c2c3828b117a0d340f385871fe218ac0358fef1ff207fc14584611da627fc3fe8801217a432c44180b90cde1a340b98ff3144a07120b9c1730b5210841a040b99da63fe40ff828b00d63fbc7f1829304be07cc7d58f6901723fca0f3c1e70536012c7f6429b800e01ac7f781ab1fe611842c6420f8bae083c2bf8ff483cf079c16b420f8536287c1ae41e7841e05340f3420f85ba3f8c1678fd883cf083c16e8fe31fb23fe40f384611fb206ac7f982b31da601ac7f7838303fe0bbc5ae8faa85df3fc403581ab08fd083e16e8fe31fb206ac10742dd851611840d58ff300d63fbc1c18ff10526097c2e7843d00b604045d18ff508ce3bfa159c06b1fde3fc431582b2859f07fc29f8f6883ff07fc16782d784e63fb2167cfd903563fcc0358fef047e0a4c7f1828b08c22f2c3fe90cf0292053441e8f68841f079c0358fef1fe63fc41498fe307060a2c10784fb0c8d0ace1c1829b0bae0d742e7868d1fea088421e857f0cbd0a4e7f882ad0c7202d4145c2b31fda3f840d58ff305160a4c7f181ad1fb216241c38ff0835b05540d642b385263f8c14581ab1fe601ac7f78fe108c20e0c5e58b3306da20047ec814d2196320c5c04293851606ac7f98fe108c209547f8863900d63fbc59982931fd90a2e7f88fe105163f8c11f82c3000e3fc40d5823f1fc20a2c7f180431fe63f640aa84f4852716141a2428b848e09147fc848d1f5509fe852909906de333c09e427d868a3fb2139c0671fe109560028fd88453089433c421b8b323f8a107d1871fe101ae7f881ab00d63fb4088c3d10912121423d858508b20c7416e811083ff11147f841f1800e20da077c62b0f422132035cff1088a03bc7f181ab1fe2050c24584891ff23fcc31585750afe01ac7fa4049838a2f7c02440ef9fe23f640d581f11fe620e4013848508f607ec7d58fd916f615fc7fa81ff1da6083c2d885b31fee03bc7fd420f8b223bfa0ffc23f08c207fc39f81df8ed6077a0ffc16313ee3da20f8cff10c7206ac7f98fe103f63eac2ba81f109663fe20fdc6390af907c60aa863903e2092c6ac82210a3a1e343d287f90aea15fc21c8ff5087a2dca0f9ca351fc507b60d9889083cf08947b441df959e3da20ddc579230d06b64238f6883573fc4315858b031322242ba416f800e1bf20adc6310f5901ae3328fab0b1601ac21e815b1fde05bc7f682e907863bfa0b7cfab000e10f426886130ae243c47fb85b31ad6331c7fd8ff1097a18d40f4880882b710f423a872308663fc41c184591fd9) (q (ReplayFast.packedGroup 6 0x1a740b543458492083a1a0c12505c10cfe31a857c866b0adc25041a782fa2e541d28c730af2069c2d543318e1e0894328409b84d6026a191c1250f910c862e282250c8d088e112822284c3098400440b58c6e097c05a8896863b169c08e895f03a20dec2dd831b8986181a13cc25904a2074408e828904f10c6611f820e862f04943234283892a0a0a18ac47312bd08a6089819c8447088c11490cf2196190a189c1d1023a12ac30340b18162257a183c249017d0c0e325832285fb426485286f5027a04ec11f81bd064a21f4306421ba14a086a17bc489093a34e40f484b085e7049442442f1844a4242177d0bd04450bb6318912e800f001c25342df800e12b216ec00708c90b5e0038b9085a7001c22842cf800e0c0a104c00704110b3600387b28047001c01142c9800e0fca081c00702050b1600382f68587001c1694015800e0052063c007018d0aee0038a208567001c34d42ab800e27e214fc00713e90a6e00386488527001c53c428b800e184a143c007104909fe00385f284fb001c24f4277800e0fc2139c0070a9109a6003853a84bb001c2054255800e1442127c0070a1d090e00385048483001c26c4237800e1342115c007092d08a600384568447001c212421f800e104210dc007081d086600383f8841f001c5ed41ff800e43920c3c187001107e62599102810b057c04241e788da00aa0f0c45907a2205c18e87be83bf001c2784049800e125c3cd81530a3e01220edc5810ae907162b389610a4506b631685e68357132442641a3854606660cf819c81df122c0774187847e18dc15f821d044221120c2c19f213232fc0ce4165844217d2079c637225d01e688182bf05760592024c1530109004603c80f30092003c0088ffb154216cc7fb8ff50b0606cc0e8817b8c9a0e4409a407980f203ce435804881a316040bd40b183a203ca035c16122510126024800f002201ac2c2804b1ff202c47fd8aa10b663fdc7fa85e703a218b47f180d1047e03cc0bd8fef08da171426687c90d6a30ba0bdc1d1078e130c0a3813383ae0bb2079c523007a159a068c0790163223c0244079801e04cc0084049809200440078079162a34dc7fb8ff503a216cc3fb86f51ff501267fc80491fda02c47f7806b08da08fc0c2801101a23b4c0be807903550346035846d001e377c6f1838501aa2f843fe8801087e110c85e90f111060d4c217867109921b8c35785191ff608643ee83bb1fe902c67fc8049047e3f647f6806b01623cbc0688ed301e6004403c8ff7023a07443f982590a79034603c8ff700223bfc08e814d03a23f6400180310daa3fd40eb8283174600f42f3407980f2003a058c011001e31a47fd8aa1098616cc7fb8ff503a2148a024c06b1fda061c7f980491fde11b40bd40499fb23fb4068814d00d600440a581991fc602c47d58249009102c60358189013a3da422380b0833300440cbc1610fe506260488905012d061e007801118d204ce5508132830b3fcc0bdc1991ed103460a480108137172c249809b0a7203420b9c38b09c1045e238811682d71a1418d8677029504ce4af8ff6825311b426a4117853e05aa010d135004104263198261082d03ce7b48aa91fc5039e0be83a509b9035623689fe80e704240574001800e0002008c0110b0a29d403940a7800e1c72039c0d5002201cc0358fe11ff2029c7f1803b1fde0e6c66b80d5002201cc2c4806b1fc23fe40538fe300763fbc628843d048e228421582211042232484c87ee814f0014039cff91fc201cc7f182471fb2029c7fc8fe100e63f8c123806b1fb203540088c5b0e4a10f47f7846d1ed2089445040d59ff2039c06a403b8b122ce401d40e79fc200140678fe280771624369803b1a2903567f08ed31ff23f640a98f69043601ce00885850fe50096238824b159e2e0c6ac40119fc23fb4008802500e63da406a8fef00d6111c0738ff307062c42073c5870c4e01ac11e82c9030a1a7467182df01ce16b40fc837f021a1ccc5d98fab08c209a434340d5800e01ac000870e80e73fb47ec80731fde01ac31380d51fc63da41128447017e079c11f8ff311121a743438461176610ac1bf881f10ee16b206ac06b1ed2111c06a823f04c63eac3a1846f1fe6222434e827f104228ca06ac06b1ed2111c31382c7043e08842a28ff311121a74343868508c20c1c0848187167616b2039cfed00d601cc7f18f69044a111c5578aa90e1e3eac11f87650f72242a039c00700d6109c039823f04ba03542a08ff281ab271434e8579074a0e9c2d68187021101ce0038633058e088457383bf1fe500967f0802500e63f8c7fc80cf800e035205cc18519b62e3c19f40739fb201cc7f68ff91fc200947f1824700d63fbc23680b91ed102fe00386788173089422388a080e73fb47ec8ff91fc200940398fe2814f06b47f94073848e01ac024caa91ed1009612a80491fda3f8451a80251fe5012603580a71fd900960aa80490049017e3cc8cfc804b18b409e80851be21e943fc83570bce0092024c06b047e32a411088110a8a1e644ba8fee804b17047fa4011804a25ec00840259fda3f647f08ed302a601cc0088665162a3fcc0c6838f00921a4c5a28cbd0f1a021436e802504461e9420287f911160d4c8a585c101e501260038ed31fda2c547f9838f0c4e054c0358665084e377c11f82450486) (ReplayFast.packedGroup 6 0x121423d846102b60a6c11a80e5000208fc1ee824f10be05240a583790ed205340e7819b06fe167404187030d9607a41cf83e7019609242ca88d313dd07e60239037204e07e47ba42839e7a011c79a42519f62011c7dc42358536367410c4231840212ba107c2af041d07fe00882af03fd07b612381ec817b0d0c31a86db046202f20f6c58303d908c61188422817b18d411a403f836602f4005917d03fa259a00cc03f098a002c00c83b6845f06cc117898481b3011c00880d908c20e4c1ab900880ff122431c9115071201fa108c2d107ed049e1c48126817f092c31c8011017e0a6a0f2c24b03e101fe2588631091210dc27f807e82cf094412c8167021a0b8c10840f18aca003a010c02101e20a0a0e6c639082e056c0f241a9821a073425041279402049c1ba40ff835214e409680fe8637092414d405da2de122c69c827900b90c5618a811c82f7160c0d981d102f6257a11ad09d2222237c11a86c4861b0abc0084303854621ea17fc74504850bde013883908c20aee11f829a80c3101c0304289864e0a2214ac1cf0529059e89a8166851f10541e4427f8c4e411a118c28f046109e64f9837b023a0d1c00c803e840f257c261831e83f309241a541eb83a204744af85a3063505de0e8895f02b6130c291817683cb09e42ba41a1891634e402e916e830f049416740e781ce069a04fc23f03e1003604f800c827f1ce4121413d844a111c19e41219dda16c4775411588da11bc7e24047808e0042037c385000210cc3fd84611a9e177a023c04706c2011c790806f1e8608941be832481eb055406fc16f1ab101fe17f81e480f307e403c404798d201fc023811501ea093c06f81850242054c1b740f5808e01fc6348115049e037c09f909902a604f411f8009208203d40f59046822b04541278125030a42643cc812102a620f47c58f91085a1f947af41219dd20b747644115824a1e6409f81530242049411085d1022904fe77481871db9032e230848907aa020a03fc27f008e08dc12790cb213201fc63480df030a04fc0d082fd02aa3e447e58225048a032c10341a19f9e1f94839413f85ee04fa0c2c24f213206140aa8d6105ba3e5a0c2cf91069e41d2065c2a3030901fe12790990c6a0c0c06581a100fe3f1c3f2905c8343093c84c830d05761f940d040cb8606032c17b833f20c20a7c82e40cb849e426419f906301964172181c63506060e547e387ad06190e562c5839308c215344099102861b3d7c1a78fd0860708dc3b0807704263e2c1128f1121ba10f421b837d0ce90bde898848d06061c4a13fc06f024a31a408a406f80de011a0c2c24f030a09fa03fc2f700fd04565d18114817f11843d4406f8ba2002415f824f213201ba03fc4b10912271403f843681570c34136404781563d3402380ab18d2419c0aa80bf20da061c81f824f01be0dbe17e813e817f31a48338155049e061c84c8d61207d02ae02380ab017e0d867a781871e860b7479040bf817e0c9658a8f54833315e489440bf9ae235b45d18f5108da079c1f5843305f20a2c26784cb080212a41f440ab808e02fc63485ef105217143e4824f0156037c07a813f05fa05540258199064a08fc84881a1844a3e420ccd04f08c2193c215413fa0e60b747ca40f5a08241140aa82fc81bf093c3a683e3037e037c14f81f107d6010407a8fca815717143cc86a117460454055907520f6055467e8f1a8157093c0e08e85015504563cc904320820554081ccfd1e1503d611f87ae8157171444287c90f4a11b40f384cf015502fe2e280be81d70a2c7a94047911e011a065c1551ac102fe3d28637057e002410e806f847e0884849827f037a0662023c04700de3c3c092879920a233f40aa8c69209d01be0238f0f008e412c09287c9019640ec7bf82430ebe0324112806f057602fc6a2809d1f8608fc4859054819703cc0c3904e8187066413f40ab848e2b546b090d51a8a19c40a7813e808f02ac0238f13207e3e3c16e8c6906dd011e055820304861d147898f8f019221d48348047018502ae06580eb046e43c40558d051df503ae1b080cb046e43c487b8447110244a2065c23721e2090c3af81250f92032c0558efb1e16111c11281148157090c3af80ab0c022e8c7c9820d2085032e0658361072d032e121875f0156180426480c31f26437411080ac81870afc69840ab824a1e642238ba31f2633f40aa8c691f21011e1ca80471dee090c3af84c9058a0a8c07a822104fe43740d2844717463d62023c4c90d42032c78982370f02090c3af84c90206032416280c3054603ac07a822103be09fc16b90dd00de06840a88449008e02aa1cbcc691e290e5677d8637057e002407a823f044209fc42281a5114a15d21c9c2450535057e022838b02be0e465e78242870f09140f84123888e0894091437d848e02fa1bbd109104e0dce5948be51a290dbe112827f034a2e8c842436d88ea0d5a1b1c5b10b210d7e0cf835e86c305540ec82d70f4a088409e823f0f090d7e110827e86bb091c0f8435b82a60d660b785ae86af092c14d43538332047a07bc6150dda03da076c46d01d90d3e123834b844a02fa10dc21b0f150d2619981f5058206720b5c62702d505160c98144868f074409686d5173e075c2ac8ce482ef07440bb895f100e09c419383010ac1034618e80d112bd0b0e09282c282d7))))) (q (q (q (ReplayFast.packedGroup 6 0x23a4223870f044a319210cd0530b62084e2bf905083f7111c7b741eb82fa07364af811d03a208fc0a681d901b105f60be83c70b0a05f600b903f02fa07340f5902f03f6405400b81ff94ea033c83641fb802e07ac817804720de028453a906c83d7005c45e81a32029073600b81cd205e07ac0fd8587202907ee00b804720de16cc2bf906883d7005c0e68293205d073600b903f02fa005c0d181772029068e4af811d03a208fc0a6812501b105f600b906b209a0a042da85b120de2e8c834417783a2375a073c4710469023600b854d074a31cc25c8b4902fa2e540468298803b039c4af81d102ee130c3038b8f04f2023400e4177840e0a3c13c415b857a074419a414392be0474672808d10ce0a3c00e412783a204b425082b703e5044677685b51de103ee80e9017200e1d3c76a40f5824a1e644c840cb81963ffa077d0350b6a40e205fc56706222c2a055d0431e1641041b1900680330dec4f98d390031028615781f880ff02842f14079a0fe061c841405d9e3a16cc78b40518b664142013c28b2085005e2228017049a009a024c25d059d009e088801680432b8c14686fa802f005c01380211e6a01240ad901c809301240e68fff03f602fc7d8404983f63ec402482f70021008600b802700a2008451a81fb039a3cf47948f4f01ea056c7aa402180a2005c1418021004d0146013801700a2017403c80ab0c7244bc03f80dda1060b0c83d40ab8c72056c81b9075013f090c09290cf0f4a14a203cc05d002e009c028809f00f218e489781fb0022037407780ab0aaa3f32077c01101ba18e489782c3206503760fd8fd3015640e204fc05d002e009c028807903f6004404f90311f9602ae00083570ff6118406e409f83f6027c05581550a3a16cc06f81ad1f9902ae31c86030b6627c42ba409f9fa640e407a907680f307ec7e180bf2055017600b8027039a0146010804983f601e2010d1290d8e0082013c01703f6005c008802720363cd47d882f71ffe012480e8489013e0142024cfb105ee07947ff40278022005c013804900ba3d4c7a48f55050612247ab80dd0b6a0bba02ec05d00220da40558fcf1fa219d41288fb900a2037411f8ad8815700043fd80ab01ba122483f903706b606fc14f8eef043215ac83a40dd8c72049a055c04702b640da02ec15b20a9012601380491ea63d24141814f1ead0126013801700ba18e403c80ab01ba3f3c7dc8a9f037e1474024827702aa3b3c1ee8c731f950376092800f0f4a0b3c2b29035225e092c1fa9072815742047e981e5207101768298fc32056011c07d9056804f005c1b4818b004e01747aa82f70ce9017600b80270c72105c5ea823f08c201747a982b300463d5a02ec017004e18e420b8bd5047e118414d8fcf05663f4c011d103057e02aa00bc0ef0046005c7dd9007204e3d0c008805d02b6411a02ec1250f4a0d5c1258d5908c20fd40a990410a9a3b7200bc0170046056c8238f430022037419f805c81bb3eec06e866512be07440bb84c323121fda06ed10301ba1184428829a8047008c008814305063cf47ab82af01de0aac7944143802e00440118f3502860cfc0d14143802e008c79a814303473d5c15781a282873ca488184b31eaa092408e814d0a7e3c82011c023028603bc7d84143804600440a182af01de07aa0fcc32321a907ae09287c90416073e1128f5e8347257c0e8811d02b608fc148814d185e1f0c867811f033e0674366827100bb122c1bd81eb00b9050e01180170346050c19f82508347257c08e823f029a14fc0a1833f1ebd050e0778fd281b31e643e4811f034630ba05ec5b30455008e00b8011017a008c7ff80d9039e407a06cc017017a00440118fff02b60362011c143203e0abc09280230f92407461784890c6208fc2204143a206037425984610636407205ec0110286073c023815b017a420a0a1c01102b607e414d8461028507e60928799047e092481b8149029a20f47cb4023855e008a0e7c2af055506861128034829f16d430140ff844a006e15782f2802f005c00d80ff002e006c0a78f3d1eae3d4c2da815b03fe3d520a7c14f002e006c0e781a1206a056c83f81e9848e004415781ab824a1cba0d0c15b03560b240d0806283573ee481b8011055e06ac13941cfa07242040ad835d2105053e00b801b029e066e7ab81871ea5053e0a78187206a0c34155414fa0720e1c84040ffa04e41248228f43037e056c823827701f60f748b78fba81f7092c1644055829e0152065c2251ee9005e00d80172036401c80f85b502b6407400882af00463ec48b780ff0632444205ec1250f920c1c6a68225055e3e6200bc01b002e020e82481872089005e0088017010602f42458d390e0a45bc2cd837f086a09f452640bd953e088c7af408381de3f0a00bc15b002e3d5c7a98f550b6a0abc1a2401782b6050c09280e500ee03ec2308ae3046a0a6c1ee823f04920de40a4814b20fe420c2af81cf03360abc00b82691699006e00d8283010609440ad80bd2036401c80e835d1ffd02f631a815b04261c44023902b206a3c248188363017a40ca041c15b050604943d281f9200e3ffc40c901a803718d40ad87a90afa11840418f291e863cd47aa824904623c8412a853f1d86053400d8146810718d42be801101063f3c7dd8fb11ebe088c2d88ba31f99020e31a85750f52) (ReplayFast.packedGroup 6 0x7348228b15023a05344af81d1038a3c2c0189042834f058c0c3807b2075058e04981870346069c82081cd02c60e3c0998f0a839b004c76e41a7809240ec009904501a207444af811d04ce0d2436a41a3830e024c8244187834e061c00b81cd034641aa0c3c093034e061c00b906f06623e620d3c1cf002e024c82681a720ae414c4af8011047e0abc16541a7839e024c10985b5034d084e0198f88839b0cc40e68f9483eb058c09941cf80f6084c04981cf006607d42c082191f2907d60fa9078839f00cc0e7800e81eb069407a42138126084a10cca7501a1084e2dc80f103eb012c068413d892a1d22099c0450721024e09e903d027a223c6348017207e004c5d180930266009a049cba30026009c59281d1023a201c36a84770fee05340fa819d0d76024c803800105ae20a4110821281270dec04989a28427118438a8b2d0855009e013904482ef41142349042827b04f48078f6f111e005c80a8177201504f64478213002608647908c69002e3b0c7a48f4d027a3d3a10cc213062e31a400982251d92093c39d82251efe3e444a58efa842700cc7c5413f9dca417409f894a826718bc37a81d1023a0c4c099400d8e760032107d06b0b6241a2104c46d10c1081e19b8c2e83f7096408641f3a0de16d483540819efe02047af41a183421e0c87941eb88f207860f3904683532d2483341a784463dfa035c637057e15d4035810903233314329821c830b0004274417d888e1a220bcc017201d05de13e870e818b405480f80111ede00d615784d304fa076411b88290f921e045f580c500da00d20b8c0ed201d024e262809282ab0ad40f940eda03605548c480ec82ab0d0480c414388ea0e72076d01b202a050c076815515fa0a020a1d0150286401c15085b1174640620b5c7911edd05560aa901a82bb10f402740ed8012057411f801101da11bc40680e51e6903b6004823f02d603b41318fb081db3cd47ff80ed203905ae15f88971f610556805804b02a905761f18f3482ab405480e846d02363cd20a1cafd001d048e02d83d9031d046e1f183ea8183032406040bb855e02ea073c26b02d502a626980a881570f8c6cb408da01e401c80b8fff0156402c046901507063dbc2238b10811b405c046900a8157401c055901f0b0a44a2055c0ab200e039c80a834d0b66202c88a8113a03a11b43cf801081cf223c1a6901f0b66202c88a81e0819b20a41b940cb89a6079a05cc38b017102ee26982c4817302ec61640ab85263ffa04ec3e3075502361c1808c81370e2c219408d848610cc85e84f880ff18e424680cd0875014e30c807f094900ce11283168027004400980198b0a0f1a009c17d002640ec00c8033204e3c2c35188291a6e410c355837f06f6118463a9049008e21ac80340338032004c04d8fbb0066401c0b884e31e86052404e80e5047e0822019c01320763c2c00c8001067221a43cc8d372086069c0d283c319fa41040c8814d023a411200cc17d002640ec00b8019200e1a8c414886b003b120400e4019802605f481d80170032409c02384810d4620a400ecd051ef1006608d8013207605f48238f43001e006482485b5208a081c00e83dd01ce3eea00cc08d02363c2c8af8ba313de02ac0d283c3208a257c08e87bd029a05e40ba8cc104e218941bf814306f5004e0198a750032004c019817d00a6044c12380cb0a9a02e4230915f0a2e407a065c033002600640be80530226032c0aa80a1203d044e0be808106d23a4c74a81231e3609f441487fb1f2e111c682838d05d210ac26784cb077a09d2065c0130d4205f400c80cb00a600cc0aa811282b31a647a94155848e05f41be81d904421e941974113848e380470190171e6a07c400a81f902aa20fc0ae815905520a948ac4053808e06142a6846100a6091c8418f1b020e3e5a065c2930025014e28b8aa91f3100660198a75002605f400b9055048e032c80580b9022621ac0299057055e145c2da85b316261184829905100323f0a089c01300664154123915f041e415a065c247008e415c157851721aa11843e2854d21320fd482740138066004c089817d01963ffc0078f0922be40e42d9903303f62a9c7ba40cb8066004c0be8113010205dc04d81ea8027003c0198013035205f48af90391696046c06584ee835300cc53a817d023600cc8af81a9003a084c328870f1545084e8af811b003a089455141cf8b6a3e620d4c081153e073c18a4013806605f48158f490026026c8988fc306e2415a009c03302fa457c08d801706d2004c82b82af0351041e22382af020d07ee0e38f750442111c86e41eb802e22f480e915f0386407c1578273003a406a0d4d057205641545898fc304e6007482941779f7222f47d84123a03a02e483a4113a05622f4805403382fa00cc0078113024605f44b4858702ab3c0c0fd8600824705f4019800f089a044e08980470af215fc02e827d024a1c3c09188a9024f16cc83b41238f32055467e8f928227011c82b85b3042500ce0be800f0066044c2c38ffe822740ac78489f1034a0f0c0918f74806705f42bc803303d60864040817701361adc241812d0d3e06a41998587023a074400e815b024e067431282e702260fec0a1878f0cb905de0bb8fb0843305dc80541eb8066161c80d85b112d100ce0f5817d043215fc11585b10ae600cc7ca422b9e2e)) (q (ReplayFast.packedGroup 6 0x1940f390548163414c0fb905680f3007405a801d057e225c08a811b20a5017e055807900be007401e80d9003a042405840bd800220141b5906a81633d34051c2bf112e3f2483580d520d9017e03c805f003a02d40d68087800241bc05e906880bf01e4055805f1e9a007408480d9057e03cc44b80871f91017e03c805e810f056423a9089210e061c7794079803a021c03c803d803e257c08e810903a202d412c83af056a155c0ce821d036a1fdc4ad803d0aa6078c672407981560074084888f01e216040278078810f007408480ab06d20074043815b09360044051815b016a07442e287990162309c4af811d042a05341a940b18bde20a44028eef02c62ed463a908c8147056c05a809b014615ec61380b10a8e04a2051cf4f1d863d5c794838b0f2d026e23681d1164a079c1f584d307ba3f4c67280e5171e0332043c087111e01e2043c0ab010e15ec02740878156026c0518f55003a3bbc1b4815908c2058c5cb80e301ce3c7c84580870599039e0738f1a82c711bc7e840a38156028c0248f4f02e63b0a051c46d02b1026e00e82bf112e026c1b48fd108de085c2f680c501460e2c762409b88da0564761809b1e9d056608d843303423bb2066c9db165d02ae05580cd1e9504ce084801c819b02ac0668f4901a30074084807b01a202d400e40cd8156066c035801c815704cc82d80cd003a046409980cd015600740ac815b84be257a0acc22720c6055c7e34133819a02ac00e811903a204744af86c1002208fc12c84c30c0e1aa415a819d036a0c742dd807b06f6118414d8fc28257419400781038b6a418206cc1f3001d033605580f1035a0072040c25f010102d689a81d1057e047411480ac8157223c00e904d016a3f0c1309055001211c4019c2bb002100c6056835f0339007600e9007003a3cd40198031003a02ac06c80ed03a2051c5ca814d1daa3c0c1c28132815702ac0668031003a040c31a827d202e047e3fd88050fc5040e00e900a819b31a406640d9803a02ac80540cd815600c400e900b174609f440280ed202a214c80b87b7203900ce018801d006502ce80f85b3203102ae018801d111e00ce80f85c50f9200c400e80ed12be004411f8a86803b00747a180332312073a019c01d1e8600c406c801d006601242358f4c80933d5c2da8f52806700747a68ba302b211aa013c8830546082200ec01d2312040a00ec0ab006600c40138049002240fc81d8001105217143cc811d03a2053408f819f033a056c00e40ab806600c4013804900220da4471903b019a2d2411f824f0ed217bc40280ab025602ca066c3ab07064102055d045207e02ac823403382c600cc0188027037600043fd81770c56068c0669072834700044028c4d06423e420bbd0530236118411b8761001e16d482b8f0f0c6a004421b843d041a3dfa019c03101b2040c01885c50002191c40282251a6e00cc7c74103839e410c0e780310b8a1e641709045023a053408140cd87061c64219405f841e003a019c1a31f2d009e01980271e85013e00080cc804f017c8c48027006600c408e814d0b8a1e6408f9043034a3c2a013c05f00660124018836911c6009c02781c50bed013e1d583eb06fe1184027845307520a1202fc03100be00cc008888f1a6e12040f0903e80bf05dc019811d029a40fc8218f0b03b2017a0bbc033006205dc2c0903f208a046c007846d034e07120bbc03302ee40fa0b1c0d9006100ce03380331e9a00cc0f580111dee058c4af823f050e223c7ab41eb806600c40088ef71ea60d040b1cf511e42058c5d18f5682bb34dc7cb409d823a41a417a8f12806700c406c8031039e090c3af8033002241ac7898f8f013a0324112837f02ba01d2019c0310096160400080cd00663e5a0e7c03101b200cc7ca828b1f25071682285b52091033640280cc834f44c482341a1871641ca0a0c11b2101035623a811a816740fc25f8fba8093004405980491e8502ce0248031034202cc3158edd00de40ea059c5ef100a40fc76e903b0282035482290470c2e3eec0598b1520810686033903f111e012c0f541419dba025481d40e7871607d204ac3e30f1501260248031012a257c11f8011055e081a04ac0310092171404a8831043d025607f8049806201240d08f231d9617143cc8095023a257c0e8814d1dfa04cc67e838b1f463e8469b81c4812b09f44028fa507c6046c04a878b08c23e847c483d11f3a02ac10b8fa701ce3d9a024c04900663c82024c0310092036608e895f03a2053411f85c501b101260d08031009217143e48141047e30bc15181cf0c5e34dc0d341418b8a1e640a4814d023e2e8c0a041a7843e083c090888f034d073e10f8629111e331436d820f0242069e037880e8343089401885c50c8d012601881a10091068e0558f94834317143e485ef100a06847ca80ab010209ac7cb41a185e208fc040418787c60252040c14b0312080405b855109761c7a024c0310092020400840c5823641fa040c2370ed617143e487990bde20140198643040a12fc7638f63111e0f8c3c58f5a8093004401885c50f92082c112888f010100c60248031201d024e6618052809300c480380170062024c06240318062012481e416389a60abc0d0404980623e2c02480ff81fe0042024c03101264192018c031030e3d0a018c1630346069c0c380930092) (ReplayFast.packedGroup 6 0x160c04c4085810a08da04cc10d036e05fa047c23708661d842308075819228040c7843d099201d40b282c4811b03241b3836516aa0ee41bf8ce7163242bc08285bf1609021e116845e810b1d8486e406f801604d40a6822100dd014602890568103410c2d9904880df093c11b9099219604ec181820a80d73bbc83a815f1e35018e093907080c3018c13f824b1f75017e2b385370a4500f684185b320f500ce82f85b320c9008e663813d097a341a00ec4a900c100260049015000e3ffc011801d201d009e2238184803b00746348ba3111e405c80c900b004e004c76a89651edd009e15f8011015e08847b78f03088e1dda00ec027003a401c0098ed50066407469b862714ea2c540598893010a08fc12280991f6100760d6801c804f01ec2c285750c5a012c00c816f01f5008e0049015000e3ffc003803d06d2008c0468199200d008e314805f203a01ac8058023048e07043db87c51042200401390d480d7091c3148585184e405c0e087c510424354151820906ee221202fc0ed00961bd4805824f05fa017c0a69017195a0b54196403d807a044c80f403d807a402c02f8b15202d017e00087fb070605aa01ec00706d200f40468c270c5a401a01ec04b203e407423682470a2e004200fc18500210076059800e8013019c00b900f2016002400e9019003e0e0c011cc69202d007e3558f02803b18d40114009801202cc00e4009a016002431885750b72000408f890280134074004801f006707a480f401f803e401a011d12f202e0086000811e803f001c00b82030c720074046912f01650076140900a80133ffc003c009003a001c084801e800f001c00b8171003a046402f4009800e0074004813300423cdc00b80231e6500860048007202a00840038178804304cc0048007003a03b4010805f2019008600380ed0266002400e80210046056c7d9402380be03b2010c00701da04cc00e805f000e04cc004902308ea3f6c219829b070a0e0c11f8ed716924082004c01d0212001c80e842700d6001c00e800902b63ec2004c0070012070c0ab401f800e3cd40039015000e4074019801d004615ec894801f0042001c04089fb1f521e7c7db403380d60074011857b225200840038077032a126c00881c301d203945928b68804701ac011803d0039008e00e800700d6008c7d8825f01c205240a58193053a0622011c06b003a00f4004802100ee126c003819500d6007400881c301d203945b480f906520cac12c80328043034403540078266001c010801d0046017c0cd4023816a008a02fc0b500bd00ce0ea8144804300740108119003a001c010803300bf213c31c801703a201bc080805f140101be00b818f05d6048a02fc389013500ce00e80b500430074084801d000e0084019884f1f9d00ce00e800700be0084047802300662e5c23083510ffa433c0434033953e17da010c007003a062c003801707b600cc02f801d011e004401180c508c228040c784c90042039406382a304da1954841907f07c62d8c3538b608067017c00e80070c7200cc008847500020a6c08d806f023e08fc7768b4920e500ce02f8475006602c4003801d0066008400b809d07b6017c31c808f002203940ed82e520f241f43728b62806700cc02f409d80be001c0a1806720a5026e27f84e50a5a0c7a02fc01d000e017c05a80170136419431c801703a215d40518f11013a417c897813f028e05840ba828903f5028e14b86f8813b16cc301409b803a001c02f80b50c72005c832904b03b60b0c82f40878c72097c35c80f7052a0ab2011d1350045017e043805f000d021e00e8007002e021c1309062810f44d4332802384b6008a02fc0170255001e04d8f4d003a026c003805f023241b202fc09b013a017c0f985f680bf001c04d801d04c241b2003c09b003a001c02f815b1f91017e051809d08ea001c04d805f03a2021c1f5843307ba0e0c2b390668147007405a8007813a007402f809b0152028c0f98fc920d6097c1f1821b000e06a477340a3803a026c04e8665014502a604d80bd013900ce23a8032813b007404d809d021241b204ec0090cca026c02f801d01b2416c0e8895f100e0964261833903ae1e64086815501390026004801c8137033404d801d01863d5c0548f2902123d5400e815b009202aa054c0cd0136030c7ab80a90021030e04d801d018609847aa40c38cca030a066c01d013603540668f2881ab026c02f801d1e9604247aa847100123d5c06a81d1023a257c4038011029a09642618c7503ae207c08690cf056a0d4a06ac04902fa3c82004c1090c6e002415f80b5032244a204dc13301aa026c02f801d0186420c0718fd102b6053c83f40e3a1060da403b846f093607dc83f8b25002203a463840c3803a02d406140d58136007403580b501aa04640ad8fd102320744831814b00220964261830b03ae0a8c03940d5816a0464841409b8cca007406a836901c602d40ad849b0135038e06a866501860044236879f0281030e00e863700120afc10e816704420724061409b8136004206ac01d00d607440ad801101aa3f1c05a81d10cca052c261880704b2075c08682b500e50356238897d053501ae035801c819b097c0cb406b80d6003c0d6856480f3040c8324033803a00cc004405f80be413402f8f49026601e2055c4df002101e6055805f00f2))) (q (q (ReplayFast.packedGroup 6 0x7c00e80050166054c16b80150442089411f8ca90101007e2b281d1000e015c4c3895f100e1ef411f810d0362067415182b50356020200ed0390b6640ca00cc385021e0e4401c8726802700c400980a3003a007c2d980310c5a004c0209039000a002400c85ef013e20a40318c270af206ec028906f088e013c594869d0079007e009801f20d200c4051801920fa004404e818503ce111c01e804b00a1007e009804120660014004801d0c72027c4548574803b004c0188081003a010481c907d000a0024051822505a6017200ec031002601042d99033000a002407f80a2803300c40098033003a16cc775801f0032014200fc031002616cc00b90690146111c00f401d8062004c0198017008241bc81c907d010a014478e83c30b42028a00dc639225d004e009804d002200c4778801b1dba028469b8eee8037004c026801b001218b4897809f1dd1004e02a862b035a007402a8013225e410403380212075007602d801d0036004400482af01fe04943e490d502b90156009805b003a06b400d8011001234dc02a80a101fe3e5a02ad03f0196411a009c01d035a004c00d8009207a03fc7c5401d80b6006c00e80110bd600242dc80310b6e020c74c8e9d024a1e9469b908306fa07e46b082a900a9016e02080312072006c0048041035a409c07f8f748037010401880050366160c0e380ef0f62088402d864d021608cc03780110036409a037c041006240e202dc005009a071c16c858303661ec404c82b90546088402082f3204d013676c80418062001c02081b30b062eec0bd80968083001c018856503a2375c4c3811d0f7a257c0b6823f0362067415182b50356176200ec0310152071400380ef0092159404b8009003a16d40df806f049e07c41ac90770e9a08fc0a68577009a2a7c02d807907c6046c3d7804080b715341d28c7309220842026c1e5222a420a00ec0ab006202a40e2800701de0124004801d153e00440188565016207cc00b863900f2027c057401d9d1a3a3c00480ab006202a40e285650b72001c0778049012e01dc00880b10486093c12081f30e8a1d7c852877f002e18e403f8079013e010c83f8f1920e6054404780c900ea15dc1bf8461090e0fac1f083df016a414c1c0804d087a007402d802f099209ea026c0c904861d7c17480710782013205ac3a906760f5c3bc40b18062420404b8185087a111c8298c5b0c5a027c83940af86da41cc176907e815700c455140a9801202a407f883081530024018800701de3e641128049012e080c009807921020f8c0df829f07561c9c1be907706fe05346569082814722547c94097822200c6435803080d70adc2b44031806201ac0038ba3012d00c60358ba3000e3ffc018809ba066409c7ba822500e70b4c7844031857e00c40e581d300e500c615f80310011025e4b69032811b0014035405f80be1bfc29140859f3201a400c807b20ee3bc478e80f505ba41f4041c1ad209101be14f8f5680d7011c0044069800a0022027c3cb00861fec0a682a70f21010e00a8b8505ad00ee00a80d305ad00de0a9838501ae0d5421e8a0108c228a44ff823f0ffa2bb4021402d83be13f400a4005805a00147bc80ab005a003c7c9886b112900b6027806b03da0014016801300d604dc03481b3009e199400b903f2076111c01b803b00de177405b808304de0c24180864c8107025c23082f880df00140358587036604dc016801300d200dc0499045225e2e8c8248017207e0734027866500c2045c7dd4037826e00140168013006e01ae03580cf009d01ae002800f10d60202027c005005a004c00b8137009e34dc8238f1b20da01a45d1905500d6420a034c07b006d013e2c3915f009d014e13f85748077161c11c8183025d00de0d98587001604d467781fd04760cac0f7806905821932016c02d006e00ec8258f1100a62e8c82f806f20b6111c300406f8b0e033c664906280d7041c0084053806e00ec05580a8807702d401bc86b0076161c03781250f4a1f2401b804f92f6037201dc02d000a00ec5d1904320763c2c1e1804f2082004405782fb033e08f476e403b800a00ec041404f9e1603f481d403b805a001481d8f0b0b0e00ec5d190430786013a01dc0052076028c01d904107061a8c3fd8355088e40fc315811e809f1684881903e807706cc2c38619094a014c1178553083604e405f40378b0e34ba016c005005a00dc82f903d1e22019c008905b01762e8c83240378b0e00dc033806f009d00de0168587000a410c0339069007629d483d402d816200b42c380cf14ea418a016c0b10b72019c062802d0076161c53a8c69007a0a82016c0b100ce030c062806b005a41cc2d882a0805b02c403380c3018a01ac2dc858707b603ac092815f05421f2409081af017a187c00880c9006e067c0d8802d015e026c2de8afe806f161c0988135029a08843938ceb0cf900b606482410e8e067c0d880af005a026c08685bd007200dc558830f152101ae01d85b90b0e29d474a8f5500d60a8412081af017a00f43a38011011a10f4042871b044213245be82db07f503162c381fe8187161c789803b14ea3c6a05ec18119bd02c605880b5800a40f2058c067009f161c002903f14ea013c82340af85fe42ba055c58300df06cc03740a98066003a051c081001d027626980108137142c8a483668133) (ReplayFast.packedGroup 5 0x24000801d0006002c0d68fba8007000c0098153004a007469b801a8007000c009815300023f240098f4d1e2615bc022800c8037004c0a98001003a15fc0d685e700a60184423400b802608940ef4003a3120072000c001003a002c0468d37000a002400880030026005c00d8f7f1f163e647cb80a1006e3de200dc00b0026001400481530002000c12190cf107a006c016903a8037002c00980050012054c12190cf107a000400b801d16d6126400f801b2079002e00080170016000c009902b205a0e140528433087a1184394400180620004005902f000241bc00290150026054c7c781df002a03fc110823f195240fa000c0030026004401180050012054c00090571efe00d401d903a8003008c00980050012054c0108001088e3e2c00c8f208003008400980010e361fec2ef822680430084011c00b000600448159039004e3dd2010c013003a00140048153004209740ae81ad0f4a35847bc40218006004400e802120ae00d40d6903a8043111c01180050012004c001801d0b72259438d82df115202740cf809320ed002e00e8023000e00840dc800b0006462436f823b02d200e42f1841d010e016432e40238062000c00980230b6a3e6482b80490ade0004852809520ca005c38781f28047004400180131f2a414c840802300f20e1421980a508c210f4223872903e5008e00b802703e5002e2c180068007223c008802f1546007469b800b00260014008802f1ede054c001802305be005401e819f047e0ca40e9819d060a00cc5a8403d802600147b78153003a090c092800110821e94402813b037a017c7c880b91f1500be005803d077200bc009800b000a00240a981df002a0884112823f19523c2a017c013000a032409282430f321d140178009008a054c0ef8015107a088411f8ca91e85002e005803d07723c247ba8011002603241218745005e011479e400b800e00742c0800b004206e409a82d9007f0744326400b930e008c00e803d079a004c001800b007e17e432a82e3011605b41da82650cad008e00e803d079e16040118031008203bc00389870aea00fc32085f8808300742c0803d079e008c018801703e603a40098003026e00140428afd01b620c404e815303be1c6c036807b031a2a7201ec01d0b020d9c018803d087a01040038459205e022438d40418562007201ec01d0b020014009888d0bd2067c16f80088073007400380210b0606e42f44021952e04b40868257004100ce1298090804304b40b68148803f004c1c7838520b9007600f886b0039007e003801f0042001c00f90331ffe0074056822100e5008604d8ffe803f023400ec0130146)) (q (ReplayFast.packedGroup 3 0x774035895f05e60712001c0010026000c03481531ebe00140538f78800b000c002806900023d7c00e85810026054c88a80df1f2d00160018001000a00247af801300d2054c05380110672037c00a82df046e1e940cf8781027606f40ce82a3001a002c48c802a801b003481e8017207d0036034801303be08840a98015047e00b4163906c80170044009806902a6011c04e847921062a0c0214009800a004c0348153008e00048258fc3002e3c3c7a4904d00ca00542b7804500f90016009806902a600040028fc3014e00447a4903b06da010c3199054800b004c1c2806902a6006417d839105be00a477b4003800a) (q (ReplayFast.packedGroup 1 0x40e479e8f0900023ee411b87810022039415780c11ee9001600e80070366160c09a87b100120a8c002400980ae00fc326891308b50016110800700ae) (ReplayFast.packedGroup 0 0xf000206b400e40018062001400190270006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32498 : (runProg 6 (evenMask 217) (s32498,get4 s32498 0) p32498).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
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
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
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
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [63] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 54] [63] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h37 h50 h51 h57 h69 h74 h85 h115 h117 h122
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u70 := (R u85 (R u69 (R u65 Z226 65) 69) 85)
  have u71 := (R u85 (R u69 (R u65 Z232 65) 69) 85)
  have u77 := (R u85 (R u69 (R u65 Z237 65) 69) 85)
  have u101 := (R u85 (R u69 (R u65 Z239 65) 69) 85)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u58 := (R u122 Z2946 122)
  have good : Claims4 f s32498 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),Z3647,Z7497,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9)⟩,⟨Z1250,Z4902,Z1250,Z1250⟩,⟨(R u48 Z2035 48),Z5616,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2823,(R (R Z6369 u37 37) u101 101),Z2823,Z2823⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3854,(R (R Z7814 u37 37) u101 101),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1420 32),Z5061,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2223,Z5760,Z2223,Z2223⟩,⟨Z3044,(R (R Z6603 u37 37) u101 101),Z3044,Z3044⟩⟩,⟨⟨(R Z775 u71 71),Z4121,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u96 Z1599 96),Z5172,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2376 112),(R Z5958 u71 71),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3261,(R Z6946 u70 70),Z3261,Z3261⟩⟩,⟨⟨Z1029,Z4625,Z1029,Z1029⟩,⟨Z1820,Z5369,Z1820,Z1820⟩,⟨(R u113 Z2554 113),(R Z6164 u71 71),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3446,(R Z7250 u74 74),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3699,Z7546,(R (R Z191 u66 66) u67 67)⟩,⟨Z1307,Z4924,Z1307,Z1307⟩,⟨(R u112 Z2073 112),Z5652,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2890,Z6433,Z2890,Z2890⟩⟩,⟨⟨Z573,Z3875,Z573,Z573⟩,⟨(R u96 Z1458 96),Z5091,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2242,Z5806,Z2242,Z2242⟩,⟨Z3105,Z6632,Z3105,Z3105⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4229,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u32 Z1638 32),Z5202,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2408 48),Z6010,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3322,(R (R (R (R Z7045 u37 37) u71 71) u74 74) u101 101),Z3322,Z3322⟩⟩,⟨⟨Z1112,Z4713,Z1112,Z1112⟩,⟨Z1852,Z5414,Z1852,Z1852⟩,⟨Z2672,(R Z6212 u74 74),Z2672,Z2672⟩,⟨Z3501,(R Z7282 u74 74),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3759,(R (R Z7706 u37 37) u101 101),(R (R Z326 u3 3) u5 5)⟩,⟨Z1362,Z4989,Z1362,Z1362⟩,⟨Z2140,Z5710,Z2140,Z2140⟩,⟨(R u122 Z2979 122),(R (R Z6537 u37 37) u101 101),(R u122 Z2979 122),(R u122 Z2979 122)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z3981,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R Z1515 u77 77),Z5122,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u112 Z2281 112),Z5830,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3147,Z6712,Z3147,Z3147⟩⟩,⟨⟨Z967,Z4307,Z967,Z967⟩,⟨(R u96 Z1656 96),Z5258,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2458 48),(R Z6060 u70 70),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3357,(R Z7106 u71 71),Z3357,Z3357⟩⟩,⟨⟨(R Z1169 u21 21),Z4754,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1942,Z5528,Z1942,Z1942⟩,⟨Z2744,Z6268,Z2744,Z2744⟩,⟨Z3542,Z7349,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u71 71),Z3801,(R (R Z7772 u37 37) u101 101),(R (R Z403 u70 70) u71 71)⟩,⟨Z1401,Z5028,Z1401,Z1401⟩,⟨Z2189,Z5736,Z2189,Z2189⟩,⟨(R u122 Z2997 122),Z6568,(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z4035,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨(R u96 Z1557 96),Z5144,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R (R Z2343 u77 77) u101 101),Z5864,(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,⟨Z3208,Z6838,Z3208,Z3208⟩⟩,⟨⟨Z1002,Z4477,Z1002,Z1002⟩,⟨(R (R Z1760 u66 66) u97 97),Z5290,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2481 112),(R Z6120 u71 71),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3417,(R Z7181 u74 74),Z3417,Z3417⟩⟩,⟨⟨(R u32 Z1212 32),Z4792,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1995,Z5576,Z1995,Z1995⟩,⟨(R Z2781 u117 117),(R (R (R Z6318 u37 37) u77 77) u101 101),(R Z2781 u117 117),(R Z2781 u117 117)⟩,⟨Z3591,(R (R (R Z7415 u37 37) u77 77) u101 101),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3653,Z7520,Z160⟩,⟨(R (R Z1278 u9 9) u57 57),Z4908,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u48 Z2044 48),Z5623,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z2836 u115 115) u117 117),Z6378,(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨Z544,Z3858,Z7828,Z544⟩,⟨(R u32 Z1430 32),Z5065,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2229,Z5768,Z2229,Z2229⟩,⟨(R Z3050 u115 115),(R (R Z6608 u37 37) u101 101),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4153,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1603 96),Z5177,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2386 112),(R Z5972 u77 77),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z6963 u37 37) u70 70) u101 101),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1036,Z4645,Z1036,Z1036⟩,⟨Z1827,Z5374,Z1827,Z1827⟩,⟨(R u113 Z2558 113),(R (R Z6174 u74 74) u77 77),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3458,(R Z7256 u74 74),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z263,Z3706,Z7583,Z263⟩,⟨(R Z1329 u58 58),Z4932,(R Z1329 u58 58),(R Z1329 u58 58)⟩,⟨Z2084,Z5671,Z2084,Z2084⟩,⟨(R u122 (R u113 Z2924 113) 122),Z6448,(R u122 (R u113 Z2924 113) 122),(R u122 (R u113 Z2924 113) 122)⟩⟩,⟨⟨Z588,Z3879,Z588,Z588⟩,⟨Z1478,Z5104,Z1478,Z1478⟩,⟨(R u48 Z2253 48),Z5812,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3113,Z6652,Z3113,Z3113⟩⟩,⟨⟨Z924,Z4239,Z924,Z924⟩,⟨(R u96 Z1644 96),Z5224,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2428 112),Z6026,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3326,(R (R (R Z7060 u37 37) u71 71) u101 101),Z3326,Z3326⟩⟩,⟨⟨(R Z1117 u21 21),Z4721,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨Z1857,Z5422,Z1857,Z1857⟩,⟨(R Z2676 u115 115),(R Z6220 u74 74),(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3508,(R Z7293 u77 77),Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z357,Z3763,(R (R Z7711 u37 37) u101 101),Z357⟩,⟨Z1376,Z5003,Z1376,Z1376⟩,⟨Z2151,Z5716,Z2151,Z2151⟩,⟨(R u122 Z2985 122),Z6541,(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z676,Z3993,Z676,Z676⟩,⟨(R u32 Z1522 32),Z5128,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2295,Z5836,Z2295,Z2295⟩,⟨(R Z3156 u117 117),(R (R (R Z6756 u37 37) u74 74) u101 101),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4349,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5262,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2467 48),(R (R (R Z6072 u37 37) u70 70) u101 101),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3378,(R (R (R Z7129 u37 37) u71 71) u101 101),Z3378,Z3378⟩⟩,⟨⟨(R u85 Z1175 85),Z4760,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z1948 u37 37),Z5537,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨Z2754,Z6278,Z2754,Z2754⟩,⟨Z3560,(R (R Z7370 u37 37) u101 101),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z472,Z3817,(R (R Z7798 u37 37) u101 101),Z472⟩,⟨Z1405,Z5041,Z1405,Z1405⟩,⟨Z2201,Z5742,Z2201,Z2201⟩,⟨Z3006,Z6576,Z3006,Z3006⟩⟩,⟨⟨Z737,Z4049,Z737,Z737⟩,⟨(R u96 Z1561 96),Z5150,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R (R Z2347 u77 77) u101 101),Z5868,(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨Z3228,(R (R Z6857 u37 37) u101 101),Z3228,Z3228⟩⟩,⟨⟨Z1014,Z4509,Z1014,Z1014⟩,⟨Z1765,Z5298,Z1765,Z1765⟩,⟨(R u112 Z2485 112),(R Z6134 u71 71),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3424,(R (R (R (R Z7194 u37 37) u74 74) u77 77) u101 101),Z3424,Z3424⟩⟩,⟨⟨(R u32 Z1219 32),Z4805,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2001 u37 37),Z5585,(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨(R Z2785 u117 117),(R Z6324 u77 77),(R Z2785 u117 117),(R Z2785 u117 117)⟩,⟨Z3616,(R Z7440 u77 77),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3672,Z7535,(R (R Z165 u2 2) u3 3)⟩,⟨Z1284,Z4912,Z1284,Z1284⟩,⟨(R u48 Z2050 48),Z5636,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2841,Z6412,Z2841,Z2841⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z3862,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1444 96),Z5069,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2233,Z5782,Z2233,Z2233⟩,⟨Z3061,(R (R Z6616 u37 37) u101 101),Z3061,Z3061⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4173,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1607 96),Z5184,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2390 112),Z5990,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R Z7001 u37 37) u70 70) u101 101),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1040,Z4685,Z1040,Z1040⟩,⟨Z1840,Z5389,Z1840,Z1840⟩,⟨Z2647,(R Z6194 u74 74),Z2647,Z2647⟩,⟨Z3488,(R (R (R Z7266 u37 37) u74 74) u101 101),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3716,(R (R Z7606 u37 37) u101 101),(R (R Z270 u2 2) u5 5)⟩,⟨(R u122 Z1337 122),Z4947,(R u122 Z1337 122),(R u122 Z1337 122)⟩,⟨Z2110,Z5683,Z2110,Z2110⟩,⟨(R u113 Z2933 113),(R (R Z6504 u37 37) u101 101),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z613 u74 74),Z3883,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R Z1487 u21 21),Z5111,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u48 Z2260 48),Z5816,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3120,Z6672,Z3120,Z3120⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4249,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u96 Z1648 96),Z5230,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2432 112),(R Z6038 u70 70),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3333,(R Z7082 u71 71),Z3333,Z3333⟩⟩,⟨⟨(R u85 Z1126 85),Z4733,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1867,Z5480,Z1867,Z1867⟩,⟨(R u49 Z2682 49),Z6239,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3528,(R (R Z7312 u37 37) u101 101),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z372,Z3769,(R (R Z7743 u37 37) u101 101),Z372⟩,⟨Z1388,Z5015,Z1388,Z1388⟩,⟨(R Z2162 u58 58),Z5724,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u122 Z2989 122),Z6546,(R u122 Z2989 122),(R u122 Z2989 122)⟩⟩,⟨⟨Z680,Z4015,Z680,Z680⟩,⟨(R u32 Z1532 32),Z5136,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2311,Z5849,Z2311,Z2311⟩,⟨(R Z3179 u58 58),(R Z6782 u77 77),(R Z3179 u58 58),(R Z3179 u58 58)⟩⟩,⟨⟨Z991,Z4389,Z991,Z991⟩,⟨(R Z1733 u50 50),Z5266,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u112 Z2473 112),(R Z6098 u70 70),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3388,(R (R (R Z7147 u37 37) u71 71) u101 101),Z3388,Z3388⟩⟩,⟨⟨(R u85 Z1187 85),Z4769,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R Z1971 u101 101),Z5543,(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨Z2771,(R Z6294 u77 77),Z2771,Z2771⟩,⟨Z3566,(R (R Z7375 u37 37) u101 101),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R Z481 u2 2) u9 9),Z3826,(R (R Z7803 u37 37) u101 101),(R (R Z481 u2 2) u9 9)⟩,⟨Z1409,Z5049,Z1409,Z1409⟩,⟨Z2205,Z5746,Z2205,Z2205⟩,⟨(R (R Z3025 u51 51) u57 57),Z6584,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z745,Z4067,Z745,Z745⟩,⟨(R u32 Z1575 32),Z5156,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2352 48),Z5872,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3235,(R (R Z6862 u37 37) u101 101),Z3235,Z3235⟩⟩,⟨⟨Z1018,Z4533,Z1018,Z1018⟩,⟨(R (R Z1791 u3 3) u51 51),Z5306,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R Z6139 u37 37) u71 71) u101 101),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3432,(R Z7214 u74 74),Z3432,Z3432⟩⟩,⟨⟨(R u96 Z1235 96),Z4854,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2024 u101 101),Z5592,(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨Z2796,(R Z6348 u77 77),Z2796,Z2796⟩,⟨Z3620,(R (R (R Z7461 u37 37) u77 77) u101 101),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨Z187,Z3680,(R (R Z7541 u37 37) u101 101),Z187⟩,⟨(R Z1302 u81 81),Z4919,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u112 Z2065 112),Z5642,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2867,Z6424,Z2867,Z2867⟩⟩,⟨⟨(R Z563 u67 67),Z3868,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1451 96),Z5077,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2238,Z5788,Z2238,Z2238⟩,⟨Z3077,(R (R Z6625 u37 37) u101 101),Z3077,Z3077⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4197,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u32 Z1629 32),Z5191,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2404 48),(R (R Z6000 u37 37) u101 101),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3318,(R (R (R Z7012 u37 37) u70 70) u101 101),Z3318,Z3318⟩⟩,⟨⟨(R u85 (R u69 Z1076 69) 85),Z4699,(R u85 (R u69 Z1076 69) 85),(R u85 (R u69 Z1076 69) 85)⟩,⟨Z1847,Z5407,Z1847,Z1847⟩,⟨Z2666,(R (R (R Z6202 u37 37) u74 74) u101 101),Z2666,Z2666⟩,⟨Z3495,(R (R (R Z7271 u37 37) u74 74) u101 101),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z310,Z3735,(R (R Z7611 u37 37) u101 101),Z310⟩,⟨(R u122 Z1348 122),Z4982,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R (R Z2134 u73 73) u97 97),Z5700,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R u113 Z2939 113),Z6516,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z621,Z3973,Z621,Z621⟩,⟨(R u85 Z1503 85),Z5117,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u112 Z2274 112),Z5826,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3132,Z6696,Z3132,Z3132⟩⟩,⟨⟨(R Z958 u51 51),Z4279,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R u96 Z1652 96),Z5241,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2436 112),(R Z6046 u70 70),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3351,(R Z7091 u71 71),Z3351,Z3351⟩⟩,⟨⟨Z1139,Z4746,Z1139,Z1139⟩,⟨Z1924,Z5508,Z1924,Z1924⟩,⟨Z2734,Z6252,Z2734,Z2734⟩,⟨Z3536,(R (R Z7324 u37 37) u101 101),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z378,Z3793,Z7752,Z378⟩,⟨Z1397,Z5022,Z1397,Z1397⟩,⟨(R u122 Z2170 122),Z5730,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u122 Z2993 122),Z6554,(R u122 Z2993 122),(R u122 Z2993 122)⟩⟩,⟨⟨(R (R (R Z718 u70 70) u74 74) u77 77),Z4027,(R (R (R Z718 u70 70) u74 74) u77 77),(R (R (R Z718 u70 70) u74 74) u77 77)⟩,⟨(R u96 Z1546 96),Z5140,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2319 u37 37),Z5859,(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨(R Z3184 u58 58),(R (R Z6810 u37 37) u101 101),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨Z996,Z4417,Z996,Z996⟩,⟨Z1749,Z5277,Z1749,Z1749⟩,⟨(R u112 Z2477 112),(R (R Z6112 u71 71) u77 77),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3395,(R Z7153 u71 71),Z3395,Z3395⟩⟩,⟨⟨Z1201,Z4775,Z1201,Z1201⟩,⟨(R (R Z1975 u70 70) u101 101),Z5560,(R (R Z1975 u70 70) u101 101),(R (R Z1975 u70 70) u101 101)⟩,⟨Z2776,(R Z6306 u77 77),Z2776,Z2776⟩,⟨Z3575,(R (R (R Z7403 u37 37) u77 77) u101 101),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z518,Z3830,(R (R Z7808 u37 37) u101 101),Z518⟩,⟨Z1413,Z5057,Z1413,Z1413⟩,⟨Z2214,Z5750,Z2214,Z2214⟩,⟨Z3032,Z6598,Z3032,Z3032⟩⟩,⟨⟨(R (R Z771 u71 71) u77 77),Z4107,(R (R Z771 u71 71) u77 77),(R (R Z771 u71 71) u77 77)⟩,⟨(R u32 Z1579 32),Z5163,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2362 48),(R (R Z5922 u37 37) u101 101),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3254,(R (R Z6904 u70 70) u74 74),Z3254,Z3254⟩⟩,⟨⟨Z1023,Z4605,Z1023,Z1023⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z5357,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u122 (R u113 Z2550 113) 122),(R Z6150 u71 71),(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩,⟨Z3437,(R (R (R Z7240 u37 37) u74 74) u101 101),Z3437,Z3437⟩⟩,⟨⟨(R u96 Z1242 96),Z4875,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2028 u71 71),Z5610,(R Z2028 u71 71),(R Z2028 u71 71)⟩,⟨(R Z2810 u51 51),Z6358,(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3639,(R (R (R Z7466 u37 37) u77 77) u101 101),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z3649,Z7499,Z141⟩,⟨Z1254,Z4903,Z1254,Z1254⟩,⟨(R u48 Z2038 48),Z5618,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2833,(R (R Z6371 u37 37) u101 101),Z2833,Z2833⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3855,(R (R Z7817 u37 37) u101 101),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1424 32),Z5062,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2224,Z5764,Z2224,Z2224⟩,⟨(R Z3046 u115 115),(R (R Z6604 u37 37) u101 101),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z777,Z4123,Z777,Z777⟩,⟨(R u96 Z1600 96),Z5173,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2377 112),(R Z5962 u74 74),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3262,(R (R (R Z6951 u37 37) u70 70) u101 101),Z3262,Z3262⟩⟩,⟨⟨Z1030,Z4629,Z1030,Z1030⟩,⟨Z1821,Z5370,Z1821,Z1821⟩,⟨(R u113 Z2555 113),(R Z6166 u71 71),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3447,(R Z7252 u74 74),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3701,Z7550,(R Z193 u66 66)⟩,⟨Z1312,Z4926,Z1312,Z1312⟩,⟨(R u112 Z2074 112),Z5656,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2891,Z6436,Z2891,Z2891⟩⟩,⟨⟨Z574,Z3876,Z574,Z574⟩,⟨Z1466,Z5097,Z1466,Z1466⟩,⟨(R u48 Z2243 48),Z5808,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3107,Z6636,Z3107,Z3107⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4233,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u32 Z1640 32),Z5203,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2409 48),Z6012,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3323,(R (R Z7052 u71 71) u74 74),Z3323,Z3323⟩⟩,⟨⟨Z1113,Z4715,Z1113,Z1113⟩,⟨Z1853,Z5415,Z1853,Z1853⟩,⟨Z2673,(R Z6214 u74 74),Z2673,Z2673⟩,⟨Z3503,(R Z7286 u74 74),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z353,Z3760,(R (R Z7707 u37 37) u101 101),Z353⟩,⟨Z1371,Z4990,Z1371,Z1371⟩,⟨Z2141,Z5712,Z2141,Z2141⟩,⟨(R u122 Z2982 122),(R (R Z6538 u37 37) u101 101),(R u122 Z2982 122),(R u122 Z2982 122)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z3983,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1519,Z5125,Z1519,Z1519⟩,⟨(R u112 Z2285 112),Z5831,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3152 u117 117),(R (R (R Z6740 u37 37) u71 71) u101 101),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4325,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u96 Z1657 96),Z5259,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2461 48),(R Z6066 u70 70),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3359,(R (R (R Z7120 u37 37) u71 71) u101 101),Z3359,Z3359⟩⟩,⟨⟨(R Z1170 u21 21),Z4755,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z1943,Z5529,Z1943,Z1943⟩,⟨Z2748,Z6270,Z2748,Z2748⟩,⟨Z3553,(R (R Z7354 u37 37) u101 101),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z404 u71 71),Z3803,(R (R Z7774 u37 37) u101 101),(R Z404 u71 71)⟩,⟨Z1402,Z5036,Z1402,Z1402⟩,⟨Z2191,Z5737,Z2191,Z2191⟩,⟨(R u122 Z2998 122),(R (R Z6570 u37 37) u101 101),(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨Z724,Z4041,Z724,Z724⟩,⟨(R u96 Z1558 96),Z5145,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2344 u77 77),Z5865,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3211,(R (R Z6840 u37 37) u101 101),Z3211,Z3211⟩⟩,⟨⟨Z1005,Z4493,Z1005,Z1005⟩,⟨(R (R Z1761 u66 66) u97 97),Z5291,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 Z2482 112),(R Z6126 u71 71),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3418,(R Z7184 u74 74),Z3418,Z3418⟩⟩,⟨⟨(R u32 Z1215 32),Z4794,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1996,Z5577,Z1996,Z1996⟩,⟨(R Z2782 u117 117),(R (R (R Z6319 u37 37) u77 77) u101 101),(R Z2782 u117 117),(R Z2782 u117 117)⟩,⟨Z3613,(R (R (R Z7436 u37 37) u77 77) u101 101),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3654,(R (R Z7523 u37 37) u101 101),Z161⟩,⟨(R (R Z1279 u9 9) u57 57),Z4909,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u48 Z2045 48),Z5624,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2837 u117 117),Z6406,(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨Z545,Z3859,Z7838,Z545⟩,⟨(R u32 Z1431 32),Z5066,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2230,Z5772,Z2230,Z2230⟩,⟨(R Z3051 u115 115),(R (R Z6612 u37 37) u101 101),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4157,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1604 96),Z5178,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2387 112),Z5974,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R Z6984 u37 37) u70 70) u101 101),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1037,Z4647,Z1037,Z1037⟩,⟨Z1828,Z5377,Z1828,Z1828⟩,⟨Z2628,(R Z6178 u74 74),Z2628,Z2628⟩,⟨Z3460,(R (R (R Z7257 u37 37) u74 74) u101 101),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z267,Z3708,(R (R Z7589 u37 37) u101 101),Z267⟩,⟨(R Z1330 u58 58),Z4940,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨(R (R Z2107 u9 9) u57 57),Z5678,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R u122 (R u113 Z2927 113) 122),Z6496,(R u122 (R u113 Z2927 113) 122),(R u122 (R u113 Z2927 113) 122)⟩⟩,⟨⟨Z590,Z3880,Z590,Z590⟩,⟨Z1479,Z5106,Z1479,Z1479⟩,⟨(R u48 Z2254 48),Z5813,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3114,Z6656,Z3114,Z3114⟩⟩,⟨⟨Z927,Z4241,Z927,Z927⟩,⟨(R u96 Z1645 96),Z5225,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2429 112),(R (R Z6030 u70 70) u71 71),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3327,(R (R Z7069 u71 71) u77 77),Z3327,Z3327⟩⟩,⟨⟨(R Z1119 u21 21),Z4723,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1860,Z5453,Z1860,Z1860⟩,⟨(R Z2677 u115 115),(R Z6230 u74 74),(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z3510,(R (R (R Z7299 u37 37) u77 77) u101 101),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z359,Z3764,(R (R Z7733 u37 37) u101 101),Z359⟩,⟨Z1380,Z5005,Z1380,Z1380⟩,⟨(R Z2157 u58 58),Z5718,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u122 Z2986 122),Z6542,(R u122 Z2986 122),(R u122 Z2986 122)⟩⟩,⟨⟨Z677,Z3995,Z677,Z677⟩,⟨(R u32 Z1523 32),Z5129,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2302,Z5841,Z2302,Z2302⟩,⟨(R Z3157 u117 117),(R Z6763 u74 74),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4353,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5263,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2468 48),(R Z6076 u70 70),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3380,(R (R (R Z7137 u37 37) u71 71) u101 101),Z3380,Z3380⟩⟩,⟨⟨(R u85 Z1178 85),Z4763,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z1950,Z5538,Z1950,Z1950⟩,⟨(R Z2756 u50 50),Z6288,(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3561,(R (R Z7371 u37 37) u101 101),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z475,Z3821,(R (R Z7799 u37 37) u101 101),Z475⟩,⟨Z1406,Z5042,Z1406,Z1406⟩,⟨Z2202,Z5743,Z2202,Z2202⟩,⟨Z3009,Z6578,Z3009,Z3009⟩⟩,⟨⟨Z738,Z4051,Z738,Z738⟩,⟨Z1572,Z5151,Z1572,Z1572⟩,⟨(R u48 Z2349 48),Z5869,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3229,(R (R Z6858 u37 37) u101 101),Z3229,Z3229⟩⟩,⟨⟨Z1015,Z4511,Z1015,Z1015⟩,⟨(R Z1787 u3 3),Z5303,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u112 Z2487 112),(R Z6136 u71 71),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3427,(R (R Z7200 u74 74) u77 77),Z3427,Z3427⟩⟩,⟨⟨(R u32 Z1221 32),Z4816,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2002,Z5586,Z2002,Z2002⟩,⟨Z2787,(R Z6328 u77 77),Z2787,Z2787⟩,⟨Z3617,(R Z7443 u77 77),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨Z184,Z3674,Z7537,Z184⟩,⟨Z1287,Z4914,Z1287,Z1287⟩,⟨(R u112 Z2058 112),Z5637,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2864,Z6414,Z2864,Z2864⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z3863,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1445 96),Z5070,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2235,Z5784,Z2235,Z2235⟩,⟨(R Z3073 u58 58),(R (R Z6621 u37 37) u101 101),(R Z3073 u58 58),(R Z3073 u58 58)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4181,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1608 96),Z5185,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2401,Z5994,Z2401,Z2401⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R (R Z7009 u37 37) u70 70) u101 101),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1041,Z4689,Z1041,Z1041⟩,⟨Z1844,Z5391,Z1844,Z1844⟩,⟨Z2648,(R Z6195 u74 74),Z2648,Z2648⟩,⟨Z3489,(R (R (R Z7267 u37 37) u74 74) u101 101),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3719,(R (R Z7607 u37 37) u101 101),(R (R Z272 u2 2) u5 5)⟩,⟨Z1338,Z4971,Z1338,Z1338⟩,⟨Z2112,Z5684,Z2112,Z2112⟩,⟨(R u113 Z2934 113),Z6508,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z614 u74 74),Z3884,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R Z1488 u21 21),Z5114,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u48 Z2261 48),Z5823,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3121,Z6674,Z3121,Z3121⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4251,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u96 Z1649 96),Z5235,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2433 112),(R Z6040 u70 70),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3335,(R Z7086 u71 71),Z3335,Z3335⟩⟩,⟨⟨(R u85 Z1128 85),Z4734,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1868,Z5482,Z1868,Z1868⟩,⟨(R u49 Z2686 49),Z6242,(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3531,Z7313,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z374,Z3771,(R (R Z7744 u37 37) u101 101),Z374⟩,⟨Z1389,Z5016,Z1389,Z1389⟩,⟨Z2164,Z5725,Z2164,Z2164⟩,⟨(R u122 Z2990 122),Z6548,(R u122 Z2990 122),(R u122 Z2990 122)⟩⟩,⟨⟨Z694,Z4017,Z694,Z694⟩,⟨(R u32 Z1533 32),Z5137,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2314,Z5852,Z2314,Z2314⟩,⟨(R Z3180 u58 58),(R (R (R Z6785 u37 37) u77 77) u101 101),(R Z3180 u58 58),(R Z3180 u58 58)⟩⟩,⟨⟨Z992,Z4397,Z992,Z992⟩,⟨(R (R Z1735 u2 2) u50 50),Z5267,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u112 Z2474 112),(R (R Z6102 u71 71) u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3392,(R (R (R Z7148 u37 37) u71 71) u101 101),Z3392,Z3392⟩⟩,⟨⟨(R u85 Z1189 85),Z4771,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R (R Z1972 u70 70) u101 101),Z5547,(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,⟨Z2773,(R Z6295 u77 77),Z2773,Z2773⟩,⟨Z3569,(R (R Z7376 u37 37) u101 101),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u9 9),Z3827,(R (R Z7804 u37 37) u101 101),(R (R Z483 u2 2) u9 9)⟩,⟨Z1410,Z5050,Z1410,Z1410⟩,⟨Z2208,Z5747,Z2208,Z2208⟩,⟨Z3026,Z6586,Z3026,Z3026⟩⟩,⟨⟨Z746,Z4075,Z746,Z746⟩,⟨(R u32 Z1576 32),Z5158,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2359 48),(R Z5879 u70 70),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3236,Z6867,Z3236,Z3236⟩⟩,⟨⟨Z1019,Z4569,Z1019,Z1019⟩,⟨Z1796,Z5309,Z1796,Z1796⟩,⟨(R u113 Z2508 113),(R (R (R Z6140 u37 37) u71 71) u101 101),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3433,(R Z7216 u74 74),Z3433,Z3433⟩⟩,⟨⟨(R u96 Z1236 96),Z4860,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2025 u71 71) u101 101),Z5599,(R (R Z2025 u71 71) u101 101),(R (R Z2025 u71 71) u101 101)⟩,⟨Z2797,Z6349,Z2797,Z2797⟩,⟨Z3632,(R (R (R Z7462 u37 37) u77 77) u101 101),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3684,(R (R Z7542 u37 37) u101 101),(R (R Z188 u66 66) u67 67)⟩,⟨(R (R Z1304 u73 73) u81 81),Z4920,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u112 Z2067 112),Z5646,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2870,Z6426,Z2870,Z2870⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z3869,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1452 96),Z5078,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2239,Z5800,Z2239,Z2239⟩,⟨(R Z3078 u58 58),(R (R Z6626 u37 37) u101 101),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z883,Z4207,Z883,Z883⟩,⟨(R u32 Z1632 32),Z5192,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2405 48),Z6004,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3319,(R (R (R Z7014 u37 37) u70 70) u101 101),Z3319,Z3319⟩⟩,⟨⟨(R u85 (R u69 Z1082 69) 85),Z4701,(R u85 (R u69 Z1082 69) 85),(R u85 (R u69 Z1082 69) 85)⟩,⟨Z1848,Z5410,Z1848,Z1848⟩,⟨Z2667,(R Z6206 u74 74),Z2667,Z2667⟩,⟨Z3496,(R Z7276 u74 74),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z320,Z3737,(R (R Z7689 u37 37) u101 101),Z320⟩,⟨(R u122 Z1351 122),Z4984,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R (R Z2135 u73 73) u97 97),Z5704,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R u122 Z2973 122),Z6528,(R u122 Z2973 122),(R u122 Z2973 122)⟩⟩,⟨⟨Z622,Z3975,Z622,Z622⟩,⟨Z1505,Z5118,Z1505,Z1505⟩,⟨(R u112 Z2275 112),Z5827,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3135,Z6698,Z3135,Z3135⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4283,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u96 Z1653 96),Z5242,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2437 112),(R Z6048 u70 70),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3352,(R Z7093 u71 71),Z3352,Z3352⟩⟩,⟨⟨(R Z1147 u70 70),Z4750,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1936,Z5522,Z1936,Z1936⟩,⟨Z2736,Z6260,Z2736,Z2736⟩,⟨Z3538,(R (R Z7345 u37 37) u101 101),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z379,Z3794,(R (R Z7769 u37 37) u101 101),Z379⟩,⟨Z1398,Z5023,Z1398,Z1398⟩,⟨(R u122 Z2176 122),Z5731,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R u122 Z2994 122),Z6564,(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨(R (R (R Z719 u70 70) u74 74) u77 77),Z4029,(R (R (R Z719 u70 70) u74 74) u77 77),(R (R (R Z719 u70 70) u74 74) u77 77)⟩,⟨(R u96 Z1547 96),Z5141,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2327,Z5861,Z2327,Z2327⟩,⟨(R u122 Z3189 122),Z6811,(R u122 Z3189 122),(R u122 Z3189 122)⟩⟩,⟨⟨Z997,Z4433,Z997,Z997⟩,⟨Z1750,Z5280,Z1750,Z1750⟩,⟨(R u112 Z2478 112),(R Z6114 u71 71),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3397,(R Z7178 u74 74),Z3397,Z3397⟩⟩,⟨⟨(R u32 Z1203 32),Z4778,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z1976 u70 70),Z5562,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨Z2777,(R Z6308 u77 77),Z2777,Z2777⟩,⟨Z3577,(R Z7404 u77 77),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z519,Z3831,(R (R Z7810 u37 37) u101 101),Z519⟩,⟨(R u32 Z1414 32),Z5058,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2217,Z5751,Z2217,Z2217⟩,⟨Z3035,Z6600,Z3035,Z3035⟩⟩,⟨⟨(R (R Z772 u71 71) u77 77),Z4111,(R (R Z772 u71 71) u77 77),(R (R Z772 u71 71) u77 77)⟩,⟨(R u32 Z1580 32),Z5164,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2363 48),Z5951,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3258,(R (R (R (R Z6909 u37 37) u70 70) u74 74) u101 101),Z3258,Z3258⟩⟩,⟨⟨Z1024,Z4613,Z1024,Z1024⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z5362,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u113 Z2551 113),(R Z6154 u71 71),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3439,(R Z7241 u74 74),Z3439,Z3439⟩⟩,⟨⟨(R u96 Z1244 96),Z4882,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2029 u71 71) u101 101),Z5611,(R (R Z2029 u71 71) u101 101),(R (R Z2029 u71 71) u101 101)⟩,⟨(R Z2813 u51 51),Z6360,(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3641,(R (R (R Z7467 u37 37) u77 77) u101 101),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z3651,Z7500,Z158⟩,⟨Z1255,Z4904,Z1255,Z1255⟩,⟨(R u48 Z2039 48),Z5619,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2834 u115 115) u117 117),(R (R Z6372 u37 37) u101 101),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3856,Z7818,(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1425 32),Z5063,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2226,Z5765,Z2226,Z2226⟩,⟨(R Z3047 u115 115),(R (R Z6605 u37 37) u101 101),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4129,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1601 96),Z5174,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2378 112),Z5966,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3264,(R Z6958 u70 70),Z3264,Z3264⟩⟩,⟨⟨Z1031,Z4633,Z1031,Z1031⟩,⟨Z1822,Z5371,Z1822,Z1822⟩,⟨(R u122 (R u113 Z2556 113) 122),(R Z6168 u71 71),(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩,⟨Z3452,(R Z7253 u74 74),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z261,Z3703,Z7562,Z261⟩,⟨Z1315,Z4929,Z1315,Z1315⟩,⟨(R u112 Z2076 112),Z5658,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2892,Z6444,Z2892,Z2892⟩⟩,⟨⟨Z579,Z3877,Z579,Z579⟩,⟨Z1472,Z5100,Z1472,Z1472⟩,⟨(R u48 Z2248 48),Z5809,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3108,Z6640,Z3108,Z3108⟩⟩,⟨⟨Z920,Z4235,Z920,Z920⟩,⟨(R u32 Z1642 32),Z5211,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2410 48),Z6014,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3324,(R Z7054 u71 71),Z3324,Z3324⟩⟩,⟨⟨Z1114,Z4717,Z1114,Z1114⟩,⟨Z1854,Z5416,Z1854,Z1854⟩,⟨Z2674,(R Z6216 u74 74),Z2674,Z2674⟩,⟨Z3505,(R Z7289 u74 74),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z354,Z3761,(R (R Z7708 u37 37) u101 101),Z354⟩,⟨Z1374,Z4995,Z1374,Z1374⟩,⟨Z2143,Z5713,Z2143,Z2143⟩,⟨(R u122 Z2983 122),(R (R Z6539 u37 37) u101 101),(R u122 Z2983 122),(R u122 Z2983 122)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z3987,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1520 32),Z5126,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2286 112),Z5832,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3153 u117 117),(R Z6746 u71 71),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4333,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u96 Z1658 96),Z5260,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2462 48),(R Z6068 u70 70),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3372,(R Z7122 u71 71),Z3372,Z3372⟩⟩,⟨⟨(R Z1172 u21 21),Z4757,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z1944,Z5530,Z1944,Z1944⟩,⟨Z2749,Z6272,Z2749,Z2749⟩,⟨Z3555,Z7360,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R Z405 u70 70),Z3810,(R (R Z7775 u37 37) u101 101),(R Z405 u70 70)⟩,⟨Z1403,Z5037,Z1403,Z1403⟩,⟨Z2193,Z5738,Z2193,Z2193⟩,⟨Z2999,(R (R Z6572 u37 37) u101 101),Z2999,Z2999⟩⟩,⟨⟨Z735,Z4045,Z735,Z735⟩,⟨(R u96 Z1559 96),Z5146,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R (R Z2345 u77 77) u101 101),Z5866,(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨Z3222,(R (R Z6848 u37 37) u101 101),Z3222,Z3222⟩⟩,⟨⟨Z1010,Z4499,Z1010,Z1010⟩,⟨(R (R Z1762 u66 66) u97 97),Z5293,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2483 112),(R Z6128 u71 71),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3420,(R Z7186 u74 74),Z3420,Z3420⟩⟩,⟨⟨(R u32 Z1216 32),Z4798,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1997,Z5580,Z1997,Z1997⟩,⟨(R Z2783 u117 117),(R (R (R Z6320 u37 37) u77 77) u101 101),(R Z2783 u117 117),(R Z2783 u117 117)⟩,⟨Z3614,(R Z7438 u77 77),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3656,Z7524,(R (R Z162 u2 2) u3 3)⟩,⟨(R (R Z1280 u9 9) u57 57),Z4910,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u48 Z2047 48),Z5625,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2839 u115 115) u117 117),Z6408,(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨Z548,Z3860,Z7842,Z548⟩,⟨(R u32 Z1432 32),Z5067,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2231,Z5777,Z2231,Z2231⟩,⟨Z3052,(R (R Z6613 u37 37) u101 101),Z3052,Z3052⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4169,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1605 96),Z5181,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2388 112),Z5978,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6987 u70 70),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1038,Z4671,Z1038,Z1038⟩,⟨Z1832,Z5381,Z1832,Z1832⟩,⟨Z2645,(R Z6182 u74 74),Z2645,Z2645⟩,⟨Z3462,(R Z7259 u74 74),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3710,(R (R Z7597 u37 37) u101 101),(R (R Z268 u2 2) u5 5)⟩,⟨(R Z1333 u58 58),Z4941,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5679,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R u122 (R u113 Z2928 113) 122),Z6500,(R u122 (R u113 Z2928 113) 122),(R u122 (R u113 Z2928 113) 122)⟩⟩,⟨⟨Z591,Z3881,Z591,Z591⟩,⟨Z1482,Z5107,Z1482,Z1482⟩,⟨(R u48 Z2255 48),Z5814,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3115,Z6668,Z3115,Z3115⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4245,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1646 96),Z5227,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2430 112),(R (R Z6034 u70 70) u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3328,(R (R Z7071 u71 71) u77 77),Z3328,Z3328⟩⟩,⟨⟨Z1121,Z4727,Z1121,Z1121⟩,⟨Z1865,Z5459,Z1865,Z1865⟩,⟨(R Z2678 u115 115),(R Z6234 u77 77),(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z3512,Z7307,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z365,Z3765,(R (R Z7741 u37 37) u101 101),Z365⟩,⟨Z1381,Z5007,Z1381,Z1381⟩,⟨Z2158,Z5720,Z2158,Z2158⟩,⟨(R u122 Z2987 122),Z6543,(R u122 Z2987 122),(R u122 Z2987 122)⟩⟩,⟨⟨Z678,Z4007,Z678,Z678⟩,⟨(R u32 Z1530 32),Z5131,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2305,Z5842,Z2305,Z2305⟩,⟨Z3158,Z6768,Z3158,Z3158⟩⟩,⟨⟨Z989,Z4361,Z989,Z989⟩,⟨Z1712,Z5264,Z1712,Z1712⟩,⟨(R u48 Z2471 48),(R Z6080 u70 70),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3384,(R (R (R Z7145 u37 37) u71 71) u101 101),Z3384,Z3384⟩⟩,⟨⟨Z1181,Z4767,Z1181,Z1181⟩,⟨Z1962,Z5540,Z1962,Z1962⟩,⟨(R Z2757 u50 50),Z6290,(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3563,(R (R Z7372 u37 37) u101 101),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z478,Z3823,(R (R Z7801 u37 37) u101 101),Z478⟩,⟨Z1407,Z5045,Z1407,Z1407⟩,⟨Z2203,Z5744,Z2203,Z2203⟩,⟨Z3018,Z6580,Z3018,Z3018⟩⟩,⟨⟨Z739,Z4053,Z739,Z739⟩,⟨(R u32 Z1573 32),Z5152,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2350 48),Z5870,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3233,(R (R Z6859 u37 37) u101 101),Z3233,Z3233⟩⟩,⟨⟨Z1016,Z4517,Z1016,Z1016⟩,⟨(R (R Z1788 u3 3) u51 51),Z5304,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u49 Z2500 49),(R (R (R Z6137 u37 37) u71 71) u101 101),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3428,(R Z7202 u74 74),Z3428,Z3428⟩⟩,⟨⟨(R u96 Z1229 96),Z4817,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2009,Z5588,Z2009,Z2009⟩,⟨Z2789,(R Z6332 u77 77),Z2789,Z2789⟩,⟨Z3618,(R (R (R Z7445 u37 37) u77 77) u101 101),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨Z185,Z3675,(R (R Z7539 u37 37) u101 101),Z185⟩,⟨Z1293,Z4915,Z1293,Z1293⟩,⟨(R u112 Z2061 112),Z5638,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2865,Z6416,Z2865,Z2865⟩⟩,⟨⟨(R Z561 u73 73),Z3864,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1446 96),Z5071,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2236,Z5785,Z2236,Z2236⟩,⟨(R Z3074 u58 58),(R (R Z6623 u37 37) u101 101),(R Z3074 u58 58),(R Z3074 u58 58)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4191,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u32 Z1627 32),Z5186,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2402 48),Z5996,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R Z7010 u37 37) u70 70) u101 101),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u85 Z1070 85),Z4693,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1845,Z5393,Z1845,Z1845⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6198 u74 74),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3491,(R (R (R Z7268 u37 37) u74 74) u101 101),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z308,Z3724,(R (R Z7608 u37 37) u101 101),Z308⟩,⟨(R u122 Z1340 122),Z4979,(R u122 Z1340 122),(R u122 Z1340 122)⟩,⟨(R (R Z2131 u73 73) u97 97),Z5692,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u113 Z2936 113),Z6510,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z616,Z3885,Z616,Z616⟩,⟨(R u85 Z1497 85),Z5115,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u112 Z2269 112),Z5824,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3125,Z6684,Z3125,Z3125⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4255,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u96 Z1650 96),Z5236,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2434 112),(R (R Z6042 u70 70) u77 77),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3337,(R (R (R Z7087 u37 37) u71 71) u101 101),Z3337,Z3337⟩⟩,⟨⟨(R u85 Z1130 85),Z4735,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1869,Z5501,Z1869,Z1869⟩,⟨(R u49 Z2692 49),Z6244,(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3533,Z7316,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z375,Z3773,(R (R Z7746 u37 37) u101 101),Z375⟩,⟨Z1390,Z5019,Z1390,Z1390⟩,⟨Z2167,Z5726,Z2167,Z2167⟩,⟨(R u122 Z2991 122),Z6550,(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z695,Z4019,Z695,Z695⟩,⟨(R u32 Z1534 32),Z5138,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2316 u37 37),Z5855,(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨(R Z3181 u58 58),(R (R Z6798 u37 37) u101 101),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨Z993,Z4401,Z993,Z993⟩,⟨(R (R Z1736 u2 2) u50 50),Z5269,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u112 Z2475 112),(R Z6106 u71 71),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3393,(R (R (R Z7150 u37 37) u71 71) u101 101),Z3393,Z3393⟩⟩,⟨⟨Z1192,Z4773,Z1192,Z1192⟩,⟨(R (R Z1973 u70 70) u101 101),Z5550,(R (R Z1973 u70 70) u101 101),(R (R Z1973 u70 70) u101 101)⟩,⟨Z2774,(R Z6298 u77 77),Z2774,Z2774⟩,⟨Z3572,(R Z7398 u77 77),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),Z3828,(R (R Z7806 u37 37) u101 101),(R (R Z484 u2 2) u9 9)⟩,⟨Z1411,Z5053,Z1411,Z1411⟩,⟨Z2209,Z5748,Z2209,Z2209⟩,⟨Z3029,Z6588,Z3029,Z3029⟩⟩,⟨⟨Z747,Z4101,Z747,Z747⟩,⟨(R u32 Z1577 32),Z5159,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2360 48),(R Z5883 u71 71),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3248,(R (R Z6890 u70 70) u71 71),Z3248,Z3248⟩⟩,⟨⟨Z1021,Z4589,Z1021,Z1021⟩,⟨(R (R Z1812 u97 97) u115 115),Z5312,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R Z6142 u71 71),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117)⟩,⟨Z3434,(R (R (R Z7219 u37 37) u74 74) u101 101),Z3434,Z3434⟩⟩,⟨⟨(R u96 Z1238 96),Z4863,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2026 u71 71) u101 101),Z5602,(R (R Z2026 u71 71) u101 101),(R (R Z2026 u71 71) u101 101)⟩,⟨Z2801,Z6350,Z2801,Z2801⟩,⟨Z3633,(R (R (R Z7463 u37 37) u77 77) u101 101),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3686,(R (R Z7544 u37 37) u101 101),(R (R Z189 u66 66) u67 67)⟩,⟨(R (R Z1305 u73 73) u81 81),Z4921,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u112 Z2070 112),Z5648,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2887,Z6428,Z2887,Z2887⟩⟩,⟨⟨Z565,Z3873,Z565,Z565⟩,⟨(R u96 Z1456 96),Z5083,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2240,Z5801,Z2240,Z2240⟩,⟨(R u122 Z3080 122),(R (R Z6627 u37 37) u101 101),(R u122 Z3080 122),(R u122 Z3080 122)⟩⟩,⟨⟨Z894,Z4211,Z894,Z894⟩,⟨(R u32 Z1633 32),Z5196,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2406 48),Z6006,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3320,(R (R (R Z7015 u37 37) u70 70) u101 101),Z3320,Z3320⟩⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z4705,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1850,Z5411,Z1850,Z1850⟩,⟨Z2670,(R Z6208 u74 74),Z2670,Z2670⟩,⟨Z3498,(R Z7277 u74 74),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3756,(R (R Z7697 u37 37) u101 101),(R (R Z322 u3 3) u5 5)⟩,⟨(R Z1354 u74 74),Z4985,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2136,Z5706,Z2136,Z2136⟩,⟨(R u122 Z2975 122),Z6532,(R u122 Z2975 122),(R u122 Z2975 122)⟩⟩,⟨⟨Z628,Z3977,Z628,Z628⟩,⟨(R u85 Z1507 85),Z5120,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2279 112),Z5828,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3137,Z6700,Z3137,Z3137⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4293,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u96 Z1654 96),Z5247,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2456 48),(R Z6050 u70 70),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3353,(R (R (R Z7099 u37 37) u71 71) u101 101),Z3353,Z3353⟩⟩,⟨⟨Z1148,Z4751,Z1148,Z1148⟩,⟨Z1937,Z5524,Z1937,Z1937⟩,⟨Z2737,(R (R Z6262 u37 37) u101 101),Z2737,Z2737⟩,⟨Z3539,Z7347,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R (R Z400 u70 70) u71 71),Z3799,(R (R Z7770 u37 37) u101 101),(R (R Z400 u70 70) u71 71)⟩,⟨Z1399,Z5024,Z1399,Z1399⟩,⟨(R u122 Z2179 122),Z5732,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u122 Z2995 122),Z6565,(R u122 Z2995 122),(R u122 Z2995 122)⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z4031,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u96 Z1549 96),Z5142,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2333,Z5862,Z2333,Z2333⟩,⟨(R u122 Z3191 122),(R (R Z6831 u37 37) u101 101),(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩,⟨⟨Z998,Z4449,Z998,Z998⟩,⟨Z1752,Z5287,Z1752,Z1752⟩,⟨(R u112 Z2479 112),(R Z6118 u71 71),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3399,(R Z7179 u74 74),Z3399,Z3399⟩⟩,⟨⟨(R u32 Z1209 32),Z4779,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1977,Z5563,Z1977,Z1977⟩,⟨Z2778,(R Z6314 u77 77),Z2778,Z2778⟩,⟨Z3579,(R Z7410 u77 77),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z522,Z3832,(R (R Z7811 u37 37) u101 101),Z522⟩,⟨(R u32 Z1418 32),Z5059,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2218,Z5752,Z2218,Z2218⟩,⟨Z3037,(R (R Z6601 u37 37) u101 101),Z3037,Z3037⟩⟩,⟨⟨(R Z773 u77 77),Z4115,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u32 Z1581 32),Z5167,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2364 48),(R Z5954 u70 70),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3259,(R (R Z6916 u70 70) u74 74),Z3259,Z3259⟩⟩,⟨⟨Z1025,Z4617,Z1025,Z1025⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5363,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u113 Z2552 113),(R Z6156 u71 71),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3443,(R Z7246 u74 74),Z3443,Z3443⟩⟩,⟨⟨(R u96 Z1245 96),Z4887,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2030,Z5612,Z2030,Z2030⟩,⟨Z2821,Z6362,Z2821,Z2821⟩,⟨Z3642,Z7492,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z3652,(R (R Z7514 u37 37) u101 101),Z159⟩,⟨(R Z1275 u9 9),Z4905,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R u48 Z2041 48),Z5620,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z2835 u115 115) u117 117),Z6374,(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3857,Z7821,(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1426 32),Z5064,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2228,Z5767,Z2228,Z2228⟩,⟨(R Z3049 u115 115),(R (R Z6606 u37 37) u101 101),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4147,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1602 96),Z5176,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2385 112),(R Z5970 u77 77),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6960 u70 70),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1034,Z4641,Z1034,Z1034⟩,⟨Z1825,Z5372,Z1825,Z1825⟩,⟨(R u122 (R u113 Z2557 113) 122),(R Z6170 u74 74),(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩,⟨Z3456,(R Z7255 u74 74),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z262,Z3704,(R (R Z7580 u37 37) u101 101),Z262⟩,⟨Z1328,Z4930,Z1328,Z1328⟩,⟨Z2083,Z5661,Z2083,Z2083⟩,⟨(R u122 (R u113 Z2921 113) 122),Z6446,(R u122 (R u113 Z2921 113) 122),(R u122 (R u113 Z2921 113) 122)⟩⟩,⟨⟨Z580,Z3878,Z580,Z580⟩,⟨Z1476,Z5101,Z1476,Z1476⟩,⟨(R u48 Z2249 48),Z5811,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3109,Z6648,Z3109,Z3109⟩⟩,⟨⟨Z922,Z4237,Z922,Z922⟩,⟨(R u96 Z1643 96),Z5217,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2411 48),Z6022,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3325,(R Z7057 u71 71),Z3325,Z3325⟩⟩,⟨⟨(R Z1116 u21 21),Z4719,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1856,Z5417,Z1856,Z1856⟩,⟨(R Z2675 u115 115),(R Z6218 u74 74),(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3506,(R Z7292 u74 74),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z356,Z3762,(R (R Z7710 u37 37) u101 101),Z356⟩,⟨Z1375,Z5001,Z1375,Z1375⟩,⟨Z2145,Z5715,Z2145,Z2145⟩,⟨(R u122 Z2984 122),(R (R Z6540 u37 37) u101 101),(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z3989,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1521 32),Z5127,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2287 112),Z5834,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3155 u117 117),(R Z6748 u74 74),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4337,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5261,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2466 48),(R (R (R Z6070 u37 37) u70 70) u101 101),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3375,(R Z7124 u71 71),Z3375,Z3375⟩⟩,⟨⟨Z1173,Z4758,Z1173,Z1173⟩,⟨(R Z1945 u37 37),Z5535,(R Z1945 u37 37),(R Z1945 u37 37)⟩,⟨Z2750,Z6274,Z2750,Z2750⟩,⟨Z3559,(R (R Z7362 u37 37) u101 101),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z471,Z3813,(R (R Z7797 u37 37) u101 101),Z471⟩,⟨Z1404,Z5040,Z1404,Z1404⟩,⟨Z2197,Z5741,Z2197,Z2197⟩,⟨Z3005,Z6574,Z3005,Z3005⟩⟩,⟨⟨Z736,Z4047,Z736,Z736⟩,⟨(R u96 Z1560 96),Z5147,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R (R Z2346 u77 77) u101 101),Z5867,(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨Z3223,(R (R Z6856 u37 37) u101 101),Z3223,Z3223⟩⟩,⟨⟨Z1011,Z4507,Z1011,Z1011⟩,⟨(R (R Z1763 u66 66) u97 97),Z5296,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u112 Z2484 112),(R Z6130 u71 71),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3422,(R Z7187 u74 74),Z3422,Z3422⟩⟩,⟨⟨(R u32 Z1218 32),Z4799,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z1998 u37 37),Z5583,(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨(R Z2784 u117 117),(R Z6322 u77 77),(R Z2784 u117 117),(R Z2784 u117 117)⟩,⟨Z3615,(R Z7439 u77 77),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3658,(R (R Z7531 u37 37) u101 101),(R (R Z164 u2 2) u3 3)⟩,⟨Z1281,Z4911,Z1281,Z1281⟩,⟨(R u48 Z2048 48),Z5632,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2840,Z6410,Z2840,Z2840⟩⟩,⟨⟨Z557,Z3861,Z557,Z557⟩,⟨(R u96 Z1440 96),Z5068,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2232,Z5781,Z2232,Z2232⟩,⟨Z3060,(R (R Z6615 u37 37) u101 101),Z3060,Z3060⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4171,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1606 96),Z5183,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2389 112),Z5986,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R Z6993 u37 37) u70 70) u101 101),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1039,Z4673,Z1039,Z1039⟩,⟨Z1834,Z5386,Z1834,Z1834⟩,⟨Z2646,(R Z6190 u74 74),Z2646,Z2646⟩,⟨Z3465,(R (R (R Z7265 u37 37) u74 74) u101 101),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3715,(R (R Z7605 u37 37) u101 101),(R (R Z269 u2 2) u5 5)⟩,⟨Z1335,Z4946,Z1335,Z1335⟩,⟨(R (R Z2109 u9 9) u57 57),Z5681,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R u113 Z2930 113),(R (R Z6502 u37 37) u101 101),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z612 u74 74),Z3882,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1485,Z5110,Z1485,Z1485⟩,⟨(R u48 Z2259 48),Z5815,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3119,Z6670,Z3119,Z3119⟩⟩,⟨⟨(R Z931 u81 81),Z4247,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1647 96),Z5229,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2431 112),(R (R Z6036 u70 70) u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3331,(R (R (R (R Z7074 u37 37) u71 71) u77 77) u101 101),Z3331,Z3331⟩⟩,⟨⟨(R u85 Z1122 85),Z4731,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1866,Z5478,Z1866,Z1866⟩,⟨(R Z2679 u115 115),Z6238,(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3527,Z7311,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z366,Z3767,(R (R Z7742 u37 37) u101 101),Z366⟩,⟨Z1382,Z5014,Z1382,Z1382⟩,⟨(R Z2159 u58 58),Z5723,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u122 Z2988 122),Z6544,(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z679,Z4013,Z679,Z679⟩,⟨(R u32 Z1531 32),Z5133,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2308,Z5848,Z2308,Z2308⟩,⟨Z3167,(R (R Z6771 u37 37) u101 101),Z3167,Z3167⟩⟩,⟨⟨Z990,Z4367,Z990,Z990⟩,⟨Z1723,Z5265,Z1723,Z1723⟩,⟨(R u112 Z2472 112),(R Z6084 u70 70),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3385,(R (R (R Z7146 u37 37) u71 71) u101 101),Z3385,Z3385⟩⟩,⟨⟨(R u85 Z1185 85),Z4768,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1967,Z5541,Z1967,Z1967⟩,⟨(R Z2759 u50 50),Z6292,(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3564,(R (R Z7373 u37 37) u101 101),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R (R Z480 u2 2) u9 9),Z3824,(R (R Z7802 u37 37) u101 101),(R (R Z480 u2 2) u9 9)⟩,⟨Z1408,Z5046,Z1408,Z1408⟩,⟨Z2204,Z5745,Z2204,Z2204⟩,⟨(R (R Z3023 u51 51) u57 57),Z6582,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z740,Z4059,Z740,Z740⟩,⟨(R u32 Z1574 32),Z5155,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2351 48),Z5871,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3234,(R (R Z6861 u37 37) u101 101),Z3234,Z3234⟩⟩,⟨⟨Z1017,Z4519,Z1017,Z1017⟩,⟨(R (R Z1789 u3 3) u51 51),Z5305,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u49 Z2501 49),(R (R (R Z6138 u37 37) u71 71) u101 101),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3430,(R (R (R Z7207 u37 37) u74 74) u101 101),Z3430,Z3430⟩⟩,⟨⟨(R u96 Z1232 96),Z4848,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2020,Z5589,Z2020,Z2020⟩,⟨Z2795,(R Z6342 u77 77),Z2795,Z2795⟩,⟨Z3619,(R (R (R Z7453 u37 37) u77 77) u101 101),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨Z186,Z3677,(R (R Z7540 u37 37) u101 101),Z186⟩,⟨(R (R Z1301 u73 73) u81 81),Z4916,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u112 Z2064 112),Z5641,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2866,(R (R Z6420 u37 37) u101 101),Z2866,Z2866⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z3866,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1450 96),Z5072,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2237,Z5787,Z2237,Z2237⟩,⟨(R Z3075 u58 58),(R (R Z6624 u37 37) u101 101),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4193,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u32 Z1628 32),Z5189,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2403 48),(R (R Z5998 u37 37) u101 101),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3317,(R (R (R Z7011 u37 37) u70 70) u101 101),Z3317,Z3317⟩⟩,⟨⟨(R u85 (R u69 Z1071 69) 85),Z4697,(R u85 (R u69 Z1071 69) 85),(R u85 (R u69 Z1071 69) 85)⟩,⟨Z1846,Z5394,Z1846,Z1846⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6200 u74 74),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3493,(R (R (R Z7270 u37 37) u74 74) u101 101),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z309,Z3733,(R (R Z7610 u37 37) u101 101),Z309⟩,⟨(R u122 Z1342 122),Z4981,(R u122 Z1342 122),(R u122 Z1342 122)⟩,⟨(R (R Z2133 u73 73) u97 97),Z5697,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R u113 Z2937 113),Z6512,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z617 u74 74),Z3886,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u85 Z1501 85),Z5116,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2273 112),Z5825,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3131 u57 57),Z6686,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z936,Z4259,Z936,Z936⟩,⟨(R u96 Z1651 96),Z5238,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2435 112),(R (R Z6044 u70 70) u77 77),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3339,(R Z7088 u71 71),Z3339,Z3339⟩⟩,⟨⟨Z1134,Z4740,Z1134,Z1134⟩,⟨Z1870,Z5505,Z1870,Z1870⟩,⟨(R (R Z2705 u21 21) u37 37),Z6250,(R (R Z2705 u21 21) u37 37),(R (R Z2705 u21 21) u37 37)⟩,⟨Z3534,Z7319,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z377,Z3774,(R (R Z7747 u37 37) u101 101),Z377⟩,⟨Z1394,Z5020,Z1394,Z1394⟩,⟨(R u122 Z2168 122),Z5727,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u122 Z2992 122),Z6552,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z697,Z4023,Z697,Z697⟩,⟨(R u32 Z1535 32),Z5139,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2317 u37 37),Z5856,(R Z2317 u37 37),(R Z2317 u37 37)⟩,⟨Z3182,Z6799,Z3182,Z3182⟩⟩,⟨⟨Z995,Z4405,Z995,Z995⟩,⟨(R (R Z1737 u2 2) u50 50),Z5272,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u112 Z2476 112),(R (R Z6110 u71 71) u77 77),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3394,(R (R (R Z7151 u37 37) u71 71) u101 101),Z3394,Z3394⟩⟩,⟨⟨(R Z1199 u71 71),Z4774,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R (R Z1974 u70 70) u101 101),Z5558,(R (R Z1974 u70 70) u101 101),(R (R Z1974 u70 70) u101 101)⟩,⟨Z2775,(R Z6300 u77 77),Z2775,Z2775⟩,⟨Z3574,(R Z7401 u77 77),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z512,Z3829,(R (R Z7807 u37 37) u101 101),Z512⟩,⟨Z1412,Z5056,Z1412,Z1412⟩,⟨Z2212,Z5749,Z2212,Z2212⟩,⟨Z3031,Z6596,Z3031,Z3031⟩⟩,⟨⟨Z749,Z4103,Z749,Z749⟩,⟨(R u32 Z1578 32),Z5160,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2361 48),(R Z5887 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3252,(R (R (R (R Z6893 u37 37) u70 70) u71 71) u101 101),Z3252,Z3252⟩⟩,⟨⟨Z1022,Z4601,Z1022,Z1022⟩,⟨(R (R Z1813 u67 67) u97 97),Z5339,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u113 Z2549 113),(R Z6146 u71 71),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3436,(R Z7238 u74 74),Z3436,Z3436⟩⟩,⟨⟨(R u96 Z1241 96),Z4868,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2027 u71 71) u101 101),Z5603,(R (R Z2027 u71 71) u101 101),(R (R Z2027 u71 71) u101 101)⟩,⟨Z2807,Z6351,Z2807,Z2807⟩,⟨Z3635,(R (R (R Z7464 u37 37) u77 77) u101 101),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3697,(R (R Z7545 u37 37) u101 101),(R (R Z190 u66 66) u67 67)⟩,⟨(R (R Z1306 u73 73) u81 81),Z4923,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u112 Z2071 112),Z5649,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2888,Z6432,Z2888,Z2888⟩⟩,⟨⟨Z567,Z3874,Z567,Z567⟩,⟨(R u96 Z1457 96),Z5087,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2241,Z5805,Z2241,Z2241⟩,⟨Z3103,(R (R Z6628 u37 37) u101 101),Z3103,Z3103⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4221,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u32 Z1636 32),Z5197,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2407 48),Z6008,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3321,(R Z7025 u70 70),Z3321,Z3321⟩⟩,⟨⟨Z1095,Z4707,Z1095,Z1095⟩,⟨Z1851,Z5413,Z1851,Z1851⟩,⟨Z2671,(R Z6210 u74 74),Z2671,Z2671⟩,⟨Z3500,(R Z7281 u74 74),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3758,(R (R Z7705 u37 37) u101 101),(R (R Z323 u3 3) u5 5)⟩,⟨Z1360,Z4986,Z1360,Z1360⟩,⟨Z2138,Z5707,Z2138,Z2138⟩,⟨(R u122 Z2978 122),Z6534,(R u122 Z2978 122),(R u122 Z2978 122)⟩⟩,⟨⟨Z634,Z3979,Z634,Z634⟩,⟨(R u85 Z1510 85),Z5121,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u112 Z2280 112),Z5829,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3141,Z6710,Z3141,Z3141⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4299,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u96 Z1655 96),Z5253,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2457 48),(R Z6058 u70 70),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3355,(R Z7103 u71 71),Z3355,Z3355⟩⟩,⟨⟨Z1167,Z4752,Z1167,Z1167⟩,⟨Z1941,Z5526,Z1941,Z1941⟩,⟨Z2738,(R (R Z6264 u37 37) u101 101),Z2738,Z2738⟩,⟨Z3540,Z7348,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R (R Z401 u70 70) u71 71),Z3800,(R (R Z7771 u37 37) u101 101),(R (R Z401 u70 70) u71 71)⟩,⟨Z1400,Z5027,Z1400,Z1400⟩,⟨(R Z2184 u74 74),Z5733,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R u122 Z2996 122),Z6566,(R u122 Z2996 122),(R u122 Z2996 122)⟩⟩,⟨⟨(R (R Z721 u70 70) u77 77),Z4033,(R (R Z721 u70 70) u77 77),(R (R Z721 u70 70) u77 77)⟩,⟨(R u96 Z1556 96),Z5143,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2342 u101 101),Z5863,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨(R u122 Z3202 122),Z6834,(R u122 Z3202 122),(R u122 Z3202 122)⟩⟩,⟨⟨Z999,Z4471,Z999,Z999⟩,⟨(R Z1759 u97 97),Z5288,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2480 112),(R Z6119 u71 71),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3412,(R (R (R Z7180 u37 37) u74 74) u101 101),Z3412,Z3412⟩⟩,⟨⟨(R u32 Z1210 32),Z4788,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1984,Z5574,Z1984,Z1984⟩,⟨Z2780,(R (R (R Z6317 u37 37) u77 77) u101 101),Z2780,Z2780⟩,⟨Z3589,(R Z7412 u77 77),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z531,Z3852,(R (R Z7813 u37 37) u101 101),Z531⟩,⟨(R u32 Z1419 32),Z5060,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2219,Z5759,Z2219,Z2219⟩,⟨Z3038,(R (R Z6602 u37 37) u101 101),Z3038,Z3038⟩⟩,⟨⟨(R (R Z774 u71 71) u77 77),Z4119,(R (R Z774 u71 71) u77 77),(R (R Z774 u71 71) u77 77)⟩,⟨(R u32 Z1582 32),Z5168,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2375 112),(R Z5956 u70 70),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3260,(R (R (R (R Z6938 u37 37) u70 70) u77 77) u101 101),Z3260,Z3260⟩⟩,⟨⟨Z1027,Z4619,Z1027,Z1027⟩,⟨Z1818,Z5368,Z1818,Z1818⟩,⟨(R u122 (R u113 Z2553 113) 122),(R Z6162 u71 71),(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩,⟨Z3445,(R (R (R Z7249 u37 37) u74 74) u101 101),Z3445,Z3445⟩⟩,⟨⟨(R u96 Z1247 96),Z4900,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2032 48),Z5615,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2822,Z6366,Z2822,Z2822⟩,⟨Z3644,(R (R Z7493 u37 37) u101 101),Z3644,Z3644⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32498 ok32498)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s21414 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 88521021014036) (lf 2113540) (lf 2113540)) (node (lf 7583703057) (lf 76970780409868) (lf 7583703057) (lf 7583703057)) (node (lf 122060489244826) (lf 84670583586842) (lf 122060489244826) (lf 122060489244826)) (lf 3277175)) (node (node (lf 25840603766799) (lf 141298385240102) (lf 25840603766799) (lf 25840603766799)) (node (lf 12617998490) (lf 78073513197582) (lf 12617998490) (lf 12617998490)) (node (lf 1679533) (lf 134151559266342) (lf 1679533) (lf 1679533)) (lf 9372026936926361485336)) (node (node (lf 101715094462601) (lf 639585921796259848) (lf 101715094462601) (lf 101715094462601)) (node (lf 1646665) (lf 7919190036) (lf 1646665) (lf 1646665)) (node (lf 2105593) (lf 108859839332422) (lf 2105593) (lf 2105593)) (lf 9372026945722454507560)) (node (node (lf 99517413499013) (lf 74774710140936) (lf 99517413499013) (lf 99517413499013)) (node (lf 1744981) (lf 82471291338774) (lf 1744981) (lf 1744981)) (lf 3391789) (lf 9372026965513663807564))) (node (node (node (lf 1122313) (lf 17247977492) (lf 1122313) (lf 1122313)) (node (lf 1387141674337476628) (lf 76974002192396) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 14832738461) (lf 11006820394) (lf 14832738461) (lf 14832738461)) (lf 3375485)) (node (node (lf 26939175854093) (lf 10805133362) (lf 26939175854093) (lf 26939175854093)) (node (lf 4228341807) (lf 78073245319182) (lf 4228341807) (lf 4228341807)) (node (lf 1974449) (lf 7919255594) (lf 1974449) (lf 1974449)) (lf 6862963500321660567580)) (node (node (lf 120407060603027) (lf 675614713715015688) (lf 120407060603027) (lf 120407060603027)) (node (lf 5167996941) (lf 8187887636) (lf 5167996941) (lf 5167996941)) (lf 3514795) (lf 9371864819434403758126)) (node (node (lf 1384489) (lf 639588120819515404) (lf 1384489) (lf 1384489)) (node (lf 47834326425623) (lf 134150485917718) (lf 47834326425623) (lf 47834326425623)) (lf 3522881) (lf 88519813005320))) (node (node (node (lf 900803498022609028) (lf 88521021210650) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 105015642742935) (lf 1098960781980123150) (lf 105015642742935) (lf 105015642742935)) (node (lf 778329) (lf 11006820426) (lf 778329) (lf 778329)) (lf 6346391609265000529936)) (node (node (lf 46732801155093) (lf 17247879242) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564857) (lf 747682203089190932) (lf 1564857) (lf 1564857)) (node (lf 13872528070710259286072) (lf 16375463978) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 8043735265026314502172)) (node (node (lf 85837127663781805736230924) (lf 945846090828759048) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 122059751022790) (lf 747687708163620886) (lf 122059751022790) (lf 122059751022790)) (lf 3277077) (lf 8043618185729653817398)) (node (node (lf 6789194545579406164104) (lf 675616913275142156) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5973401685) (lf 7748380193164053757978) (lf 5973401685) (lf 5973401685)) (lf 3391821) (lf 88520081440780))) (node (node (node (lf 112709673787531) (lf 11007172682) (lf 112709673787531) (lf 112709673787531)) (node (lf 16711622839) (lf 90169483935758) (lf 16711622839) (lf 16711622839)) (node (lf 1712289) (lf 91267384295462) (lf 1712289) (lf 1712289)) (lf 9371864802941729341456)) (node (node (lf 118208171548823) (lf 5239505895649074839560) (lf 118208171548823) (lf 118208171548823)) (node (lf 5167980549) (lf 11006820372) (lf 5167980549) (lf 5167980549)) (node (lf 1711438235534327868) (lf 8187887666) (lf 1711438235534327868) (lf 1711438235534327868)) (lf 8043618172535514284062)) (node (node (lf 122606218043535) (lf 74774173007880) (lf 122606218043535) (lf 122606218043535)) (node (lf 16174948553) (lf 1098969578610147350) (lf 16174948553) (lf 16174948553)) (lf 3359007) (lf 9371864826031473524794)) (node (node (lf 34637770743847) (lf 747674507313201164) (lf 34637770743847) (lf 34637770743847)) (node (lf 67626206978131) (lf 134150753763354) (lf 67626206978131) (lf 67626206978131)) (lf 3490145) (lf 88520215658510)))) (node (node (node (node (lf 9799024772) (lf 10804936724) (lf 9799024772) (lf 9799024772)) (node (lf 11879686313) (lf 76973733199884) (lf 11879686313) (lf 11879686313)) (node (lf 6241869853) (lf 91270471565350) (lf 6241869853) (lf 6241869853)) (lf 3408249)) (node (node (lf 1216014782356914191) (lf 10805133354) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 4094124061) (lf 78072707956750) (lf 4094124061) (lf 4094124061)) (node (lf 16980222125) (lf 945847189132427302) (lf 16980222125) (lf 16980222125)) (lf 6641539521041959993372)) (node (node (lf 972878685320454280) (lf 90169080446984) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 14027399367) (lf 115454224252948) (lf 14027399367) (lf 14027399367)) (node (lf 3219847) (lf 7919747146) (lf 3219847) (lf 3219847)) (lf 8043618180232095678508)) (node (node (lf 98967322140804) (lf 945830696726446088) (lf 98967322140804) (lf 98967322140804)) (node (lf 134705007206611) (lf 82470754664470) (lf 134705007206611) (lf 134705007206611)) (lf 3195187) (lf 9372026969911710318676))) (node (node (node (lf 9740205143287027277828) (lf 88520752709654) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 134153036562613) (lf 78068144308238) (lf 134153036562613) (lf 134153036562613)) (node (lf 6376087583) (lf 115459727441970) (lf 6376087583) (lf 6376087583)) (lf 3473789)) (node (node (lf 82209907429036952849055752) (lf 10805428274) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8523341879) (lf 693636807732150292) (lf 8523341879) (lf 8523341879)) (node (lf 139104664330421) (lf 108859033698346) (lf 139104664330421) (lf 139104664330421)) (lf 6862999529118679597084)) (node (node (lf 8043492070650799079562) (lf 738675010411118600) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14832738445) (lf 16375463956) (lf 14832738445) (lf 14832738445)) (lf 3211529) (lf 9298140893534214635566)) (node (node (lf 10920724719606218145800) (lf 90169348882444) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 103367511432038939215151126) (lf 90170288652314) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3342661) (lf 74769609531400))) (node (node (node (lf 9597722763) (lf 1157540563290570778) (lf 9597722763) (lf 9597722763)) (node (lf 101167352037526) (lf 693632411296284686) (lf 101167352037526) (lf 101167352037526)) (node (lf 1827037) (lf 115459727769682) (lf 1827037) (lf 1827037)) (lf 7600833256674315042832)) (node (node (lf 10182981059645284720644) (lf 8658042954) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1548473) (lf 84667361607700) (lf 1548473) (lf 1548473)) (node (lf 69827377979483) (lf 16375562282) (lf 69827377979483) (lf 69827377979483)) (lf 9371927859933582409756)) (node (node (lf 1302559) (lf 747672307753074696) (lf 1302559) (lf 1302559)) (node (lf 122059683840142) (lf 90170020413462) (lf 122059683840142) (lf 122059683840142)) (lf 3326231) (lf 9298077847537477845046)) (node (node (lf 163831125229611) (lf 6125012663782550487052) (lf 163831125229611) (lf 163831125229611)) (node (lf 5973286937) (lf 84665751126042) (lf 5973286937) (lf 5973286937)) (lf 3227987) (lf 725164211797442572))) (node (node (node (lf 95118293082253) (lf 17248321658) (lf 95118293082253) (lf 95118293082253)) (node (lf 1531963) (lf 747675608435441678) (lf 1531963) (lf 1531963)) (node (lf 16174882985) (lf 945847186716246054) (lf 16174882985) (lf 16174882985)) (lf 9372026932528314974224)) (node (node (lf 118209782210711) (lf 6124949611188743929864) (lf 118209782210711) (lf 118209782210711)) (node (lf 630789) (lf 891803990382395412) (lf 630789) (lf 630789)) (node (lf 69827243728991) (lf 115456908869682) (lf 69827243728991) (lf 69827243728991)) (lf 9371783745845017919518)) (node (node (lf 8191210140627843072142) (lf 891787497708077064) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 50033618231379) (lf 891795194289405974) (lf 50033618231379) (lf 50033618231379)) (lf 3211559) (lf 9371900854828492554298)) (node (node (lf 61026049777679) (lf 747674511339733004) (lf 61026049777679) (lf 61026049777679)) (node (lf 67626072694859) (lf 1098987171064889370) (lf 67626072694859) (lf 67626072694859)) (lf 3244399) (lf 78068144414734)))) (node (node (node (node (lf 73733) (lf 115454224113684) (lf 73733) (lf 73733)) (node (lf 1378133375436881971) (lf 891789700221157388) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 8389369933) (lf 91270471925798) (lf 8389369933) (lf 8389369933)) (lf 3506553)) (node (node (lf 113811198713999) (lf 10805428266) (lf 113811198713999) (lf 113811198713999)) (node (lf 4094009373) (lf 891790799732785166) (lf 4094009373) (lf 4094009373)) (node (lf 62129856700463) (lf 134151559626790) (lf 62129856700463) (lf 62129856700463)) (lf 7822131141761518780444)) (node (node (lf 50031738724379) (lf 891787497707831304) (lf 50031738724379) (lf 50031738724379)) (node (lf 972891882211819656) (lf 8187691028) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 3285391) (lf 115456909099090) (lf 3285391) (lf 3285391)) (lf 7600878309163263246382)) (node (node (lf 1324087980348211239) (lf 134149546393608) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 134155184283858) (lf 945838392502534166) (lf 134155184283858) (lf 134155184283858)) (lf 3326259) (lf 9372026973210245202010))) (node (node (node (lf 110510650499205) (lf 141297311399958) (lf 110510650499205) (lf 110510650499205)) (node (lf 34638307680295) (lf 134149948211214) (lf 34638307680295) (lf 34638307680295)) (node (lf 14967070935) (lf 11006853170) (lf 14967070935) (lf 14967070935)) (lf 3539327)) (node (node (lf 7674638256168252850312) (lf 108862456283206) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12819292335) (lf 82466727706644) (lf 12819292335) (lf 12819292335)) (node (lf 69827109511255) (lf 115454224449578) (lf 69827109511255) (lf 69827109511255)) (lf 7822257242551085383708)) (node (node (lf 8043618172539877081226) (lf 693629114372014088) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 61028331806791) (lf 738675011350642710) (lf 61028331806791) (lf 61028331806791)) (lf 3244301) (lf 9372080992216517935150)) (node (node (lf 92919941079177) (lf 891789696731086860) (lf 92919941079177) (lf 92919941079177)) (node (lf 122609976631495) (lf 90170289143834) (lf 122609976631495) (lf 122609976631495)) (lf 3293511) (lf 1157540562082611208))) (node (node (node (lf 24740957921293) (lf 141297579900954) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825639465) (lf 747687707626749966) (lf 3825639465) (lf 3825639465)) (node (lf 1826977) (lf 16375906426) (lf 1826977) (lf 1826977)) (lf 8043591143241168617488)) (node (node (lf 47830836387863) (lf 10805493870) (lf 47830836387863) (lf 47830836387863)) (node (lf 1515697) (lf 84670582833172) (lf 1515697) (lf 1515697)) (node (lf 1702429936701104218) (lf 108859033698354) (lf 1702429936701104218) (lf 1702429936701104218)) (lf 6862963501421172195358)) (node (node (lf 52231030431771) (lf 7748380183268449107976) (lf 52231030431771) (lf 52231030431771)) (node (lf 5436448841) (lf 90170020773910) (lf 5436448841) (lf 5436448841)) (lf 3244315) (lf 9371900852629469298742)) (node (node (lf 11068316686594672508940) (lf 1098962980869193740) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 16711885015) (lf 84669777657882) (lf 16711885015) (lf 16711885015)) (lf 3424597) (lf 88520081686540))) (node (node (node (lf 112710479093893) (lf 891803996489564198) (lf 112710479093893) (lf 112710479093893)) (node (lf 32439015923739) (lf 747675611388231694) (lf 32439015923739) (lf 32439015923739)) (node (lf 16107765928) (lf 91267652796454) (lf 16107765928) (lf 16107765928)) (lf 8043483061248158040088)) (node (node (lf 963870386419859607) (lf 7748263089678137262088) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 47834058006599) (lf 91267384262676) (lf 47834058006599) (lf 47834058006599)) (node (lf 140754602934462) (lf 16375529522) (lf 140754602934462) (lf 140754602934462)) (lf 8855419026968287068190)) (node (node (lf 270361) (lf 74774709944328) (lf 270361) (lf 270361)) (node (lf 185823505596499) (lf 134150485262358) (lf 185823505596499) (lf 185823505596499)) (lf 3326247) (lf 9371927876426256826426)) (node (node (lf 104465417232550) (lf 891789696731267084) (lf 104465417232550) (lf 104465417232550)) (node (lf 104576584825608357357895706) (lf 134150753959962) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3408241) (lf 891801246435426318)))) (node (node (node (node (lf 9463472261) (lf 17248976916) (lf 9463472261) (lf 9463472261)) (node (lf 1482805) (lf 945832895749701644) (lf 1482805) (lf 1482805)) (node (lf 14832853149) (lf 11006459946) (lf 14832853149) (lf 14832853149)) (lf 3244411)) (node (node (lf 927837191354318991) (lf 17247977514) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12685107357) (lf 78073513459726) (lf 12685107357) (lf 12685107357)) (node (lf 1648386740299874350) (lf 4966465578) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 9297870667660967264284)) (node (node (lf 1270064576834273307) (lf 74774709698568) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 181424653697099) (lf 108859839004692) (lf 181424653697099) (lf 181424653697099)) (lf 3350935) (lf 8043618181331607306286)) (node (node (lf 100067236446375) (lf 639588115719241740) (lf 100067236446375) (lf 100067236446375)) (node (lf 65426915254343) (lf 134150485819414) (lf 65426915254343) (lf 65426915254343)) (lf 3408193) (lf 9372081032898448162936))) (node (node (node (lf 110511187435657) (lf 88520753365014) (lf 110511187435657) (lf 110511187435657)) (node (lf 65424633258007) (lf 675618012249899022) (lf 65424633258007) (lf 65424633258007)) (node (lf 17114587351) (lf 108862657970246) (lf 17114587351) (lf 17114587351)) (lf 6420169578360718196752)) (node (node (lf 14161240211) (lf 108859839004705) (lf 14161240211) (lf 14161240211)) (node (lf 516145) (lf 82470754238484) (lf 516145) (lf 516145)) (node (lf 1684415537923153974) (lf 8187887658) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 9297996768450533867548)) (node (node (lf 51129237069845) (lf 90169080627208) (lf 51129237069845) (lf 51129237069845)) (node (lf 61028197523471) (lf 693636810953408534) (lf 61028197523471) (lf 61028197523471)) (lf 3408145) (lf 9371864822732938641460)) (node (node (lf 11342766217) (lf 76974001389580) (lf 11342766217) (lf 11342766217)) (node (lf 999917878962176150) (lf 747682203357724698) (lf 999917878962176150) (lf 999917878962176150)) (lf 3244363) (lf 88519813808136))) (node (node (node (lf 9887797112474236461060) (lf 11006197793) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 8120639529) (lf 90169483542542) (lf 8120639529) (lf 8120639529)) (node (lf 1810593) (lf 91264431505446) (lf 1810593) (lf 1810593)) (lf 8043618164838932889616)) (node (node (lf 1252047979033116695) (lf 17248977014) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 2105521) (lf 108862657576980) (lf 2105521) (lf 2105521)) (node (lf 2072701) (lf 115454224449586) (lf 2072701) (lf 2072701)) (lf 6862999530218191224862)) (node (node (lf 87421577519247) (lf 74770146476040) (lf 87421577519247) (lf 87421577519247)) (node (lf 7583965201) (lf 7305658333195195957270) (lf 7583965201) (lf 7583965201)) (lf 3375389) (lf 9372080996614564446262)) (node (node (lf 11611185293) (lf 945846091097194508) (lf 11611185293) (lf 11611185293)) (node (lf 16711885001) (lf 891797393312727066) (lf 16711885001) (lf 16711885001)) (lf 3375457) (lf 88520082178060))) (node (node (node (lf 7527046286980976582794) (lf 91270270533670) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 104466222637210) (lf 78070291972110) (lf 104466222637210) (lf 104466222637210)) (node (lf 1974477) (lf 891803993603883046) (lf 1974477) (lf 1974477)) (lf 7600842268271616311320)) (node (node (lf 48929945329673) (lf 639585916695986184) (lf 48929945329673) (lf 48929945329673)) (node (lf 118211393167559) (lf 4966400020) (lf 118211393167559) (lf 118211393167559)) (node (lf 1056889) (lf 108859839037510) (lf 1056889) (lf 1056889)) (lf 9372026940224896368670)) (node (node (lf 1319065) (lf 891787500929466376) (lf 1319065) (lf 1319065)) (node (lf 981902380739747986) (lf 82468338548758) (lf 981902380739747986) (lf 981902380739747986)) (lf 3244331) (lf 9372081006510169096264)) (node (node (lf 3288702993) (lf 134149814173708) (lf 3288702993) (lf 3288702993)) (node (lf 999920078253867162) (lf 945840592331096090) (lf 999920078253867162) (lf 999920078253867162)) (lf 3506545) (lf 141296774529038))))) (node (node (node (node (node (lf 1138821) (lf 2818842644) (lf 1138821) (lf 1138821)) (node (lf 11879702701) (lf 945832893065084940) (lf 11879702701) (lf 11879702701)) (node (lf 6241869909) (lf 91270471303206) (lf 6241869909) (lf 6241869909)) (lf 3309943)) (node (node (lf 43432789811215) (lf 108856349114401) (lf 43432789811215) (lf 43432789811215)) (node (lf 12752216218) (lf 891790796242960398) (lf 12752216218) (lf 12752216218)) (node (lf 16980517069) (lf 91267384557606) (lf 16980517069) (lf 16980517069)) (lf 9372080980121890029592)) (node (node (lf 972865490711134344) (lf 639585922064695304) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4899528713) (lf 8187625492) (lf 4899528713) (lf 4899528713)) (node (lf 2105585) (lf 108859839397958) (lf 2105585) (lf 2105585)) (lf 9372080988917983051816)) (node (node (lf 810742502202318980) (lf 74774978576392) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 5704933397) (lf 82471559774230) (lf 5704933397) (lf 5704933397)) (lf 3457325) (lf 9372062994310682837068))) (node (node (node (lf 22541666230281) (lf 141298251251734) (lf 22541666230281) (lf 22541666230281)) (node (lf 134702591025317) (lf 693632409685622798) (lf 134702591025317) (lf 134702591025317)) (node (lf 6376087639) (lf 11006853162) (lf 6376087639) (lf 6376087639)) (lf 3391869)) (node (node (lf 26939175854089) (lf 115454224252961) (lf 26939175854089) (lf 26939175854089)) (node (lf 4228341791) (lf 78073513754638) (lf 4228341791) (lf 4228341791)) (node (lf 139104933028053) (lf 8187691050) (lf 139104933028053) (lf 139104933028053)) (lf 8043555121041219354652)) (node (node (lf 102814874558603) (lf 675614714251886600) (lf 102814874558603) (lf 102814874558603)) (node (lf 5436448781) (lf 115456103563284) (lf 5436448781) (lf 5436448781)) (lf 3547567) (lf 8043708253324154880046)) (node (node (lf 26940786663433) (lf 639588121087950860) (lf 26940786663433) (lf 26940786663433)) (node (lf 65426781003799) (lf 82471560331286) (lf 65426781003799) (lf 65426781003799)) (lf 3547567) (lf 141296371138568))) (node (node (node (lf 900812294115631236) (lf 891801247240732698) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 855785096552431766) (lf 675618017350172686) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 761937) (lf 11006853194) (lf 761937) (lf 761937)) (lf 6862900443329807499280)) (node (node (lf 46732801187861) (lf 10805493834) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564849) (lf 84665214124052) (lf 1564849) (lf 1564849)) (node (lf 1693423836756377656) (lf 7919747114) (lf 1693423836756377656) (lf 1693423836756377656)) (lf 8855419025868775440412)) (node (node (lf 121506572230797) (lf 90169081184264) (lf 121506572230797) (lf 121506572230797)) (node (lf 114363102445710) (lf 90170020151318) (lf 114363102445710) (lf 114363102445710)) (lf 3211543) (lf 9297996782744185028662)) (node (node (lf 1342104577880981547) (lf 675616917301673996) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 5973401673) (lf 747682207921127450) (lf 5973401673) (lf 5973401673)) (lf 3457359) (lf 141296639574028))) (node (node (node (lf 86321394720901) (lf 17248321646) (lf 86321394720901) (lf 86321394720901)) (node (lf 12416622761) (lf 747675606287958030) (lf 12416622761) (lf 12416622761)) (node (lf 9445732885817342951584) (lf 91267652730918) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 8043735258429244735504)) (node (node (lf 118209782161559) (lf 630578715964833800) (lf 118209782161559) (lf 118209782161559)) (node (lf 696393) (lf 11006853140) (lf 696393) (lf 696393)) (node (lf 16980549853) (lf 115456103563314) (lf 16980549853) (lf 16980549853)) (lf 8855274911780210950174)) (node (node (lf 8191075032088930599054) (lf 134149545738248) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 14027399313) (lf 747680009434742806) (lf 14027399313) (lf 14027399313)) (lf 3408159) (lf 8043708259921224646714)) (node (node (lf 25841409253391) (lf 7305658327697637818380) (lf 25841409253391) (lf 25841409253391)) (node (lf 67626206978123) (lf 84670314594330) (lf 67626206978123) (lf 67626206978123)) (lf 3514795) (lf 141296773791758)))) (node (node (node (node (lf 1089541) (lf 17247387668) (lf 1089541) (lf 1089541)) (node (lf 11879686289) (lf 76974001635340) (lf 11879686289) (lf 11879686289)) (node (lf 6241820749) (lf 945847192219435046) (lf 6241820749) (lf 6241820749)) (lf 3424633)) (node (node (lf 1216014783430656015) (lf 115459526115370) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 8389107771) (lf 78073244827662) (lf 8389107771) (lf 8389107771)) (node (lf 138554572898476) (lf 945847189400862758) (lf 138554572898476) (lf 138554572898476)) (lf 6862900449926877265948)) (node (node (lf 1269787) (lf 747672307484491784) (lf 1269787) (lf 1269787)) (node (lf 114912455614601) (lf 7382384660) (lf 114912455614601) (lf 114912455614601)) (node (lf 3227907) (lf 8188182602) (lf 3227907) (lf 3227907)) (lf 9371783753541599313964)) (node (node (lf 98967590576260) (lf 134149546295304) (lf 98967590576260) (lf 98967590576260)) (node (lf 120960776315090) (lf 134150485524502) (lf 120960776315090) (lf 120960776315090)) (lf 3227955) (lf 9372081013107238862932))) (node (node (node (lf 9740205152083120300036) (lf 88520752775190) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1098981675520925860) (lf 78068681179150) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 8523604055) (lf 11006754866) (lf 8523604055) (lf 8523604055)) (lf 3506557)) (node (node (lf 79724190736521) (lf 17247879218) (lf 79724190736521) (lf 79724190736521)) (node (lf 8523341855) (lf 90170019987476) (lf 8523341855) (lf 8523341855)) (node (lf 138555110105300) (lf 134153706717226) (lf 138555110105300) (lf 138555110105300)) (lf 8043591149838238384156)) (node (node (lf 8043618172539944263826) (lf 6125012661583527231496) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 120960239378572) (lf 7919747092) (lf 120960239378572) (lf 120960239378572)) (lf 3260681) (lf 9371927869829187059758)) (node (node (lf 1333096279248805896) (lf 747674506507747340) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 119311441748167) (lf 891802896508174362) (lf 119311441748167) (lf 119311441748167)) (lf 3211591) (lf 88519813185544))) (node (node (node (lf 10403029131) (lf 88521021702170) (lf 10403029131) (lf 10403029131)) (node (lf 855785096552431766) (lf 7748326143371455447054) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1827033) (lf 16375906414) (lf 1827033) (lf 1827033)) (lf 7600842263873569800208)) (node (node (lf 10182981059645553156100) (lf 141301337931858) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1548465) (lf 945840589646282772) (lf 1548465) (lf 1548465)) (node (lf 69827377979451) (lf 8188248106) (lf 69827377979451) (lf 69827377979451)) (lf 9372026939125384740892)) (node (node (lf 17044242358287) (lf 747672308289945608) (lf 17044242358287) (lf 17044242358287)) (node (lf 5436465229) (lf 945846091768283158) (lf 5436465229) (lf 5436465229)) (lf 3408153) (lf 9371864823832450269238)) (node (node (lf 1417261) (lf 693631311247785996) (lf 1417261) (lf 1417261)) (node (lf 8120901657) (lf 891797393312661530) (lf 8120901657) (lf 8120901657)) (lf 3277139) (lf 747686058225090572))) (node (node (node (lf 112710479126669) (lf 91270269976614) (lf 112710479126669) (lf 112710479126669)) (node (lf 67624059232283) (lf 7748380186566983991310) (lf 67624059232283) (lf 67624059232283)) (node (lf 16711753897) (lf 91266847490086) (lf 16711753897) (lf 16711753897)) (lf 9372080975723843518480)) (node (node (lf 819742003801809042) (lf 630578717441228808) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 696325) (lf 91264431472660) (lf 696325) (lf 696325)) (node (lf 115457138711704186634616894) (lf 16375463986) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 8043699237328807100446)) (node (node (lf 1318945) (lf 74771757154312) (lf 1318945) (lf 1318945)) (node (lf 1522266157846528083) (lf 82468338483222) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 3227943) (lf 8855419042361449857082)) (node (node (lf 97318524477583) (lf 747674511876603916) (lf 97318524477583) (lf 97318524477583)) (node (lf 50033349713947) (lf 891797396802551834) (lf 50033349713947) (lf 50033349713947)) (lf 3285391) (lf 88520215838734)))) (node (node (node (node (lf 1409392645) (lf 115459526115348) (lf 1409392645) (lf 1409392645)) (node (lf 168228903354419) (lf 76973196525580) (lf 168228903354419) (lf 168228903354419)) (node (lf 8389369885) (lf 91270471958566) (lf 8389369885) (lf 8389369885)) (lf 3187075)) (node (node (lf 783713206245908618) (lf 17247879210) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8389107757) (lf 945833992576909326) (lf 8389107757) (lf 8389107757)) (node (lf 69826438094895) (lf 134151559659558) (lf 69826438094895) (lf 69826438094895)) (lf 8043492070646436053020)) (node (node (lf 50031738740763) (lf 74771756908552) (lf 50031738740763) (lf 50031738740763)) (node (lf 50033081294923) (lf 108856617779220) (lf 50033081294923) (lf 50033081294923)) (node (lf 3293443) (lf 115456909164626) (lf 3293443) (lf 3293443)) (lf 9297978763947629002798)) (node (node (lf 161631296618535) (lf 74774978936840) (lf 161631296618535) (lf 161631296618535)) (node (lf 134155184308437) (lf 1098993767866318870) (lf 134155184308437) (lf 134155184308437)) (lf 3391797) (lf 9372081016405773746266))) (node (node (node (lf 92919001325701) (lf 141303619960854) (lf 92919001325701) (lf 92919001325701)) (node (lf 65425170161715) (lf 78073513017358) (lf 65425170161715) (lf 65425170161715)) (node (lf 14967070927) (lf 108862657609798) (lf 14967070927) (lf 14967070927)) (lf 6862873421732043227152)) (node (node (lf 7674638256168252833928) (lf 141300532330566) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819292319) (lf 891795194289242132) (lf 12819292319) (lf 12819292319)) (node (lf 69827109511223) (lf 7382581290) (lf 69827109511223) (lf 69827109511223)) (lf 8043618171436002656284)) (node (node (lf 1286173) (lf 693629116787933192) (lf 1286173) (lf 1286173)) (node (lf 61028197556295) (lf 6125012669280108625942) (lf 61028197556295) (lf 61028197556295)) (lf 3211535) (lf 9371765743541136310324)) (node (node (lf 11342766245) (lf 76970780164108) (lf 11342766245) (lf 11342766245)) (node (lf 122609976631447) (lf 134151425703962) (lf 122609976631447) (lf 122609976631447)) (lf 3342663) (lf 88519813742600))) (node (node (node (lf 42333143965709) (lf 88521021800474) (lf 42333143965709) (lf 42333143965709)) (node (lf 3825639449) (lf 90169483280398) (lf 3825639449) (lf 3825639449)) (node (lf 1810649) (lf 11006853238) (lf 1810649) (lf 1810649)) (lf 9371765723749927010320)) (node (node (lf 47832447000599) (lf 17247944814) (lf 47832447000599) (lf 47832447000599)) (node (lf 1515681) (lf 91270471270420) (lf 1515681) (lf 1515681)) (node (lf 1702429936701104186) (lf 134153706717234) (lf 1702429936701104186) (lf 1702429936701104186)) (lf 8043555122140730982430)) (node (node (lf 86441664369572614550798358) (lf 747672312316477448) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 7583965261) (lf 90170020806678) (lf 7583965261) (lf 7583965261)) (lf 3277083) (lf 9150566945342316298294)) (node (node (lf 1351112876781576204) (lf 693631316616495116) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 14564384921) (lf 134150753697818) (lf 14564384921) (lf 14564384921)) (lf 3424599) (lf 891801246301208588))) (node (node (node (lf 6346382602072256233604) (lf 91264431472673) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 67623924949035) (lf 747675611656667150) (lf 67623924949035) (lf 67623924949035)) (node (lf 16644636840) (lf 891803990651093030) (lf 16644636840) (lf 16644636840)) (lf 6862900447727854010392)) (node (node (lf 963870386419851410) (lf 630578722004631560) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 179225630408775) (lf 91267652698132) (lf 179225630408775) (lf 179225630408775)) (node (lf 2105473) (lf 16375562290) (lf 2105473) (lf 2105473)) (lf 9150566932148176764958)) (node (node (lf 270353) (lf 74774978379784) (lf 270353) (lf 270353)) (node (lf 120410953392339) (lf 82471291273238) (lf 120410953392339) (lf 120410953392339)) (lf 3506473) (lf 9372026955618059157562)) (node (node (lf 104465417232526) (lf 76970780344332) (lf 104465417232526) (lf 104465417232526)) (node (lf 121510733439131) (lf 84670314790938) (lf 121510733439131) (lf 121510733439131)) (lf 3441009) (lf 88520216100878)))) (node (node (node (node (lf 11074084997) (lf 8187551764) (lf 11074084997) (lf 11074084997)) (node (lf 31339638579221) (lf 134149814730764) (lf 31339638579221) (lf 31339638579221)) (node (lf 14832804045) (lf 115459727441962) (lf 14832804045) (lf 14832804045)) (lf 3277179)) (node (node (lf 927837191354310794) (lf 108856349179937) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12685058221) (lf 945833994456023054) (lf 12685058221) (lf 12685058221)) (node (lf 1974385) (lf 115454224252970) (lf 1974385) (lf 1974385)) (lf 9371657643955939688476)) (node (node (lf 1270064576834289691) (lf 74774978134024) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 181425459003467) (lf 115454224449556) (lf 181425459003467) (lf 181425459003467)) (lf 3416479) (lf 8855274920576303972398)) (node (node (lf 11678318759) (lf 639588117866725388) (lf 11678318759) (lf 11678318759)) (node (lf 65426915254295) (lf 82471291830294) (lf 65426915254295) (lf 65426915254295)) (lf 3440961) (lf 725156514947497992))) (node (node (node (lf 110512261177481) (lf 141297311498262) (lf 110512261177481) (lf 110512261177481)) (node (lf 65424633159703) (lf 675618012786769934) (lf 65424633159703) (lf 65424633159703)) (node (lf 14967038111) (lf 108862658003014) (lf 14967038111) (lf 14967038111)) (lf 6862891436130552741904)) (node (node (lf 15944596496389) (lf 108862456676422) (lf 15944596496389) (lf 15944596496389)) (node (lf 499761) (lf 82471291109396) (lf 499761) (lf 499761)) (node (lf 1684412239320891446) (lf 115456103563306) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 9371783744745506291740)) (node (node (lf 33537051025421) (lf 90169080692744) (lf 33537051025421) (lf 33537051025421)) (node (lf 100949364644900102929465358) (lf 693636813369327638) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 3440913) (lf 9372026952319524274228)) (node (node (lf 11879653541) (lf 738672811656265740) (lf 11879653541) (lf 11879653541)) (node (lf 972895731106496662) (lf 747682203894595610) (lf 972895731106496662) (lf 972895731106496662)) (lf 3260747) (lf 88519813840904))) (node (node (node (lf 9887797121270329483268) (lf 11007172658) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8120639513) (lf 90169483837454) (lf 8120639513) (lf 8120639513)) (node (lf 2105561) (lf 945847186716180518) (lf 2105561) (lf 2105561)) (lf 9297996761853464100880)) (node (node (lf 87421443301523) (lf 16375881850) (lf 87421443301523) (lf 87421443301523)) (node (lf 2105505) (lf 11006459924) (lf 2105505) (lf 2105505)) (node (lf 1711438235534573660) (lf 7382581298) (lf 1711438235534573660) (lf 1711438235534573660)) (lf 8043591150937750011934)) (node (node (lf 105014032031895) (lf 891787497708011528) (lf 105014032031895) (lf 105014032031895)) (node (lf 14027448521) (lf 747680006481952790) (lf 14027448521) (lf 14027448521)) (lf 3391773) (lf 7822320309438543102010)) (node (node (lf 846773498580074636) (lf 90169349619724) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14564270233) (lf 84667361804314) (lf 14564270233) (lf 14564270233)) (lf 3408225) (lf 141296640311308))) (node (node (node (lf 7527046286980775231620) (lf 141298385141798) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12752224443) (lf 945833992576647182) (lf 12752224443) (lf 12752224443)) (node (lf 1974445) (lf 891803993872318502) (lf 1974445) (lf 1974445)) (lf 9371765728147973521432)) (node (node (lf 84628054252200188107210772) (lf 639585918843469832) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 13826064583) (lf 115454224187412) (lf 13826064583) (lf 13826064583)) (node (lf 1056881) (lf 1098993771087544390) (lf 1056881) (lf 1056881)) (lf 9372080983420424912926)) (node (node (lf 1319057) (lf 891787501197901832) (lf 1319057) (lf 1319057)) (node (lf 117661972979858) (lf 945838390623223830) (lf 117661972979858) (lf 117661972979858)) (lf 3260715) (lf 9371873843126332932172)) (node (node (lf 7583703085) (lf 76973733134348) (lf 7583703085) (lf 7583703085)) (node (lf 999920078253867162) (lf 134150754254874) (lf 999920078253867162) (lf 999920078253867162)) (lf 3539313) (lf 141303619895310))))) (node (node (node (node (node (lf 1204357) (lf 10804871188) (lf 1204357) (lf 1204357)) (node (lf 11879702673) (lf 76973196328972) (lf 11879702673) (lf 11879702673)) (node (lf 6241869901) (lf 91270471368742) (lf 6241869901) (lf 6241869901)) (lf 3342711)) (node (node (lf 43433863553039) (lf 108862456250410) (lf 43433863553039) (lf 43433863553039)) (node (lf 4094124085) (lf 78070292037646) (lf 4094124085) (lf 4094124085)) (node (lf 16980517037) (lf 91267652993062) (lf 16980517037) (lf 16980517037)) (lf 6198817663272125448220)) (node (node (lf 972878685320454294) (lf 675614712372822024) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 5436416009) (lf 108856349179924) (lf 5436416009) (lf 5436416009)) (node (lf 3162371) (lf 115456640434250) (lf 3162371) (lf 3162371)) (lf 9371765739143089799212)) (node (node (lf 98967590600869) (lf 945830695921139720) (lf 98967590600869) (lf 98967590600869)) (node (lf 12544200349672429731860) (lf 891795194558070806) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3506477) (lf 9372081008709192351820))) (node (node (node (lf 40133852274697) (lf 747686058896179222) (lf 40133852274697) (lf 40133852274697)) (node (lf 134702859460773) (lf 90169483100174) (lf 134702859460773) (lf 134702859460773)) (node (lf 6376087631) (lf 108862657577010) (lf 6376087631) (lf 6376087631)) (lf 3416479)) (node (node (lf 82209907429036952849072140) (lf 115459526115378) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8523341883) (lf 134149949014030) (lf 8523341883) (lf 8523341883)) (node (lf 139104933028021) (lf 108856617779242) (lf 139104933028021) (lf 139104933028021)) (lf 9297933718055750565916)) (node (node (lf 120407194820747) (lf 675614715862499336) (lf 120407194820747) (lf 120407194820747)) (node (lf 6241755149) (lf 115456640434196) (lf 6241755149) (lf 6241755149)) (lf 3383707) (lf 9298086850338686091310)) (node (node (lf 31338833174537) (lf 675616911396077580) (lf 31338833174537) (lf 31338833174537)) (node (lf 65427317907527) (lf 747687708432056346) (lf 65427317907527) (lf 65427317907527)) (lf 3178821) (lf 725162012505718792))) (node (node (node (lf 900812294652502148) (lf 88521021407258) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 104465954168998) (lf 675618017618608142) (lf 104465954168998) (lf 104465954168998)) (node (lf 729169) (lf 115459727671378) (lf 729169) (lf 729169)) (lf 8043492064049366286352)) (node (node (lf 10182836931263069331460) (lf 17247944778) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1564833) (lf 84665750994964) (lf 1564833) (lf 1564833)) (node (lf 16712114361) (lf 8188182570) (lf 16712114361) (lf 16712114361)) (lf 9150566931048665137180)) (node (node (lf 990895282853224602) (lf 90169081249800) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 122059751022734) (lf 90170020216854) (lf 122059751022734) (lf 122059751022734)) (lf 3277079) (lf 9371783759039157452854)) (node (node (lf 163830319906859) (lf 675616917838544908) (lf 163830319906859) (lf 163830319906859)) (node (lf 8120901719) (lf 747682208457998362) (lf 8120901719) (lf 8120901719)) (lf 3162451) (lf 725162012774154252))) (node (node (node (lf 95117487743109) (lf 17248977060) (lf 95117487743109) (lf 95117487743109)) (node (lf 12416524441) (lf 747675606824828942) (lf 12416524441) (lf 12416524441)) (node (lf 16712081609) (lf 891803990382493734) (lf 16712081609) (lf 16712081609)) (lf 9298140877041540218896)) (node (node (lf 100615985488019) (lf 5534653800828964536328) (lf 100615985488019) (lf 100615985488019)) (node (lf 598021) (lf 91262283989012) (lf 598021) (lf 598021)) (node (lf 1153060609204125884) (lf 134154512121906) (lf 1153060609204125884) (lf 1153060609204125884)) (lf 9150422816960100646942)) (node (node (lf 8191210140627843104918) (lf 74774709878792) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16174948497) (lf 747680009703178262) (lf 16174948497) (lf 16174948497)) (lf 3522847) (lf 9371873833230728282170)) (node (node (lf 61026049810471) (lf 747674508923813900) (lf 61026049810471) (lf 61026049810471)) (node (lf 67626206978075) (lf 84670583029786) (lf 67626206978075) (lf 67626206978075)) (lf 3539297) (lf 725162012908371982)))) (node (node (node (node (lf 872488965) (lf 108862456250388) (lf 872488965) (lf 872488965)) (node (lf 16174686353) (lf 891789699415851020) (lf 16174686353) (lf 16174686353)) (node (lf 8389369941) (lf 91270471860262) (lf 8389369941) (lf 8389369941)) (lf 3449251)) (node (node (lf 1216014783430770703) (lf 115457378631722) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 4094074909) (lf 78073513263118) (lf 4094074909) (lf 4094074909)) (node (lf 69826572574799) (lf 91267384852518) (lf 69826572574799) (lf 69826572574799)) (lf 7526983236581629083676)) (node (node (lf 32437673631771) (lf 74769609424904) (lf 32437673631771) (lf 32437673631771)) (node (lf 14564270279) (lf 16374972436) (lf 14564270279) (lf 14564270279)) (node (lf 3252619) (lf 8188248138) (lf 3252619) (lf 3252619)) (lf 9372026947921477763116)) (node (node (lf 1368103) (lf 74774710435848) (lf 1368103) (lf 1368103)) (node (lf 1098999269854716114) (lf 82471291535382) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 3277107) (lf 9372026971011221946454))) (node (node (node (lf 9740205152083657170948) (lf 141297310908438) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1499191) (lf 78070291791886) (lf 1499191) (lf 1499191)) (node (lf 6376054815) (lf 16375906354) (lf 6376054815) (lf 6376054815)) (lf 3383707)) (node (node (lf 114908697043081) (lf 17248976946) (lf 114908697043081) (lf 114908697043081)) (node (lf 12819325111) (lf 747680004065902612) (lf 12819325111) (lf 12819325111)) (node (lf 138555110105268) (lf 108859570569258) (lf 138555110105268) (lf 138555110105268)) (lf 9371765730346996776988)) (node (node (lf 8043618172539944263818) (lf 693629112224530440) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1695823) (lf 8188182548) (lf 1695823) (lf 1695823)) (lf 3326217) (lf 9372026949020989390894)) (node (node (lf 97318121824421) (lf 76968632680460) (lf 97318121824421) (lf 97318121824421)) (node (lf 119311441748119) (lf 90170288848922) (lf 119311441748119) (lf 119311441748119)) (lf 3227975) (lf 891801246032773128))) (node (node (node (lf 10403045515) (lf 141297579835418) (lf 10403045515) (lf 10403045515)) (node (lf 104465886920854) (lf 1098962981003411470) (lf 104465886920854) (lf 104465886920854)) (node (lf 1827025) (lf 11006820462) (lf 1827025) (lf 1827025)) (lf 8855220860888101011472)) (node (node (lf 1237015) (lf 16375881838) (lf 1237015) (lf 1237015)) (node (lf 1548449) (lf 84669777526804) (lf 1548449) (lf 1548449)) (node (lf 68727731871803) (lf 108856617779250) (lf 68727731871803) (lf 68727731871803)) (lf 9372080982320913285148)) (node (node (lf 52228882915351) (lf 7305658325498614562824) (lf 52228882915351) (lf 52228882915351)) (node (lf 7583965263) (lf 90170020708374) (lf 7583965263) (lf 7583965263)) (lf 3424537) (lf 7822347328837284118582)) (node (node (lf 26941055131661) (lf 693631311784656908) (lf 26941055131661) (lf 26941055131661)) (node (lf 14564384981) (lf 84667361738778) (lf 14564384981) (lf 14564384981)) (lf 3293523) (lf 76968632786956))) (node (node (node (lf 112711552868493) (lf 141298384584742) (lf 112711552868493) (lf 112711552868493)) (node (lf 34638576115755) (lf 747675610851360782) (lf 34638576115755) (lf 34638576115755)) (node (lf 16644964552) (lf 134151559069734) (lf 16644964552) (lf 16644964552)) (lf 5829873772398985314328)) (node (node (lf 963857191877664914) (lf 630578717978099720) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1459212463857270788) (lf 945847186716147732) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 115457138711701987074490430) (lf 7919747122) (lf 115457138711701987074490430) (lf 115457138711701987074490430)) (lf 8855364983772758523934)) (node (node (lf 270367) (lf 945830694041829384) (lf 270367) (lf 270367)) (node (lf 185823237144659) (lf 945838390623158294) (lf 185823237144659) (lf 185823237144659)) (lf 3260711) (lf 9150566947541339553850)) (node (node (lf 105015105872015) (lf 747674512145039372) (lf 105015105872015) (lf 105015105872015)) (node (lf 67626072694811) (lf 945840589646675994) (lf 67626072694811) (lf 67626072694811)) (lf 3309935) (lf 141296773971982)))) (node (node (node (node (lf 106501) (lf 115457378631700) (lf 106501) (lf 106501)) (node (lf 168229171789875) (lf 76974001831948) (lf 168229171789875) (lf 168229171789875)) (node (lf 14832853205) (lf 11006263338) (lf 14832853205) (lf 14832853205)) (lf 3195259)) (node (node (lf 927828394321764490) (lf 17248976938) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8389107741) (lf 78072708153358) (lf 8389107741) (lf 8389107741)) (node (lf 1648386740367253550) (lf 91267653353510) (lf 1648386740367253550) (lf 1648386740367253550)) (lf 8855148809891132719132)) (node (node (lf 1270046982769180699) (lf 945830694041583624) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1486237360290627659) (lf 108859033698324) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 3318163) (lf 16375562350) (lf 3318163) (lf 3318163)) (lf 9371765740242601426990)) (node (node (lf 161631833489447) (lf 738668413609689100) (lf 161631833489447) (lf 161631833489447)) (node (lf 1761367) (lf 945838393039405078) (lf 1761367) (lf 1761367)) (lf 3359031) (lf 9372063014101892137072))) (node (node (node (lf 110511187370117) (lf 88520753332246) (lf 110511187370117) (lf 110511187370117)) (node (lf 30239992635415) (lf 738672811790483470) (lf 30239992635415) (lf 30239992635415)) (node (lf 14967070879) (lf 945864784405479494) (lf 14967070879) (lf 14967070879)) (lf 8043465042451602014224)) (node (node (lf 10403111059) (lf 108862456578118) (lf 10403111059) (lf 10403111059)) (node (lf 17114325175) (lf 82468338319380) (lf 17114325175) (lf 17114325175)) (node (lf 66528440148023) (lf 16375169066) (lf 66528440148023) (lf 66528440148023)) (lf 8855274910680699322396)) (node (node (lf 15944730714125) (lf 693629117593239560) (lf 15944730714125) (lf 15944730714125)) (node (lf 43435743043599) (lf 693636808805924886) (lf 43435743043599) (lf 43435743043599)) (lf 3244303) (lf 8043618184630142189620)) (node (node (lf 11879653543) (lf 945832893064839180) (lf 11879653543) (lf 11879653543)) (node (lf 118211661586583) (lf 90170289209370) (lf 118211661586583) (lf 118211661586583)) (lf 3162443) (lf 141296371875848))) (node (node (node (lf 42334217707533) (lf 141297579933722) (lf 42334217707533) (lf 42334217707533)) (node (lf 8120639541) (lf 90169483345934) (lf 8120639541) (lf 8120639541)) (node (lf 1810641) (lf 91262820892710) (lf 1810641) (lf 1810641)) (lf 7527109330774125920272)) (node (node (lf 1252030385236410391) (lf 17247977582) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 2105529) (lf 11006197780) (lf 2105529) (lf 2105529)) (node (lf 1702428837122097210) (lf 108859570569266) (lf 1702428837122097210) (lf 1702428837122097210)) (lf 7600842271570151194654)) (node (node (lf 86441664369572614550798350) (lf 747672312853348360) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 5436448785) (lf 747680004334469142) (lf 5436448785) (lf 5436448785)) (lf 3293467) (lf 9298140897932261146678)) (node (node (lf 11879686309) (lf 90169349062668) (lf 11879686309) (lf 11879686309)) (node (lf 14564368585) (lf 84670314528794) (lf 14564368585) (lf 14564368585)) (lf 3391835) (lf 945832893064945676))) (node (node (node (lf 7526974222789667537028) (lf 91270270238758) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 67623924949019) (lf 78068681359374) (lf 67623924949019) (lf 67623924949019)) (node (lf 136355549610152) (lf 7748524314949199642662) (lf 136355549610152) (lf 136355549610152)) (lf 8043492068447412797464)) (node (node (lf 1253401) (lf 630578722541502472) (lf 1253401) (lf 1253401)) (node (lf 179226167279687) (lf 3355787284) (lf 179226167279687) (lf 179226167279687)) (node (lf 1056895) (lf 8188248114) (lf 1056895) (lf 1056895)) (lf 9298140884738121613342)) (node (node (lf 1319071) (lf 891787500392595464) (lf 1319071) (lf 1319071)) (node (lf 118211795902611) (lf 82471559708694) (lf 118211795902611) (lf 118211795902611)) (lf 3522857) (lf 9372080998813587701818)) (node (node (lf 855780697969049742) (lf 945832893065019404) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 122610245066907) (lf 84670583226394) (lf 122610245066907) (lf 122610245066907)) (lf 3457393) (lf 141296774234126)))) (node (node (node (node (lf 11074117765) (lf 10805526548) (lf 11074117765) (lf 11074117765)) (node (lf 33538661834773) (lf 76973733691404) (lf 33538661834773) (lf 33538661834773)) (node (lf 16980353237) (lf 11006754858) (lf 16980353237) (lf 16980353237)) (lf 3309947)) (node (node (lf 1187857) (lf 108862456250418) (lf 1187857) (lf 1187857)) (node (lf 12685058205) (lf 1098993767329447950) (lf 12685058205) (lf 12685058205)) (node (lf 1657395039200477232) (lf 7382384682) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 6862945485923151052828)) (node (node (lf 87421711769747) (lf 738672811387830280) (lf 87421711769747) (lf 87421711769747)) (node (lf 181425459019851) (lf 7382581268) (lf 181425459019851) (lf 181425459019851)) (lf 3449251) (lf 9297996778346138517550)) (node (node (lf 12215189671) (lf 7748272099076415275020) (lf 12215189671) (lf 12215189671)) (node (lf 52232641470535) (lf 82471560265750) (lf 52232641470535) (lf 52232641470535)) (lf 3473729) (lf 1157502079175065608))) (node (node (node (lf 110512261243017) (lf 90170759266330) (lf 110512261243017) (lf 110512261243017)) (node (lf 93696104730989123407757334) (lf 675618014397382670) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 17114587343) (lf 115459727441994) (lf 17114587343) (lf 17114587343)) (lf 7600761199080276983824)) (node (node (lf 29139004497941) (lf 108860309192774) (lf 29139004497941) (lf 29139004497941)) (node (lf 96718788214909369626001440) (lf 82471559544852) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1684415537855774774) (lf 115456640434218) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 8043699236229295472668)) (node (node (lf 51129237069837) (lf 891802895300214792) (lf 51129237069837) (lf 51129237069837)) (node (lf 114912858267791) (lf 693636813906198550) (lf 114912858267791) (lf 114912858267791)) (lf 3490065) (lf 9372080995515052818484)) (node (node (lf 12416524453) (lf 6124994649384040972300) (lf 12416524453) (lf 12416524453)) (node (lf 999917878962077846) (lf 7305658335394219212826) (lf 999917878962077846) (lf 999917878962077846)) (lf 3293515) (lf 141296371974152))) (node (node (node (lf 9887797121271134789636) (lf 108862658322502) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 12416639157) (lf 134151425605646) (lf 12416639157) (lf 12416639157)) (node (lf 1777825) (lf 91266847424550) (lf 1777825) (lf 1777825)) (lf 9371783738148436525072)) (node (node (lf 100615582834835) (lf 17248977018) (lf 100615582834835) (lf 100615582834835)) (node (lf 9445588753034933305504) (lf 115459727441940) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1711438235534573628) (lf 16375169074) (lf 1711438235534573628) (lf 1711438235534573628)) (lf 7527109338470707314718)) (node (node (lf 105014032031887) (lf 74771757088776) (lf 105014032031887) (lf 105014032031887)) (node (lf 14027448465) (lf 7748380190965030502422) (lf 14027448465) (lf 14027448465)) (lf 3473693) (lf 8043681238323460374586)) (node (node (lf 1433647) (lf 90169349718028) (lf 1433647) (lf 1433647)) (node (lf 16711884953) (lf 945840589646479386) (lf 16711884953) (lf 16711884953)) (lf 3440993) (lf 141303619878924))) (node (node (node (lf 7527046286980976582788) (lf 141303620091942) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 104466222637210) (lf 78072707891214) (lf 104466222637210) (lf 104466222637210)) (node (lf 2072781) (lf 945847186716442662) (lf 2072781) (lf 2072781)) (lf 8043618169236979400728)) (node (node (lf 84628054252200188107210760) (lf 7748272096877392019464) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 14362935495) (lf 7382319124) (lf 14362935495) (lf 14362935495)) (node (lf 2105599) (lf 945864781586907206) (lf 2105599) (lf 2105599)) (lf 9371765736944066543656)) (node (node (lf 99517413531813) (lf 945830694042025992) (lf 99517413531813) (lf 99517413531813)) (node (lf 119860996235410) (lf 82470754467862) (lf 119860996235410) (lf 119860996235410)) (lf 3309867) (lf 9371900864724097204300)) (node (node (lf 3288670225) (lf 76974001569804) (lf 3288670225) (lf 3288670225)) (node (lf 122060556427418) (lf 84670315085850) (lf 122060556427418) (lf 122060556427418)) (lf 3211639) (lf 141296774627342))))) (node (node (node (node (node (lf 1204363) (lf 17247322132) (lf 1204363) (lf 1204363)) (node (lf 16174686383) (lf 134149814239244) (lf 16174686383) (lf 16174686383)) (node (lf 8389369947) (lf 891803996690890790) (lf 8389369947) (lf 8389369947)) (lf 3375481)) (node (node (lf 43433863667727) (lf 4966400033) (lf 43433863667727) (lf 43433863667727)) (node (lf 4094124077) (lf 945833992576712718) (lf 4094124077) (lf 4094124077)) (node (lf 16174915757) (lf 945847188595556390) (lf 16174915757) (lf 16174915757)) (lf 6346391615862070296604)) (node (node (lf 7969822190145161576584) (lf 693629111150739464) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 5973286921) (lf 4966465556) (lf 5973286921) (lf 5973286921)) (node (lf 3195139) (lf 115456908869706) (lf 3195139) (lf 3195139)) (lf 7527109346167288709164)) (node (node (lf 94569275629700) (lf 945830696458010632) (lf 94569275629700) (lf 94569275629700)) (node (lf 134704738771155) (lf 891795197779296278) (lf 134704738771155) (lf 134704738771155)) (lf 3162419) (lf 9372081009808703979598))) (node (node (node (lf 40134926082057) (lf 1157516373765963798) (lf 40134926082057) (lf 40134926082057)) (node (lf 103366442524836) (lf 747675606019375118) (lf 103366442524836) (lf 103366442524836)) (node (lf 8523604059) (lf 11006459954) (lf 8523604059) (lf 8523604059)) (lf 3441021)) (node (node (lf 82209907429036952849072136) (lf 115457378631730) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4228309023) (lf 78073513820174) (lf 4228309023) (lf 4228309023)) (node (lf 136905641074869) (lf 945864778902454314) (lf 136905641074869) (lf 136905641074869)) (lf 7600842270470639566876)) (node (node (lf 6862900449933387776138) (lf 675614719083724808) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12249052440094493458444) (lf 115456908869652) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 3178761) (lf 9371873826633658515502)) (node (node (lf 1333096279248805926) (lf 693631310173995020) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 65426780905495) (lf 90170288586778) (lf 65426780905495) (lf 65426780905495)) (lf 3293509) (lf 90170759118856))) (node (node (node (lf 900812294652559497) (lf 945844442769276954) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 104465954168982) (lf 693632410759413774) (lf 104465954168982) (lf 104465954168982)) (node (lf 106390194915959185433296928) (lf 115459727736914) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 6420241635954756255760)) (node (node (lf 10182981046451145187332) (lf 10805526602) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 2105535) (lf 891797393312530452) (lf 2105535) (lf 2105535)) (node (lf 1153058410180837560) (lf 16375529514) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 9298140883638609985564)) (node (node (lf 990895282853224588) (lf 90169081282568) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 999913480378695822) (lf 891802896239738902) (lf 999913480378695822) (lf 999913480378695822)) (lf 3293463) (lf 8855355989767643299894)) (node (node (lf 163831125213227) (lf 675616918106980364) (lf 163831125213227) (lf 163831125213227)) (node (lf 8120901705) (lf 747682208726433818) (lf 8120901705) (lf 8120901705)) (lf 3195219) (lf 1157507577001721868))) (node (node (node (lf 112709673787525) (lf 17248321654) (lf 112709673787525) (lf 112709673787525)) (node (lf 16711622809) (lf 7305658328797149446158) (lf 16711622809) (lf 16711622809)) (node (lf 16712081577) (lf 91264431570982) (lf 16712081577) (lf 16712081577)) (lf 9371927853336512643088)) (node (node (lf 118208171532435) (lf 738667313829609480) (lf 118208171532435) (lf 118208171532435)) (node (lf 696397) (lf 91262820859924) (lf 696397) (lf 696397)) (node (lf 69827243729007) (lf 115456640434226) (lf 69827243729007) (lf 69827243729007)) (lf 9297996769550045495326)) (node (node (lf 8191210140627843104910) (lf 74774978314248) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1728595) (lf 82466727870486) (lf 1728595) (lf 1728595)) (lf 3162407) (lf 8043735281518988918842)) (node (node (lf 61026049810447) (lf 7748380185467472363532) (lf 61026049810447) (lf 61026049810447)) (node (lf 67626341195803) (lf 891797393581326362) (lf 67626341195803) (lf 67626341195803)) (lf 3211631) (lf 747686058359308302)))) (node (node (node (node (lf 1409359877) (lf 10805133332) (lf 1409359877) (lf 1409359877)) (node (lf 32439284441139) (lf 891789699952721932) (lf 32439284441139) (lf 32439284441139)) (node (lf 6241820701) (lf 134151560003622) (lf 6241820701) (lf 6241820701)) (lf 3473785)) (node (node (lf 113809185431691) (lf 7382319137) (lf 113809185431691) (lf 113809185431691)) (node (lf 8389107765) (lf 1098987170259582990) (lf 8389107765) (lf 8389107765)) (node (lf 69826572574767) (lf 91267653287974) (lf 69826572574767) (lf 69826572574767)) (lf 7600770212876601507868)) (node (node (lf 50029859676187) (lf 74770146295816) (lf 50029859676187) (lf 50029859676187)) (node (lf 13490512009) (lf 7919255572) (lf 13490512009) (lf 13490512009)) (node (lf 3260675) (lf 115456640663634) (lf 3260675) (lf 3260675)) (lf 9372080991117006307372)) (node (node (lf 30239724216359) (lf 74774978871304) (lf 30239724216359) (lf 30239724216359)) (node (lf 134154915848402) (lf 82471559970838) (lf 134154915848402) (lf 134154915848402)) (lf 3309875) (lf 9372081014206750490710))) (node (node (node (lf 84122371432581) (lf 88520752971798) (lf 84122371432581) (lf 84122371432581)) (node (lf 31339772796967) (lf 78072707710990) (lf 31339772796967) (lf 31339772796967)) (node (lf 8523603999) (lf 11006820402) (lf 8523603999) (lf 8523603999)) (lf 3441023)) (node (node (lf 7674638256168252850316) (lf 17247944754) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12819325103) (lf 82466190835732) (lf 12819325103) (lf 12819325103)) (node (lf 138554908508340) (lf 108859839004714) (lf 138554908508340) (lf 138554908508340)) (lf 7527109337371195686940)) (node (node (lf 8043618171440365453450) (lf 693629112761401352) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 44535523139655) (lf 8188248084) (lf 44535523139655) (lf 44535523139655)) (lf 3178765) (lf 9298276001523035996206)) (node (node (lf 101716168335525) (lf 76969169551372) (lf 101716168335525) (lf 101716168335525)) (node (lf 119311441649815) (lf 945846092036718618) (lf 119311441649815) (lf 119311441649815)) (lf 3260743) (lf 945844441561317384))) (node (node (node (lf 1155085) (lf 141303619993626) (lf 1155085) (lf 1155085)) (node (lf 8120639543) (lf 693632416128122894) (lf 8120639543) (lf 8120639543)) (node (lf 2105567) (lf 11006853230) (lf 2105567) (lf 2105567)) (lf 6862999522521609830416)) (node (node (lf 30238650343447) (lf 17248977006) (lf 30238650343447) (lf 30238650343447)) (node (lf 2105533) (lf 84670314397716) (lf 2105533) (lf 2105533)) (node (lf 69827243499579) (lf 945864778902454322) (lf 69827243499579) (lf 69827243499579)) (lf 8043537107742221467678)) (node (node (lf 52228882915343) (lf 747672309900558344) (lf 52228882915343) (lf 52228882915343)) (node (lf 5436465169) (lf 134151425671190) (lf 5436465169) (lf 5436465169)) (lf 3490073) (lf 8043735279319965663286)) (node (node (lf 33538124898317) (lf 693631313395269644) (lf 33538124898317) (lf 33538124898317)) (node (lf 14564384969) (lf 945840589646413850) (lf 14564384969) (lf 14564384969)) (lf 3342675) (lf 88520081621004))) (node (node (node (lf 95118293049477) (lf 141298384650278) (lf 95118293049477) (lf 95118293049477)) (node (lf 67624193450027) (lf 1098969578073276430) (lf 67624193450027) (lf 67624193450027)) (node (lf 16644964520) (lf 91267384360998) (lf 16644964520) (lf 16644964520)) (lf 6862891440528599253016)) (node (node (lf 963870386017198226) (lf 630578719588712456) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1630279) (lf 91266847391764) (lf 1630279) (lf 1630279)) (node (lf 17181958366) (lf 8188182578) (lf 17181958366) (lf 17181958366)) (lf 9371873817837565493278)) (node (node (lf 270365) (lf 74774173073416) (lf 270365) (lf 270365)) (node (lf 185823505580115) (lf 82470754402326) (lf 185823505580115) (lf 185823505580115)) (lf 3309863) (lf 9298140900131284402234)) (node (node (lf 855780697969049742) (lf 76969169731596) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 67626072629275) (lf 84669777920026) (lf 67626072629275) (lf 67626072629275)) (lf 3342703) (lf 88520215904270)))) (node (node (node (node (lf 172037) (lf 17247879188) (lf 172037) (lf 172037)) (node (lf 168229171806259) (lf 945832894944395276) (lf 168229171806259) (lf 168229171806259)) (node (lf 14832853197) (lf 108862657577002) (lf 14832853197) (lf 14832853197)) (lf 3219847)) (node (node (lf 927837190414786698) (lf 17247944746) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12685107381) (lf 78073245024270) (lf 12685107381) (lf 12685107381)) (node (lf 1648379043718479918) (lf 108856349179946) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 9150296715071022415900)) (node (node (lf 1270064574955225115) (lf 74774172827656) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1486237360290627659) (lf 108859570569236) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 3326211) (lf 8188248174) (lf 3326211) (lf 3326211)) (lf 7600896323561772761134)) (node (node (lf 161631833538599) (lf 6124958620587021942796) (lf 161631833538599) (lf 161631833538599)) (node (lf 48934106587207) (lf 945838393307840534) (lf 48934106587207) (lf 48934106587207)) (lf 3350935) (lf 9372081028500401651824))) (node (node (node (lf 92919001391241) (lf 141297311465494) (lf 92919001391241) (lf 92919001391241)) (node (lf 65424633258023) (lf 6124994650483552600078) (lf 65424633258023) (lf 65424633258023)) (node (lf 14967038159) (lf 108862657904710) (lf 14967038159) (lf 14967038159)) (lf 5829873768000938803216)) (node (node (lf 14161207443) (lf 141300532625478) (lf 14161207443) (lf 14161207443)) (node (lf 12819226783) (lf 945838390622994452) (lf 12819226783) (lf 12819226783)) (node (lf 69826975031351) (lf 7919452202) (lf 69826975031351) (lf 69826975031351)) (lf 9150422815860589019164)) (node (node (lf 33537051025429) (lf 747687707224096776) (lf 33537051025429) (lf 33537051025429)) (node (lf 61028197556239) (lf 693636809342795798) (lf 61028197556239) (lf 61028197556239)) (lf 3375377) (lf 9371783757939645825076)) (node (node (lf 12416524455) (lf 76973196083212) (lf 12416524455) (lf 12416524455)) (node (lf 8191327264458147414166) (lf 90170289242138) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3195211) (lf 141303619846152))) (node (node (node (lf 42334217805837) (lf 141298385584166) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825541145) (lf 891802895702867982) (lf 3825541145) (lf 3825541145)) (node (lf 2105565) (lf 891803990382428198) (lf 2105565) (lf 2105565)) (lf 7822257235954015617040)) (node (node (lf 1252047979033067543) (lf 16375881846) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1450145) (lf 11006263316) (lf 1450145) (lf 1450145)) (node (lf 1702429936633724986) (lf 108859839004722) (lf 1702429936633724986) (lf 1702429936633724986)) (lf 8855220868584682405918)) (node (node (lf 86441664369572614550765582) (lf 747672313121783816) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 5436416017) (lf 747680004871340054) (lf 5436416017) (lf 5436416017)) (lf 3326235) (lf 9372026953419035902006)) (node (node (lf 12684992677) (lf 90169349324812) (lf 12684992677) (lf 12684992677)) (node (lf 14564368537) (lf 84670582964250) (lf 14564368537) (lf 14564368537)) (lf 3318163) (lf 945832896219463692))) (node (node (node (lf 7527046280383705464964) (lf 91268122755110) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 67623924883483) (lf 891790796242894862) (lf 67623924883483) (lf 67623924883483)) (node (lf 2072817) (lf 891803993067012134) (lf 2072817) (lf 2072817)) (lf 6715398552731947221016)) (node (node (lf 13745439023113) (lf 630578722809937928) (lf 13745439023113) (lf 13745439023113)) (node (lf 179226167328839) (lf 108856349114388) (lf 179226167328839) (lf 179226167328839)) (node (lf 1056893) (lf 108859570602054) (lf 1056893) (lf 1056893)) (lf 9371927861033094037534)) (node (node (lf 1319069) (lf 1098987169856929800) (lf 1319069) (lf 1319069)) (node (lf 119861130461395) (lf 891795194289471510) (lf 119861130461395) (lf 119861130461395)) (lf 3195179) (lf 9372026963314640552008)) (node (node (lf 3288719405) (lf 76973196263436) (lf 3288719405) (lf 3288719405)) (node (lf 122060556427474) (lf 945840591525789722) (lf 122060556427474) (lf 122060556427474)) (lf 3482023) (lf 88520216395790)))) (node (node (node (node (lf 90169349832837) (lf 8658042900) (lf 90169349832837) (lf 90169349832837)) (node (lf 11363464596172608782356) (lf 76974002126860) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 14832803997) (lf 16375906346) (lf 14832803997) (lf 14832803997)) (lf 3342715)) (node (node (lf 9346855575561) (lf 108860308766770) (lf 9346855575561) (lf 9346855575561)) (node (lf 4228341815) (lf 945833995261329422) (lf 4228341815) (lf 4228341815)) (node (lf 1974481) (lf 16374972458) (lf 1974481) (lf 1974481)) (lf 8043537106642709839900)) (node (node (lf 102814874558611) (lf 6124994647185017716744) (lf 102814874558611) (lf 102814874558611)) (node (lf 1679437) (lf 7919452180) (lf 1679437) (lf 1679437)) (lf 3482023) (lf 9371783754641110941742)) (node (node (lf 12215238823) (lf 639588120282644492) (lf 12215238823) (lf 12215238823)) (node (lf 65426781003847) (lf 134150485884950) (lf 65426781003847) (lf 65426781003847)) (lf 3506497) (lf 725157614459142152))) (node (node (node (lf 756688309946753156) (lf 88521021145114) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 101717107859607) (lf 675618016813301774) (lf 101717107859607) (lf 101717107859607)) (node (lf 14966972575) (lf 11006754890) (lf 14966972575) (lf 14966972575)) (lf 8043483056850111528976)) (node (node (lf 46731190542357) (lf 10805428298) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564861) (lf 90170288455700) (lf 1564861) (lf 1564861)) (node (lf 2039929) (lf 115456908869674) (lf 2039929) (lf 2039929)) (lf 9371864809538799108124)) (node (node (lf 85837127663781805736280076) (lf 90169080889352) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 122609439662223) (lf 693636814174634006) (lf 122609439662223) (lf 122609439662223)) (lf 3178773) (lf 7822257256844736544822)) (node (node (lf 11342749833) (lf 675616912738271244) (lf 11342749833) (lf 11342749833)) (node (lf 999917328870719638) (lf 747682205505208346) (lf 999917328870719638) (lf 999917328870719638)) (lf 3342667) (lf 725157614727577612))) (node (node (node (lf 95117487743115) (lf 141300533067846) (lf 95117487743115) (lf 95117487743115)) (node (lf 12416639129) (lf 90169483902990) (lf 12416639129) (lf 12416639129)) (node (lf 2105553) (lf 134151559004198) (lf 2105553) (lf 2105553)) (lf 8043681215233716191248)) (node (node (lf 118207768879251) (lf 17247977590) (lf 118207768879251) (lf 118207768879251)) (node (lf 630857) (lf 11006754836) (lf 630857) (lf 630857)) (node (lf 14020102025499227422780) (lf 7919452210) (lf 14020102025499227422780) (lf 14020102025499227422780)) (lf 7822257243650597011486)) (node (node (lf 122606218076303) (lf 945830694041763848) (lf 122606218076303) (lf 122606218076303)) (node (lf 14027432081) (lf 747680008897871894) (lf 14027432081) (lf 14027432081)) (lf 3490077) (lf 8043699252721969889338)) (node (node (lf 26941189349415) (lf 747674506776330252) (lf 26941189349415) (lf 26941189349415)) (node (lf 1794139) (lf 84669777723418) (lf 1794139) (lf 1794139)) (lf 3473761) (lf 88520082276364))) (node (node (node (lf 1171471) (lf 141298385207334) (lf 1171471) (lf 1171471)) (node (lf 104466222637210) (lf 78073244762126) (lf 104466222637210) (lf 104466222637210)) (node (lf 2072749) (lf 91266847686694) (lf 2072749) (lf 2072749)) (lf 9371864807339775852568)) (node (node (lf 84628054252200188107194376) (lf 1098956383530893320) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 14362984647) (lf 16374906900) (lf 14362984647) (lf 14362984647)) (node (lf 2105597) (lf 108859570896966) (lf 2105597) (lf 2105597)) (lf 8043618178033072422952)) (node (node (lf 95119098552453) (lf 74774173270024) (lf 95119098552453) (lf 95119098552453)) (node (lf 119861130453138) (lf 134150485327894) (lf 119861130453138) (lf 119861130453138)) (lf 3326251) (lf 9371927886321861476428)) (node (node (lf 7583703081) (lf 891789696731332620) (lf 7583703081) (lf 7583703081)) (node (lf 120960977617050) (lf 84670583521306) (lf 120960977617050) (lf 120960977617050)) (lf 3252619) (lf 88520752545812))))))
set_option maxRecDepth 524288 in
private def p21414 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x140c3cb8295082605bc16782c7027e1564292856102a60a8c6f34ded89fe13f42818797052a104c0b78457089e0a9c6f6813f0ab214942b0815308520ff43c84ded89fa140c6f5c2cf058e37a60868de784f21dca6f2c45b05b60b5400c81089bc7115c16d82cf1bc202d40a2478388ae0b6c16787829bc30b6c16a845b020922b62f1854e82830a540a047dd915a21f416a82c71066090c3ee4ddf8a0213fc25545d98bb2377631685609bb703fc35f81409bb312f46ebc5890bfb185c2fe4dd58096048a6e9c2d5058e09126e8c05f0011372e1f48dca9a97140427f84fd0f3212d43c74d49888e130c6d385dc919f22bc6a5887e909f140c28081b908dd1f7611a82928f07012c0a24781857a166c28e860b09851dfe279877b8c12130a390c45f05b60b6401d80b28cc3140c28081b308dd06060c0866109fe140c24585010ef605f423741818cc206043b0877b031206cc467889509fa0b6416381f110fa0794390477b89fe140c3ee848a8ec3140427f84ac8d7f156c312854a8cc313fc281848b009e13f43c084f308be113c16c82c70ec21afc034866102e608041ac849d0bf2148429e80a500fe07cc1a28721010a1dea3b0c4fd09fe1e142798457089e0b3c163816f08260a54270862b0a42157c09f810b04fe0ff43b081110efd147e28f85f4830313fc281848b0a0213f43c1878509e6116c16d82d5030201bc35f8019021219fc39cc3cb04b6194a0c0c50109fa1e0c27f878509e6116c22b82db05aa0b3c3ee801b03021ce4084814704aa19fc35f83cb0ca51f7616c82cf03b51d5e281850108de00f4236474b803a0022399c5230ae91c16100835901511bf6100835909391ab614784e08ca70a5420984c309c218242d3c6250c4516062eb85a685270b3c14982d50837140427f8d4910c91036281850109fe117c237817d0836122a149c40d09fa140c3ab84ff0eb213cc02781d90e0a07ec14981d30b02160c28d851f0be218a427084430939103620684fd0a02140c3ab84ff0eb213cc22f845705b60b3c0a386ad08260a5427086230a3617c432984ab0836122c3a5817d06a61bf40ff849c8ca70b3c16a8228881b13f428084ff08ae0b6c16784ad081a20643ee81470ca61ab43998135109d1d4646e889504e622b2206c04f09fa140c3ab84ff0eb213cc22d845710ca076438281fb0526074c2c183930a3e1d44314840d09c1373e195848a8ca713f4167845705b6051c35687dd103204d4329884e8ff7115c16d82cf028d1cce27e845b05b60b5416780b50452041440c8733017a19ea329c4fd08ae0b6c1678819028e1ab4329800910ca13f422d82db05aa354400d8751021202fc33d46538fba13f422f82db05b20b3c3fd804d015e373c0ce8653036201440ed87048ff721f427e82d9058e013444a87fb03de078c38a4dcf8ff613f422f82db05b21edc058809f0ca5373616782c704f9372e1398d5c9b9301340984dc784f604c26bcc3710b9700042e585eb0a1d184e0ac81288acf00ac2b385278c26149a2b8c5711af20bd26dfc2350ad115e61da82fe8a1b140c27f88930916072c0e285790a1a162c6df4dc58172370e02680089b830fa41b74dbf91aa233c28084ff095a08644558dbd84e60852352cdbd05160a1c3524dbd8d420a4c35c4dbb89f20f14211844682470b1c2278166823f048c08f80089b73012c03b4db7853a05dc0a24db58b560bd2697c3d5071904b60f18d2e825704b4003812a8837106c1954db38b320af26d8c57f1af20bca6d7c19f038136b602580729b5709cc10b4da98a4617926d3c51d0c15369631285808bc314842f084469b47160c2fb86288a87185c2a14da198920fac62145938c4a164a6cfc5c90aa317fc2a8420984120a6c0be81da9b3b0cd41794d9b90d621b416e4d99855a09e26cbc5eb0af5201e402880705b934ee18c8d3b038d041e0bc81069b2b16e42e44d938aaa36462eb861c9b1f17fc29a44ed89ea10ac276450985e616ac28485b70631363615e85f50bee1672288c11b0aa614442dd831c9b17172430cc5ff0c31362669d831a9a5f34bc6c24d87857a166428d858103a515162f585448fdb07940f487ec8b63175c2d84d8583c607226c1c0131ad200046c0cd410aa1146628c857e8a2b15f4289c0010a2a144a6bfc31d1a7607226bec5190ae135ee2b882f71af314642d945338c2e14ca2b4c569032d353e11b8d4f1ad935de281850108da11bc18081a105e6064c6bac5b10bae15ba6b9c39f1ae30bdc1b88d6f8b56185c2e345b98bfe16e26b6c237042d35ae09a801300b914fe309853e9ad304d408c4d67846e0e7c6ae4d65842a356c1b745cd8bae17326b1c5eb0b9535860d081949abf07940e24d5d86e2085c6adc5cd0bae163a6acc1e9032d355e11b8d4a9aab04d400980ca8ad315a42848589042d354e06088189aa3116c22b83929a9f065c68f85889a9b084c2c485090ad206526a5c235106d352611384ac8a5f184c2974d478bd616326a2c31b1a8700042dc8d418bfe142a69fc0ab1a7b012404b4d3b8afa34e62eb85bc9a6f0c7469ac2f71a6734ac2db45a58c261692698c1cb038934be2bb85090ad2064a696c049001134ae30b85aa9a5317fc2bc4d27876a0dfa692c1e51a36348e0cb8d218aee347e30b85689a3b0ccc17b4d1b83ca072268cc1e5032d) (ReplayFast.packedGroup 6 0x3f40668357061e0b6c22d844f058e02ac0b486fb02fb03441de878e80c313fc27e85010f3213cc16d845f08b60b5416781090d060d5c03080cd049e1d84188805f02fa0074113417d89fa13fc34182db08b6115c167829f028a1b3405f878b071602dc1da8009047a03b2030c35709fe13f4280879905b60b5422d81090d06096c27983cb0986182c30685f3078a082403082f90f0e00cc1a6876109fe13f427982d5059e089c0be870f03f61272030c4fd09fe0b6c16a845b0212018434143c59bc60d5a030c4ff09fa01821abc5010a0611b215cc25904b61c0c01e8682854f0704104406180c2034e06987588283104c0a0824309c10a3e1da80ec81a713fc27e8d4b01a61e3a127c17104b60f2c29080fa848718ac2f1855e8413140c280846e81a7034c41b40e785aa0b3c07340a381461b2435d81130d35028e05186e9021e1dc20fec38b024b02dc69340e582262152070c457089e0ff206ec5230ac9036e6c6849c8147044408686f6814309dc0e3405f8a06140427f805f0ec2122c104846e80bf115c22f832a8067140c27e845705b60b3c02f8033028e1b2a019c4ff09fa140c3cb85010f2a13cc01987390d01018616a82c7048d00ce01980cd1bc100ce28184fd0066146c31184ff0f2e0a5420984f309c100ce27e85030a021e54279860900661a041e5825b098500ce22d82db05aa041402f84fd0a02140c22f82db05b200cc33480b3006e00e423a403389fa1404281879501421e34030873b0146036c12c80330e01036e27e850301421e3427e850309e618242808795078a130a019c2db05aa116c084802109fa14042818795078a176c29c84ff0f2e104c0b784f3007a00cc3bb8357088e36ec053842d0f2201fc37c80db0246049400440a189fa140c2cc84ff0f2e0a540b785010f2a13cc07080e30df20a4c12782a7057a13f428180610e76140422d82db05aa042405080a30cd200dc23a40a380be140c27e81fd03f21c04104870c8143140c27e8039007a19a40fe870080c316642b1854b09fe13f42818797052a05bc02f85010f2a13cc22f82db05b20954030868101ba11041e283c70f1a1ddc6f080e101c61be414982a7057a055c03f80af0cd2028c28184fd08b60b5415c81fd01421c040ab803d0df2038408340a389fa140c280879501ba0f1c3bb83c50f1a11042a580610d0209542cc856309fe1e5c14a816f00be13cc3e380e101c61be414982a7057a055c0fe80a30e0200f43ce40dd89fa140c280879504aa1dfa030c25502de0f2c05e80fa80bf13fc27e85030f2e14043ca804f01ba1a040b883cb04b6017c39d841b0486106c07284fd0a06018437c80dd0d0205c422b82db059e0514085804b023e0a3c00487730c42048415185250f2215842148152851f13fc27e85030f2e017c39d828f01ca13cc025811f00121dcc0908791080e133426f441b89fa140c03086f901ba1a0416a82c7019a033c123829286eb05c46ed405f80be0b541678661044d0a7e05a81ef80960022072c4fd0a06037434082d5059e007407280e7844e1d82072c4fd0a06116c22b82d5059e1e22030c23d05aa0b3c1638061048e0394004801d08350186149823d09fa1404281879501ba1a0412d83cb02e2013c27f879708ae0b6c16a82cf00c2002400e8019044e1cec07380cd03de0514121c6cb082602f40a086bf01f507be06684ff09fa140c3cb82cf047a018400482d5003a089c39d828f03de0064280879501ba1a0412d83cb02e213cc22f82db05b205640588669048603ec40587e30f46153411980a30a3a166c15e42438a0613f411e806100120b3c16a801d044e1cec06e868109fe02f4365806f00e2122a073c76110661edc07b881880c313f428085030f2a116c22782db058e018425a878d01ce0ee405c8164847b0b6c0248dd480c313f428180dd0d02116c2278061016a02e441b83b91bd9018622782db058e01840b2411d88ae0b6c167811d028907be00e886680c3033402f818d09fa1404281879501ba1a0412d83cb09e60b3c16384c10c0e14942ca823d053e379a02fc50309fa14043ca8d530486017c00480b500c21be407280e705261e3425a8851115e373446f82750ee5018627e850301ba1a04280879504b60f2c27980610a361dea030c4ff09fa140c3cb82cf0486354c02f8009016a115c16d81450d960a5420980dd0d0202dc0b8804f089e156c09f810f07f61e4202fc50309fe13f416d82d9058e012402587fd03de048c39686f9010219a4030805f0915090e6a984fd0a06037434082d5059e355c6f587fd00121f7411485030a0213fc27e845b089e0b54163824309560a4c069878d06ea0ee23eec50109fe12b43ee4ded81a61e326a9c5030a020b6416a801d003207042374789872608ac3c48d530e751ff627f84fd0a061e5c22b844f059e0b1c024804b04fe0ff43fe8773099a1e426f5cd5709fa140c06e8681089e0b6c16a82c700fe05a437c80cf04860a4a6f4c30f08d9379607e85218a9e148430884c29aaf209c16a82c7048620b46ab82929bc7116c22f831081bb37846f2850309fa14043ca80db1bc6037c06e80b50df21b2c3c68293096a37ac4284de59bca3784066804f0a0613f416d82cf058e0024024804b0f06048c36586f91bda0a4c071878d085a37a46f74df183ce21ea6f7c4ff09fa)) (q (ReplayFast.packedGroup 6 0x156602480ab00ed153e05a854d82b23722115c04d0455152e18e853d9b2a0dc229dc39f07d235c21a4c1e903ce315a1a1c349089a0d0a28ec51d10f514e611682168a6f0d6422385df0bee17d437e45358a06140422f845b08da213c188452589ae36442de4523888a0ccc3fa450f8a1e0002290c2691ab91476455823711a5146e04f808a8a17006414f44f387da0dba272c3a705ed137e1f683708983142c00044b58bd6180223ac5eb0c35111623a8445116d12c625881e303d2224a258cdf110d9125e695857688eb0cdc19c88b2888b0cd4460444388ae113c1fe80b907ed06ae0d5803309fe0a4c0d584cb0ea9110616382d5048a0b3c46a887b11a622ac46082370882232c05c827d109a09d40d544418526140427f83e90eaa1d4c26584b11ab910b62ff85e8883b350c18e441b87d635ca178c2f105d9103e27384d687a70fbc18e43c789ce17fc2f48498878b065c1dec5130add0ede00081c91a52142a1c9c3a105f10ae615c8827119e08e4437438d89ae362c1b84375816a0564079435382b204c21a3c57f09ae165c30f42f985ee0b6e00085ab0c2e141a15dc6171b690ae64678237047620b213fc4ff09fa1c9c39282598996093e2648d7e847b139c24c422b82b2026a105c6170bcd07fe196831c83f735ec0cb41f5872a0bda0d5c4ff05261d0426487428067133c2668032828f13f4019872b099a1c7a091c48d0c9a020c36b40e585b201fc16381f308ae113c167827f07fa039409187170ec6079c0be412388ae113c1fe82db00fe048c19b817d0dc2021c38c40e588ae113c1fe82db00fe048c27f84fd02aa079c19b81470e4e1c9439184cb01c906a66c481c682fb21341f788d482ab213413b88d4828f140c27e86ef0dda123c36a414589ce225a090c14b023f02340008d410a69047610580ae822b125c07fc3191a7217b2061cd210385029e0aa85610c5a14dc2ac80a5057604fa042c4a9083a1392038c177028d01be6ee8620806f038c12f803680db0f3c21b835b08c501a622385d902ad01860008d81022900de1e98104806701bc0348037009201fc27f84fd00660b6c22b82cf00c2008405580090cd601b40b9820106b2029c3668537028a047c08e81210c5a042c3ba86fb0f261584151842902a9018627e84ff05b60b5422d81090d06018422b83930f1601a416787b7103202fc07b86cd10660a7c0a2406980320074034406f89fe13f43fd86cd00db018427f84fd08b6115c16a82cf07261e2c03680c304521cf2036c061103101ae2b881948073076c6e74037807200dc1ab830f00d3018427f84fd05b6116c22b82d5059e08ac08483930e7a1a0c40c80c10f1500e601b84ff09fa140428182db08be0b6401c866b1bd202c201cc03700720c3c01c801b013a06fc021403980c201ac00e881909fe13f4036877905b60b5422d81090d06018422b8069007101b627e84ff05b60b5422d81090d06018401287b680d713f427f82db05aa116c084868300c2115c167814700da00e60fd86cc806f13fc27e82db08be116c16c82d5006e02c4335806b02121a0c036803909fa13fc22f82d905b600dc058866b0cc20212036c7c30f46027c3f1406b89fe13f403586cd08be0b6416d8037016219ac27e84ff05b60b5422d81090d06018422f845706220e4c3bc878b004a02fc3d1406b89fe13f40358783001201c403781f50e1d01ae27f84fd00d61de422f82d905b600dc058866b000a018427f84fd05b6116c22b844f05aa0b3c08481450d060a7c05c8121004a0e341db87930f621e2c1b4878e80d700dc6f1406980c213fc27e82db08b6115c16a82cf02120514341804b001202e469782290f16030439e403b817207ba01cc06109fe13f416d845705aa0b3c0a3822b0d9a02f439e403789fe13f42808799006e0ae401b817d03fe13f427f80390cd6008403485fb0b4615d42fa85f70c1e14043cc84f300761c0c01e86830796130a034c03309e6127201dc1a9031a021201cc03702fa008427f84fd0a021e6416d845f05b202bc01d80390e061a0c12c8171079601ac036878b03ea1c3c03486cd017e03fc2a785e30ae606aa0fac4ff0a06072c245406d80c23542035c4ff09fa14043cc83cb009e018422d845700da01ac38786cd052207d405f840f06e907fe010806109fe13f4280879900660b6c22f845b08ae0b64222844306b20d4c3358785015e00ec01c806d00d6013c38186830e1e1b3412c829106ea07ee05f81f482fb00cc27f84fd03fe0804381803b0cd500de27e84ff02fa1a0c280850308ea06e401b866b010b117c22782d9058e02120bec17d019a13fc27e85010f321de41e3802109e605c412d8de482fb140c2808475037e13f427f8de10d06113c16382db02d21bec41184ff09fa116c227817c83eb0e4c3c54085868e07d427f84fd0f0e00cc398849109fe13f43c38731010a1fe207ec5e30a79034e10083590149018627f84fd0a021e6427982db08b6115c22782d5059e0b1c0308021109e0d5c18781fb028e1b340b7823d0d06096c1e584c30c22178c2a780fd019a0ef412580d2847b1d5c03041fb80c213fc27e81fb0eae1a0a0fdc04f00c2008427f84fd0a021e6401984f302e2096c1e584c30c16183429d81fb0e0a19aa0fdc4ff09fa14043cc83cb04b60184010817109e6130c30885e30a9e) (q (ReplayFast.packedGroup 6 0x21ec4608457089e0b541638181028a0f7c1fe831b045616fc418824b11a6146411d87490996071a0a2c05f05aa0b3c163827b0a3a09140d5406588be115c1958d3d009201940048443088100ce02f88c1112607040a3832d11a6051401983e90392232c2bb85791a3e20c40b286c910f5051602f8893028a143418f88c1063616ec23a824f09ad051e02f88c11126051c18e85bf0a320724127c2731155051e0a282cf058e0f7c13d8146828b017c460889309fe0b3c163824f04b20514019827b0e39051627f805f1182224c127825908be113c13f834508ae1ca41fe83f7009a37140a2809302b212ca127c8c10382115c227832d0a5a0a4c1fb8579049e12ce469850109fe0b54163872f096613f2296c8d30a0213fc16a82c709920fa439788cb096615e427ec71302ca092a149c4ff0e52093e265850d03920c7c6c441fd9a720c6a0a2c45f05b2019401c801b0165019628184ff00c900c601880b280cf169c2ba406580ca019c245405f83fa051402f889483fb0b3c163827b03fa219c14984ff115e231413984fd0a5a093c38e44fd83ca198443f429380be23620fec4e709fa017e0e0850109fe12ac0fe8dd305260ae402f80e10382374c29a41fd8a0213fc25581c105aa0b1c0cf805f048e039c070c45b08ae16f407081fc89fb139c16782c704f613f43a8871f03ca21f433088648a5b140c27e852d0e3d14d610485030a020b6416a8de91b5d05160a288988a5b123438d41658cc2218a04bc44f058e025c04c804d01d205920e0c1c10a5911b61f4853c888b0ef40ca41c1838222dc29a887b088a1fe4280850308da117c22783411a7e378a222c4450fd91fee19985088383070429647ed896235da296c5010a0611bc236845f08b60c440df803883831404281846f08da117c22783411bc606fc69f852d0fda070442f452d8a061404236846f0a6a378c0df88568a4714b42d94497892e07120e0c5010a0611bc16c82d5031a35dc0e08d3f0a451fd600685128fc7140c27f831f0642122c0ec87da8073140c27f845f08ae0b6416780388fbb09cc2b847c7882a0ff201ec03d04ca042216dc2db05e51f0e04d80950f6f081405947b1813a016a3d1c1dd0bcd1e7619983188f33079435f479783661dd40ce818904ba0ac41234795830e06240e582190abd1afe13886be8c5b18b43ba47938a2a071a3c8c13500ba14c4260478f87020dea3c6c239042d19360e5864c8ba317440e3478b8536080c16e478984321e123c3c849108e0b723bcc7790389060e0d081828f0b08dc10947838a2a07123bfc21903111dee6d384c28ef3072c0c34777873e0bd23bac1b303351d8e0de822303111d861d1873a8eb315f42c785d68eaf00746964755837e0c3c238475386020e5417e4743848a03aa36bc6d70b7d14e629c819e8e7b0e54311473b8472188a39cc2ff072a12f2398c2710ac11cb600889368e5714642f7472780221302392cd470a1d01f60088017121101e603e800300f11c8e15881f28e330984263455f838e09362af82148493093416082488e2f09c46b6470f802e2b5a386c1b703351c1607b87038a0e14a40144701836e08fc0ce46fd801e143a37dcd2b1a391be618e86f79b2a0dba365c6cb06311bbe0da819a828704a40bb814308c51bb66a382148dd3172c1b646d78a320712365c6cb0b751b360f381c48d97358c1b646c98476065a35fc2370ac114f629e831a8d5b0f7c2a7469b83c6065a2cfcd23038916362cf858c8d0709a42a746818026144a334c1e30389194e05580428c9b06840c3462d8a2607742be81c48c570cd469a83188c4b0bd46b7836c8c4703dc007862181ae1514287461b8a26163c10946178a2e18362df83188c17003c28b460782b2024a300c223035e06222ffc21301820db22fbc35f016106b60d6819a830708640c145f5856605a22f9c00f0a2517ae04f805a8bd3004448e45e7845a067a2f2c31d0bc70e542efc32d05fd17761f582fb05fa0cb41ca831d1b2a16aa2edc3eb0b5609c42e48d5d1a5208b40e481dd033d176604f800d098214c402d45d784e2175610a81c70ba708642e8c1cb0315170e02680b500110aee15d85068b830fac138831d042e16442df45bd803a0a7a2d5c3eb06e1168e19a82f6814f05bc05341238926048a0a0c16f0281168627b86528b2f13e435644c389f2130a09fc16f027d13ae27a84ea89bb13dc26e40a982e602a2052c1730149127627d849c81f705c407d44e189ee138226dc4f709b5145e2cb85168b23165c2c845578b2e155a2a4c5970a9114b62cb852c8aab175c2aa45478bae151a2cfc5f70b85160e2fb85828b3b18342e9459b8c1a17422ccc6250ba9165631285c08aa717ac2a945418bd61502298c5ff0a6114a630b8528888f1794223458d8bbe111a2bfc5dd088d15d62ed8446857b167c15e45058b3a0af2000c5050001145e28b80008a0f141c000415382da054a0abc16d02ad021627f8084823b05ec08e40d382e6034a2b9c4fb0df902ce0bd80b2816305ec05840af82f602ba0b4c17502d105960ba8164821305e4084410382f2040a082c1790209131e28084c682c705d40b1416782ea059a278c4fd09e113be27e84ee806f05e401b4571842e157c0e34565857a111c6d485a08ac70af42d185a08ac3085c0e4855f9b2e16322adc1590129) (ReplayFast.packedGroup 6 0x9ac3bf82750946129436086ab04a603046d98593043d008e01180a8827705d40bb86c3021a1bc2011c17502ee014422882c509e2028c33a817b02f2119c232804702760d3c01180270cbd04ee0ba81770d3e043436740a980a205d40bb86e5014602a4246876a815305d4370817700a21b94051842f09ea1e2c0bd865902f219f4359816b04020d642b985f90bf603f409d86ff08d61d7401283c9015204f42f0413b8046095c054813b0ac512360bd865902f219f423384650dfe11f60238023069f1eec3dc84e70f6504ae028812b0ed90606028817502ee060215ec4f101450a4e46d805108a205d40bb82c509e2233405184e711ad05366aa853f000104ae0ba81770d8901460ba81770256014441f408586420c6a028c6e500a202140ba817702560af4149847908f6053438442bd82ea05dc095885304e62102149c17502ee04ac3b8876b108a212c247848d1afd01460ba81770256014442040a789ce12f2028c17502ee04ac429808504e6014405381c71a52200400984c0814f09cc0ba817702561f2405381d91079029e3e4817b02ea05dc38586a10da201e421782ab08120c7c4228d3b05260d3c053405182ea05dc095885304e602140e581f900a21f2442283e3057a0a4409f855d0b06074a15ec17502ee04ac42986bb09921ae4266883c80a305d40bb812b029a014435d84c908fa1ae20a6c1cb02f605dc03c87c900aa03ee02886ae810b05d40bb812b10a60214420817b02ea05dc095817904e618cc31d80fb0c9d0216166817502ee04ac429817b09960af40bc8085108209cc319863b029a195a265c17502ee04ac429817b059a05e431f86350cb2199c26586650ca202140a686628ca305e40bd863502ee18fc0ba812b01f61942266c2cd02ea05dc095885305a605ec16b82c50ab200740428073108a001c1f4837d0f0d0af615e84cd0992197215ec65b099e19aa0a8c1bf030d03961cf80e4829f0cdc0f38064829b02fc40040fb817a2002069c14d06b208042b282bd027204f407e88ad01a6052c07d414d840205440a7814d057a03f445686f28f1705d437081770556028c372c451058a13c235bc57f0b3a0ea2339c17502ee1b9408786b685ab05d40bb82d48cdf05d40bb81790cde043c33946f381a604d407d46c58d8a043437946f5821a104c37a467582ea05dc0bc8675021a19c23bfc17502ee133c26581808dcf05d40bb84c905ab0b54373475184ea0fbc1e984e70a491d260ce804508e6097c082474385fa0d6c17f472f866e1072309c0050006184a394c38306dd1c8600c8d2c8e3f0dbc6c584d48e3b06cc238471b800a01d2389c2d302ea0b140bc87428df30e8c6ae46d782f605d404a46d386020102147c17502f202dc147467782f605e40d08023008e1e6a330c5290a0d143612f819c86bb0d74286455b84c609740ce4559803a07640c54209860608222abc127083201c22a4c30f05f5047601f804506c6047229cc875047620ba1dfc33505f10eee1df844b0775102e1aa840b0afd0f561ea83cd05f914d60eb81d505b106c61d0836c81c306c400d877503120384019c19d05620974019408b8116363c2d682f28a5b14b429a83370672333229accdb066a3342059c35d016514b65448a8306662a1228ec1b304c20672286c205012202ba15ac43d0569140e1f486f88843108403845018aae16fa27fc1870536062227ec1b3033912ce07b802c89630fa42a544638372066a22fc3370639105e20b832a88770acc074843b02d10d0e159843f06860d140b4835b01d20bf222dc3ef09ad115e0d98472889f05ec0bc801b036200fa221c3a11ae1110613d8126881b15242d94357846a11121a3c439056b0ad4278410587ba041206cc5330a8602342f180d8806700cc3c541438066050a036c03300d90b76019846285b300cc16e428384e609dc562428185020afc141418183021bd216ac10f0d710b3e32681c2858f1c9410b42b98dfa03562a280d4854f1a1c36981110da10a4e041808100c909fe0ee853884b307742b0424f84ee0722104c3a7047601aa0e0c30105e506ae026855a83031dbc08686c682fb09cc2b0416587de09dc6bf4155803215620a3c3eb06dd0516273838c81cf0cd428440e180360382072c23703f503860d88186806700cc330886500661984073409783421dfa032c6d7063100ce01982d9058e07c202fc347039100f6123819c807307a40c94033806621a401981c1113200e428084ff08b6237425584ad06ae082433081bf10421034070803d1102374c3de883b0572079407b867680732354019c05f10c6117c2278033068a00e4024832d00be230444987e3003a076418c85bb0b72154c032884d02aa05f408c813300e602ac39387b480cb00740ec818b08b6115c16a82cf1b8a08a41c58dde8073117c019832d00be224c460850309fe115c3ed832b0642122c0e5824f1a7500ce01980650cc200e2032c05f1126230403287f901ca0704019819f045a0bfc22b844f102e05141fb8579012d051640b804b033e08b404b82cf058e03a405a8dc6812f0e5422d844f10620ee4311803b00321ed2032c1c100660bfc17d819b033e0b5416380970e42012404d80e9048d00ce019805f11820b6416a84b10ff201943f180391a7e0a9a032c50309fe017c449803309621fe4032848b0396)))) (q (q (ReplayFast.packedGroup 6 0x16aa2fcc31d1b2a1ca22fbc1330195102e289840a8be3079c3c145538aa6046a2f5c5cd0c0517861388d1a8b4f09d4657456983ca15a22d0c239014d166e5bc80b517b5165619a8d368b0f161c05c80b71661161e5d780b51695160e05a8bb28ae72d2405a8bac8abb2abc05b8afa8a6f2ab405b8aec8a3f2abc05a8ac288cf119c556450595da02e456044f984e6072226ecb1b01722b2226dcaab016e2b72266c0b915b9123e266848f016e2aa2266c10b0172123a1c2c59b0709132e56480b51569111e39984468993145c19a860c898716fc3ce44a9802a275a246c0150919128e05a8bc0891f2adc05a8aca83eb0cb40fa448d802e26a2244c2d51ade06c2242c53f0b0d104628982710821120e00a89d488fb005400b89b888d70e0c57f4467816a2b02232c9a5016a269a214c5330111109e08d85550b1d10462be81c6881715f43344409815601ca203cab1016a2b12200c271038d0ffe0ce819b04b308b412c43fb955602d455f43c987922ea21f3c23700d50f3605a8acc87972f7c05a8b7c879302d45a24391834200fa1c7cb4d016a2ec21afc30305e50d6611c8dd886ab164430f434f87420aea193c3eb02790c360f2878285ab0e8417a42bd873e0bda155c3cd07150a9e21987c6854b01cc2fb807a808b00141878044853705dc0bd807281630a7414d82a505960a7414d80b100e506d66ad836c807b0b0c16881b500790a9603d835f00e50a8e15682d885270c0c17a4291837206720b5c16b15390a3613c8d99055e067a145c3330ea10a261d5830d05f90a1e1f5831a84d7139c25c426784ee346a12dc30d075e0bf2129c3ad06f5087e196854884030c3c17e41fb87d635120fcc39108a60e3a0e8c3fb0045060613a83ed1ac905ae1c18a308287173c279414187421ba209ec5cb06dd02fe0b980be8277012c0a1412b852a0502087c00d0bd5038622780e0821b0f4438c410584ce041206dc3df072a0dfa069c225030902f619c81e903f502a6200844907fd028e1d382f480f305c41298db280cf00740ec818680a3104c2704023852602a405e807900460a4414682950e121cd43b784a909121d9c173875e804702a40ba80790dc205dc02886e501460aac011812b02f219f412d83cb02f6196427c816b00ce1c240fc878080cf02a403c816b00a205d4370817b0cb202f40bc867d004604ac27c825b02ee1b9405182ab0796034c3b5842f090a121c0c0875f082613841aa806680f302f401180a90256014433a83cb04b601e42d0818080f30144054816b004604ac05e82890cea096c0bd8175021a19140bb86e501460a9406d813b09f2120c24286eb054e01e402981f90fbe141413b858303a1036e27c80bf84020d6406d40bd804602a409584f9052601440bd817502d605dc0bc86b30c7e19c434983cb04b61b94051842f017a0a1c14582850d461b1c355848909521af4360877b081502f605f817502ee02a434980510dca028c21786b30546008c09581790ce2096c1e5817b0c7e13e40b5810f03f2080405e86a30276060424384dd0d7a169c1aa84110ae9043e27c816b0f0102fe0ba817700a202a437280a30d661a4c1518023025605e4338825b079613e40b5826b0efe1e0405ec17702f618fc359805103f208043518485027502a6028845102ea05dc16280a9017a133c15e40bd80a202a4088817502f205dc089866d00461a5c12d83cb09f205ec31b845102d60b1405e868d06aa101426186110bc2109c15e40bd82ea05e40bb866d0d2e096c1e584c302ee05ec0ba86370c12183c2d3851f021e1a6424185730d2902a6011805102f605dc33786730796096c054863b017a02fc35784c30c12183c2d3851f0ae61ad424182d5021f101c26d40bf82ea05dc345842902f618ec337825b079613e40b58355080a352205ec17502ee02a4345842902f618ec028866f004619cc12d83cb09f205ac1f280bd0d5e0d546a440bd80a20f940ba817701521a2c214817b0c7619bc0118673079613e40b580bd0c1218442d385e106b21ad4241848705aa1a9427040bd80a219bc011867304b60f2c26140a980a219bc011867304b60f2c27c817b02ea05ac08784090c8602a416a80bd07de0f9c05f86dd090614dc37140bf86aa014c2ba8595064d02f60ba817b0c8601440bb84c30c1e147c2b986e30906121403c86dd054e01543ef40a980a219bc011867304b60f2c2d04023852601440ba8177004602a4337813d021e1b94051821f0dce02f436f80bf103902f60ba84a70db202f440e421f82ea0144054813d021e19bc25186df017e087a09ec051015219bc0ba81770dca028c09e84a3094a1ac435480c1043f20741f7880e827b05dc0bd863b0cde05e416a86e7080e136c314851f0ae61ad4233846508fa1a72054c05102f605d40bb81790222044c31b866d0dca028c26780a90d320a2c26e86290a3e15cc34a846708ca11f434240a982ea05e40bb866d09461294348868901822072011c29300a211440bd817502ee0b140548675004604ec27d84f101460a941e4863f040215cc09e85fb0be2169c1a7828b050a087c36343c989f6014433a817b02ea05ac08682890c8a08042b985fb0be2158c2d382530db612940c086f509c10d3e0b5817709ba158c3638253043f1294355413d82ea05dc02886e501461a4c151867502d6) (q (ReplayFast.packedGroup 6 0x30843578271189a314c1468d1a8d7709c4378469d820a037c34e8ad515c61b9456f469d95aa0fec57082370b822b6a336c0150a2d150e1c184f30d76173a242c5130bd9041606f81050d3a150c601838318220e8c1b685cf0b22121460945438706150c610823907460db42e385fd1846029c60e454387060334002866d04720e8c1b685c70b9e150c2c8878d04e6197c1fc89468cdb314c00280cd0cbe19b44a2469d820a037c5708ad504720e8c56f8ae304e6029c6eb878c820b1d3406f81050d3a300c6088c09181a09c43588c128d3b1a746108c19183a308c32186b08d3b0e0c2ed86630b9a13cc62141058e9e0e3c357869d0ae61b1c05a8bb707d209f413981048d8f15cc36383e90d9e1d9e2e787288e9f2d0405a8ba48e9b037c1fd8ad315aa176c56d46c18d822af2385c3bd1ab11bd66cf8d688de708dc6ac46bd87461ba235dc0170a2d0dc66b08188851b1bcc2be40d98296036206fc0df051a0dc400b85eb846a1696002850f1a8e1a441ab437181be0a341b88af916421b9458e4371851a037c11a80050b4a0e8c35d83710bd60fa458146bb846a1aea2f5c76d1b96011448d45a5846a2c045958569165d0e2e1f480a70bd60dc2146c0df051a0e2c64183a318b22bac1c1836d0b9e1644642848584e61e321fcc0f701ad0e2e1c58383051a037c066824907f208e41d1874d06da0cb42e78591042608642ac85a50e160c8402288e887f3001463085d119290e2e146876e81bf0fe406f8383051a0e2c24286bd196e32e413a84f31ab635b235ec3830d7a1c5c3cc858f0b9a13cc68546bd808a260468686b38c16050a242c045090a02d45f9876d126112160228b8d0eda24921c5c38316b631643b580b504e2096c64280a905021bd41f68767026a0e2c20f86b287f3037c1c18017064e037c00b828d0ef20fe424280b5008a1af43b6892c8d7b00142e8876d1269121611b82490e9a0cb41c18017000a001c3b685a5063e0c8435e81d90ab201ec10c81330f0a121406546bd808a23922d2c383002e0c642da85bb0b4a358c35e82ec8e9b0e0c00b82fb05fe0c041ca83cf07720db422484310b8a0e2c2d2874d0e9e1dfe18982ec87f31dfc05a83f88eff1b9c5d14779800a1de405a8bb90ba22f1a3bcc00516aa17445b2476b977e02d45ad40df851a037c58f8aeb008a1db448940df81be0fac2ee876b0ede08dc3b685c1008a24322e0c3eb04e217042f18d5c8edf01144858af300221b9a358c3eb0ea204162f1814481bf1ac4233876d0d5201160828201037e037c022476d846e001400886b98a2615bc2c786b88ed71dac00885e48ed70c3c48c43f98dce3002146c75f016a00140198459059a11441fc828d00451d7e00287968cb7001432d475d8366061a3a4cc490e66302a39acc49128219b6139866c8e6709cc378466f800a09cc33745d187060fa413987291aca172410c8d290ba11cbe10c855913f10f1611a81e507891c2e1c18017000a03dc38586fd0342150434a81888e171bf40008d630a4e0db43a984b28e13004428946ff83660ffa37bc3eb0dee0a1a37acc09190a2794350c6a10ab11bce2e684f28de308d416346638b1e15f413886628dd7079c0e446e787d2179628b8d790b7e1792372c2350ad11b8e0d080668dc309cc16344938926135a2b4c2730ad104ae279871f0b9213dc095855102311b7e6a183d28c1309cc30446dd87d21b6e2e587288db307942fcc273076d12b610c84ac84fb0fa42fc41d184fa0742368c3e90e5d1b3e13986ce8d8f20e436346cf8a32164433146c7800a00cc5a9463f847218fa362c23504723222251c4a316b90cfe19f8b228d872c9405b8aba897b0dc426784bc8d8302d456845538296154c28746bd8ea60db235dc5c70b9e347c2c886b9832a025c3c246b5802a144a358cacf016a2aea357cbb5016a2d42328c011000a1942355c1e7076d1aa648280b5120d1a965b580b517991a8e5c480b517dd1a8610c81808caf143c28986568d3f0e8c0da878c8d3b2e9c05a8b428d332d4c05a8bb68c632f4405a8b6e81bb03743184697970602d45f2468b83ca144c2b7857d0d150f361e68ab88c8b172432285ce8d2b08640644693832a1a4604b82128d1b0794345c1c50c9a064a344c0050a6e204c019468584ee18a2082c1bf061e041402244cd899a2eba33ec3ef063519d60dc89408ce72fe405a8b968ce308dc053466f8be615f42c785d48cdb17cc2be858f0cc519ae62d888b0065199e4238033178119963d7803312a1198e13f81c88cbf0c3c0dc8748820b0414239465d84e62f1a019c7750366062401981868cb71dd40d981dd0ef1196611d81948caf351c2be85d68ca31c9c2878d291a8e175a327cbcf016a2db2322cd290b22175a31fcb3d046a2f1226cc4d90c7d190e1388275184518fe10c84ae8c7734a4393463584e208d469244ad89b212b2319c2350789045e289811682430cdc09046298a2a346a2c1c583169d184630880b5016e2fda308cb3b01722e422edc27107d6176c1ca82ff065a17043d18d7e8c1f316c05b8b548c1314546c2433f816e2ae2108c2350c35060e00a89d8822f163c2be856f000a09c420082110396060c0ca4077863e0014003807700f6027409980890626045a090c1e702410cf619f833d05b9109e21382168b570fac2e785bf0bca) (ReplayFast.packedGroup 6 0x2bca095c0c30286001445d8b19002e30ec01985eb18f5030e0618011002e005408b812b07f61aa40df806708c904ae0618011002e00540a182eb05ca122456c89110cbe26c2061c117028604ac0d880c3059e166c1e5833304f90b3e5ec80b516ed030e0d8812b022e0014233831504e60e3c16786a301861bfc3b540c383ca030a1c7c57304fa0ccc1c744d983be1592265c16f09950c5623381b10256045c35283e90e52171c2e48d2b0b7218c419982f305be0c521b8c219041e0dc2265c171018d119e0d8812b022e050c23384cb09b20b3e00285d0836b0e7c0da8d6c8187030c10c82150b12162c68f8d29059e064a061c189031606840e580c3032513665d580b5168d132e5c280b517cd119e5e580b516d106c60958383028206c21e6c1bf12d506c61e6812b0706050409581b108ce050c00284cb0ba2001463988b10065132e1c182730d3e050c61c44678286001462b8443982e221401944078dc628221e6c0cd02560e0c0a18c2519aa0e8c1b685c70ebe17f4632823b014e33420d8c12b0706050c35e8733195904ae08b812b088606c420383fb04e60f3426583e9066635fc0ee81e50eea119a0d8c12b074204dc30181b115ae0334587875f15ce08ec0538b0a836304ac09b858f019a110c139878d042e08d40d8448f89ea13dc26941b183622bc2221c12b022e147c57e8af907d20ccc22141c7846a1a4a0d8c75f15c104de2d885cd05aa0b8c0d8412b822e050c09b8ad9160a09cc09580cd0ebe1bc4574413782862bda095cac7016a2aca08bc12b022e005c008847d15c6019c0df891a822f071c095811716220e0c374839f19e9045e09b812b022e13642478383038e04dc0958005182619141b6839f192913660958137038e045c1c1800509b2143c2898d470afa175c6294117800a2074571811700662bca08bc117046e2cba26cc39f036a1c5a0e3c1370256050c0028cd7163230ec32286510e51060617582e5091104de095813718462c0c1c18ccb194600141cf836d0b8e173c69585910526259c0df80e103121e2463141378256050c657412b838e060426c827707da04dc09585170b9e137c1cf8b0e89b306041f6866515e906060e3818109b204dc13a84e109be0e7c1ff81b315c113862e6866289b3150c26c412b802a0bac09544d989b206040028ad50c0206cc3ba818709fe067415881d5100d06060e3818109c2199c09bc383026d199e0028ad30c8a137c1cf8af089c306042a18ae48303071c1f6818109c219941f682751ace2b8223ac4750a1d06060e383ed04ea359c33383830e5206042e782190cda19ae610855913f5199e0e383ed04ea359c5804665802e1b6a270c3ed000a19141b782eb0cad136613a83ed183e2bfc1c18729030217242a88d690e5d071e0a181c7160a050c0e38005101a2bdc56c8b1509b200cc57444d982861e6458b44759a8e11d410a84d909a90d3e11c86f8838f0fb439485c90aa2050c0e38d69070604dc64b8c170d4227c20e3c27504ee325a09cc2e3069d04de1f684f304ee172438f85511a5235a408c824f038e04e409b81f709c2368c0e9465f837e019a328c3ed07d633e20a1c3670285134627384d087170e8c1c5464f87060c9a251c4a509150f263148c088287037c1e48c990792050c06f8b070706005c3278017000a128c6138c67008a0c34287896b0396150407b86950315193e37483a319d910e621c84ee8b831ca42d2c60b0b9d0f2606f81430792005c1c1850f0dd2358c1d1872907d233d21e4c0cd16162b5c5888b0f0ebe0e8c573838b84760e2a0cac3e90e51050e06f8195160e0f241c18143182a01144ac86b31945050e0ca80df160e005c1c183c9028616940028c670d16309a2d2c0df094700144508033184d050e06f8517028633ba1e4c0df032a166a1aac4e700bd0cfe30583e90ecd065606f81950706005c19383c9008a1a5c1f487290b9e182c49180b5125d065606f8af51616037c56b80df080e20241f5800500662b9c0f28b1104ee017c2738b0e820b0d5426b40df81be128c60d833f01be04140ca818d0d8a005c2d244a3867e037c0c681950d8a041400b85a50e91065606f84a318360cfc06f84a3197a08dc3278cbf04ea35b42c4858f1a3e1ad40ca86e313e9128e19f8105002e037c25182370b821c9438b45c18c2215a433944a3820a005c06f8005188e1a2c687433f81be0cfc60580df18b6041400280450cca19bc645433f820a0cfc06680df000a1d7c32f873518350cfe06f833f0946302c06f8c5b000a04142c1c0170cad128e082833f002e037c25180050cd615760d984cd84e20ffa251cc1b091f144c331433f81be001425185870cce02d43af428d83c62a6a082c10501be0a3419f848f1836133431a8c44891f041411c810501be0114247891489b7156403384ad843206846a6448f800a004438483570b1e1a4219fc0df067e302c60d84cd04e2198c1ff87090ce90cfe08280cd01be001419f80450ebe19ac3288950867f1d7c282428d81be2c92082c0df09b6037c36186890aba123c3cc833e81bf1a741c18017020a037c14686bd051a005c610873318a50a361468237095a160c3cc8c2304ea1ac460c4583983a170461f44ad846e160c1c785730d320fa427387290b8e17242e785fd0c32164425c84d10f0a12fc256428d8706))) (q (ReplayFast.packedGroup 6 0xc3ae41798a2a093a029c3df06360c741968052829f0c0c15d40eb861a361201fc025007e02d407587d107be05d40bc88a106420c6c2dd8d630382013407687ef072a053c1ca8025051e16520a7c8a510120e0c1b540eb809603ac00e885a81d705ec0bb829b090201d201fc45108b20ff2012c441051e00fc0128087089e2172012c03f08820a3c05b817502f2021c075822d049608b40a7884300fe0e4400180250eba21720a7c7ad029e221413882c684970b3416287f1110a076c421827904e2008c10b83df0b1e155442e87570fa635a440641db809a0e420a7c00f101900fe01f8003038100fe22080b705a605d41628179007e03b40758395048a02ec3ae86510a2e16cc14987a6807f110405b82d302f605d4162817901d600fc0dc824481a312fc22b40cf9a660c5a043c441016e1c4a041c2130b1e17341c1836c8103004c28b405382f605d404080530106015c32080870c8d020e0bd817502ee18e4043863680a705d40bb80550106014c3434081819e014c04040cf82f605dc32480570c7902f62dc872681770094331804d0381026619b81e7047900960ed80250eea0b5c16281f28083003c3304025829e033c0e5824b000e05d40bc802501da02f41ca887510d621e443885a30a72125a012c17b02ea1144230834105ae0b140f88099049619a431380bb004a078c0f38878804b000c0bd817502f2071433c864b0daa15dc69582f305ee0c0401280d100821e9205dc2d7058a07c40bb8179116a0d2440686a70cf202ec2f846698cd222c433788b48cd30cd419c88be8c4f0b5c16281f108a211841a0817502ee05e44448891110a20a440283350a721a9c33c86d50176034417c40bd82ea05e407580ed045a0e542788891017a2212278c669061b348434d424b82f605d4228846106820b5c16281f101321f9c3fb824b0fd507063318391088102060ba81770d4e0204347414f819e076c22882d302f605dc166846105ae0b140bc834103e21b5c0ec814f111222446cd88850fd61f3c33781e90d4e192c04f80530f56039c00d86d2829f076c0ec845108c2033c1a086d705ae0b140f881cb02f605dc186814f038222d443c87f70fb20cd40f184f08383053c16b82c503e205ec0bb866f03821f9c3df81e509e31a9c029864a83830b5c16281f102f605dc0bc8539038a1a9c33c864b0aee014c6958d1f0f961f4c0c981c10ced0c36228846106820c3445f414f8c4e1fc40a788b4824702dc091430d82ee05e445888750fe60ce40f4840b0d4e19e405d880e819f198c06781cb061a224443c88a903c607142bb8d1f03022342186c0cf0619110622882cd08b20b1413d83f700450c360bd817505ae0b140f887f7009a024a067c663019e072c1868007009a1c4c3f587e70fde1f940f282350b3d0c360e582d7058a07c40bd817506190e460ba8177059a0b1405c8440861b024c3f587e704971f840f281c50aee347c2be817b02f217cc18685eb0f3e002c1c840cf849611ec067424b851e048c38941d187be117a091c451059a116416280b503a1033e162845109e214e4230807f068a0b5c0f882d302ea05e412581230cf21b5438880cf106a209411b882a8a730b4c16682d7058a1a420edc2cd05ae076c24086890ce9048e16982c5049605ec0ba83370246230c29c87148d23079c0f48d9a8d1305ec0bb80070e3519d616b82cd03b612040bd81770ccf199c03a86738096198a337c333066e1fc2333c2cd000605d40bb82c50882198e228845907fa198a2cac5951139199600b80150f81198e0118653859a0b1413d40a18a2a0282328c011002e1e8231dc63b0389189e31387f70fce18c60f2833300c9189e19a814f00ca078c43c4599881a0bd21aec35d008d165e5348a6d0666299a2bac27704e62ea20b1c04b07f903be15980ef02c50fc618984050aea16641f843658b2e1dec31340af86ca02ba300c38906f91006009850685470974151424d84e2093420045eb83ca064a0d6c1eb03590f9e1cf83e68ba317445db8baf07d22eb22e8cda107de0fb461e459b989e2ec41f78c3e8ae7323c5e183ef18fd0f3e5a68c4d074e30da1ddc20b04790ee65da84e7176108361dd83b9079e0bea057c20d015d150e158820705b1147e0d9847b0309146e07b800f019113fe0998126875f0ebc08480ea89f71c9410a44f783c6079c64344f583ca29d2270c1e303d2327226fcd8f0a35136e1398d64832306440e581a1030912ce1ab8097042102fe27d80be895f003c25944ad8032194a07ec1e90c65029607e80a488e702341ef8269029204c2233c18b095a061a232c1e31b7d07ee19382e703f50fee1878472879706cc033438f846a136a1b0c361079e0c4218ac54904020c3c0dc843708e60f441dc42cf837e006c0c4427d83ba1dd20d8c0110d75060611b869a82870f7c39441398f0a0dc46b6413787061ba2095c181074204e43744117895e12ac10c84bf0426375c25d40c3822e030c0958143000a1a6409b80330361050e42980b5107104de061812b022e1a640a181370d820e0c34b800504fa06d61cf81b506da171c2e78d1f0b220dc43c2427d980202d45d141b196ca02d45e3413797d602d45c3412b818604ac5888383002e050c0a08cd6825704ac09b80170706050209bc0c315c604ac0668005026e15bc2c781c70ebe) (q (ReplayFast.packedGroup 6 0xc0c149806b0b5e068425a84bb097e11bc23b84aa84870b4c17d417597b62fb45d6824317ea2fbc5e6812504e62ce43728bbf02ea1dd2155c3f91591090e00880151262197c4e7413f86e60aaa028c13f048601421e8c43107a1155e4e18a0d074e2872094c12902610b2e16182cb04f513be2ab813085a70eac169443d887a13ba320c27303c6293a31fc27317fd18f6138865c81df0ccc20e40ed81de03b231ccd951b810c2e18582c68bef08f42f180a686a30ed405b80f284970d4435b40f3849603ca2d3c5f7025d151e273810489c7138c64b85a71795138e2a384e304ee335a2a3cbd904e62faa271c27504e232ba1b4c6030a8e0fe2102c38909c60da2018c5c3009a08ac04a8205006118de00a801111c1119613984648a2b00444a042618a2a0b12086c10d04c20f6417e462f8016061c0c481cb043213aa313c197065a07741154347872a0dd215ac347056a0bfa075c23704e603aa03ac1e300e903660f386eb01b215da309c39f0c49181619c82da8bcf09d46c1436b8a2e181206bc36b01ad143613b83ba84cb099428645398a7233a41f78cd88a730fac1f68ce089bf0cb424c43c18bce36aa1d7c3af01e50e161e0838513de09d44fe442b858614e20b8c42b02e1113612e84de885300342144279816a09e214dc44d053517fe066863e824b02dc09245cd855e0b32113c25d044d0a9e05a82a68113022444145b7836e1314237458d802e1c122b3c56703250f461e882c68aff0014019442584e20eda202c23704722d7a19dc425067507c616581f086770cec202858c896f2e5411b8b7a893b005c570440387062bda1a6c34d09390da611c811682e7100c1b44171896e05c40b94105820a1e321ddc6eb03ce0eec2bb44ed87da1bd427944ad86060ccc16d44138022005448f89bd0cbe2d021d4c0df001100fe007803e86b7133c24c4173896e05ca154c1e503d228e20b9c2a909d905c620983a882df0d6c1b18094811315fc443817302da17fc2e6816f0fd2022429985b705be0c620b7c1710f5217fc180816f0f9a12b40df88588bff141c69582f30b9b221c199888e82e315fc0b8817306061c0a0b7c01502de05cc4438001064214bc02c459d8882153c14c80708b2b0e54100457f802e200a291c52306bd136e1f484da8a870ba417586f685670ab415981268a730fc415b812689d709cc2af415380fa054c00584eb0a6b07643ae4153802e004448584eb00fa004400b81d9121e002c0a98466892f0cd424b41f5845607d41ba45158376061a27bc04b026113ae00b80150022238a26fc247057e08a2219c01700222452214c09f0852141a1eac37f06f60bfc3a18433082a0f5416342a3852e0a8a1ecc3d9098d01be0378050829b004c0a6449785d20b94284417b8be605ea249c6cd067236c2244c33708c30c8418c44138b3a18ba14ac4e5074e16bc25a85a081ab0354287413f88260a5409f445d857e0b2c0f9445988660d121c2c9cb070a274a228c2370c35113e00a813c80a30a5402844418c26170a217ca6b09ee316a1f8c297055e0b121b7c011002a239a1acc3590f1909b61f482730a060dbc2e48d290c32124c0e44153846e246206ec26d085e09c4139815301ba13aa1b2c27104e630020b3cccb17aa09d427d40ef81de059a12ac25506c90cee1a5831306750f061c28a0b04e2274a1c2c27704e627321b4c42306d20f041c2857e87af10941a583f087230b2c168822886f310cc17f41db81da03cc1eb81da854f0564076412982520a6413d41258af204941da825b08660a9c3a183f3058d0dae2c485c70bfd017e273827703ca017a1a0c27700bd0a9e1bd82a706fd0cf611680a6862f00640a881bf008a3744186c30f00850bde5fc827317b90b76181848885b30f7c1bc42d79af6064a011c0230a850a8e01182a28067008c01942d380460cf2166c0230a6901b6011806c858f008c16e42c580460b6214dc04d02be1f0a147c33505b507be00c81ee84f305641ba824b81da076e12f81088383144c0bdc58f0f1905de19a831882eb07741db413b86660f4a062c3e9063502f669c879c807f03dc37e85410189008e331845908c2008c195817b02ee12046d6801d02760f7c01f831f10c21e9c05e831a807f008c22c8461065619cc01f413b80461174228817b02ea05dc23084590656120409d80051b59058e10c861a82a3006c0a840fb87d2351205dc3ef1a8902061f7855280a708b400582c6804b137c260402388820b34162827b00460f7c228817502ee11640408663024e076c0b181c1002a009402988a0804b02ec01183df004a014c444402580460f7c01288c700a70c846a2402582f605dc13980250fe60c8438380fb0ca9009613980250046144c260857d0b1e16e40e4878d03ba014c46141c18fa21f7c3e7866504e6009428986f10afa163c3e581c90f4636aa040c007038100960128081063e092c34487c5064220ba125c025105e020418f817b02ee0c8433387c481030094040882e82470c0c16d403f8032048c01f4081859a0b14040827b00450206331802508a205d40bb845907be0fdc18d80b90b7e194c09381630f8a009404087fe8247120414d402b8cc200aa043c395057501d61de8192807f05ec0bb801900e9009601f802510b500fe05d8123007e008c0ba8177059a0b1404382790252) (ReplayFast.packedGroup 6 0x8dc51c82a91a4613e2087c56f0afa1a3202ec059007209ac02e8a8b151208ec289856f09ea065a02ec38f0a2e13041ab86330de208442df8531034208640c48185000600140e5805d133e268c372899880bb09a4190808500ba0f7c0998111025e10c45234039890a043c02c826b03222e045c18b7d066e07a411e85ed0bde34e46be80390342019c24489c08323043c02c85130ade06445cd8ba30db22dca0c8c6f303022dba087c059021e09ac28b85bf0a2615bc0c8823b19da12242038038832313840cb410f80b209ac26085310a2615bc1088219046a1c2c2ac819106ae330c4fb81a1015e0c840c2801b0396043c4b043438816193403a42d98e7a0f520c8c1e30322102a135c26b14aa01641358125185e30ac3328b4484d709ac02c812514b6298451a86e514a509ae02c812505b208d413542d9969a1a545a1426b8c661c2c0f18c1c82430cdc0f4826b0de5026600e803a811f19ac4fd8219003a085401d827517a902061c082d880b3020402c803d808a00f202cc08f0a2e17bc02c8a6518e231bc04c8c6a811f315402cc081008a016401ec28909fa00f42bc834306a100f627e81b303360ac401e81f280b30164047812516ca28dc5b182730dc21aac202408f8a2e16fc02c8081011e318c5aa8bb90af20cb41e9408f96aa15e42de832d08c2277a02cc081008a048402c4045808a023a090c4f704721b8453980cd0dc2255c256801d13da2bcc090809f0ea6163227bcc950d0e3232256c6e10c36255c10c8559031619544f6405980b2318c53184f7177111d6190867c80b3020405c8059011f006c04740598172145c28784c10b7e351c2988a631292318411c878d0c3609a410c855913be027c19080850bb201641ef81cb0266062c001812e829f03840a7443184e2190219dc34b067510ae1718646882b0b0421543798186161a0b6c43106f104fe20a813e80d305b40344389802212b21b5cc0f04ea0fbc20e832d05fe0dac1c484748b4318041ea836b8756192a090cc7116ca255c64a873b15e50206090836b010201b22a9c3ef0a8d020604083b505fe0cb436f8c22810330543218c2314a602045a144f784ea02021b5c0b9182a30746118c21024a0f545a1839506d61682090c485024105961e981650b760f060ee8d47078111661da82ff0e861162242c3b50e8615e405b845988b20dfa090c48509ee01b434486910242194c530412184e2154c090859a8d13121427b806d04e229446098081168113de2428689017213dc347469596a62d4451a82730d270cdc1dd44f78a2e144c26086530b7e15f46c78a6108be1bac19b81e709120f7c134808d13ba052427b46918ca62d4a347c653189d1a265288c1304e61aac60641b7898e1c640db819c8c0302e4300468784e61aac370823914e119e61ef841c8c030fcc300448594aa30c461784851855188604c872b0d991216242809881af16bc695854501ad0e8e1d182350422188406086e88cef1f543eb8db2806300c41064675961a0e0c67246698cd2338a325c3b10c95107e220841f0b3900c60ac80308ce709a4356466f81b60c72186c333061a17aa334c3831615199e1de81808bbb0cdc18c430d9aea0d7a155c1db06f5074601c82ab0ade0e5469c81d106fd02b618785dc803300642a48201061a10dc056834481cb0794072466584761c2a08fc1e3023d198e3cc8b508cc325140078ae08cbb00544ca42138b22084a32cc2df098511de19084c281df0fa407743b983d61bba036c3b900da01ac5da8477176d195619081cb0bb10ee60368bab175201ac5d3836701520a045db85d104e62edc1dc85250ee20cb421c82fe8ca709cc37087a3076d0966148825908c5194600c800887f706e41fd440d8e12163a036c06d17650d8611c86e080db01ac5db8baf081a0d845d58bb5176e2ec4199806d16620a545d4406d974e2ec41998bb7077202dc14085750a4a0f7c1be860106fe2afc1c383b30872005c1638765095a127c0368929037211c2292c52506390d860928b31176a0ee45d38ba90aea1e341ac858f072a0d82325c2c70612090a324c5cb1b81191e175828e8987145c261453b860612ba25fc3bd0cb112ae199853a88ff0ef42f5440d976a10345d244778a760ccc5d8440d976e2e9c5d482370aea15840f28bb0878f129c2374369864205da1b0c201157e17cc494426b878e15aa121c24305f905d610c8dbc80d72fc45f98175175a0384498806b09fa08b45648bf504d608fc59c8bef062f0e8c16b426b82ea06cc27e877505622f6c5fa822d059a061406982190046084c2378589097e2fbc2fe826a85af0da405342d3873e0a4a155c33903d20b5a047c08f001102be11b86b8811f006c0df8549062e1d54186808f015d05d65f98bdb177e08dc5f78bf50ad22f32035cbad00d603845d6806b00362f6c5f98bbf046e2b2400b86b880d72fcc498817517ce0c0c5ed806b167208e4155406b97da02dc035837b06fe076c21a87c685570e9c05185af0a8a0aaa08bc3a7014610341fc406b975a01ac0708bad02ea2f9c5f9811700d60e5449882930b5e12d425d84bf029f06cc237836108ad045e5d6822d09fa01ae5df8bf117e62eb41ca8bdb02ea2f9c0358ac9002e045c49882cf02a206fc253847b08dd045e0ba814f17cd01ae11b806b1262054423f811680d7))))) (q (q (q (ReplayFast.packedGroup 6 0x2dd42738091020e2dc2048cb7503862cd202dc08f046e00e4048805b017f3714083800b078a1b8468a405b8122023c11b805b00d609c435d87990ae2002c0c88c3e80b70244047805b01fa011405f8bfb0362262a07ec1131895016e047803b0492016a05fc3c5001608dc0f2811b0225024604782370076092405f819f020e0a240488cc11992258c57f810309ce03dc33d4091820e024205fc237033e0a0405f8cb3197201ac27381b6817f016c0488bd3199203f44b14091808a307a02dc09102a608dc10886f1000218cc1ab8219050a14bc15081a104a205941c78185070a072c23d84810642016c05f874682cb190c0364091840202441ca8204811f00ec0b28c61011e041c648408f978a320c64a83ef020a27ac01c808f12aa0044384836b003a1d62047cc8300720114047836a82cb00ec0b28b5f033e07fc0838b6083ff2d545ad8b6509ce2ccc138828101321d441f7861d065a1dc469c82ff06e619f4173876882cb00ec0b281ff00723714005810704721b8464941ff807605940cf8239049218f4140874503fe082e63f84e7190907fe31e878d0b1e34e438481ff09ce255c0228c1283ff254c2b981fe82cb00ec124816518bd070e14081b784ea1d120cfc439087a0bfa0b2cc5d18c6139c11c810717720a0413a80fd0e8a252421c82008237119c0e5859e822701b431a866281ab0f7c042409b8c6a1b94600409989ce116a047c01715e100ee01d8099193a33ac66d8039020e023c5ef896f02a61c9c2a885b919de09dc1f7817907a6021408d81dd065a28140a480490135026601d809916de2e7413986ff1699026601d809901aa330401c8dc50016194c68a40d599820a240db83fb01a9026601d8039011e054c04c8cc30ca6345a04cc107013203560a9868f03661bfc266863e811f0fec2318291098a023a04cc10719662f4466282750f1a163c69c870907a6087c4b0408f83da091a01dc08f0076026459b810716fd026601d8289011e026408381b716e22d3c0d984fd0eea11bc11681dd089a126c0c281cb01aa1f745d140d59742139c13984950e56070a04ccb35167e05ec036403b81aa00ec1448107036e327c04c81b309fa1dd4237844d03ba126c0c281cb038a33c42bb820b092a139c679409981aa00ec0838c2c807703541448107036e0fec01d8113013206cc27e846f056a11340c281cb090e05943ba81dd02f618ec4c8417b84e61bfa0b2ccc7199232d44fc896315fe139c19080f70cfd044e01c8dc50016307c3298c50820f02e42d0803881ab023c01c806d036613f43ba81ed048e14742ad851f08dd02461d883ab00720c2c121408f82160a04047809101aa2de45c08b8307de09dc1aa81dd0eea2d1206ac2710dfe2d4413886ff16a62d24266827109ce05941f7832d06aa0bfc17d8491087211a43b9409196d62d9c5b98b7504ea139c3a883ef065a135c17f8615072a2d0c2fe833d09f9023e048808f01aa157467a80e10552041a06ac08f012203540228153020f09f40bc40d58122023c083804512e61c242be84fd0cb608b416c8b10811f024406a8ccb196e32841f7810501c22594206808e820b021433685be81ab024401c80d51932328c1f780e112b21c9c2dc808513de1d7c3ab40d58ebe00e43ab80d504ea00f41ca83d481ab08e465c89fd160611f4190804512ce1c9c0bd80f70b720354089831a81230994048826502160a040828c31184e2b5c13b84e707de0d0426b81dd0c3a118c2f9893a820b08e41388561042e0ffc0ee85890b1e162c0cf870d0bfa186415a8247057e089c384835909ce00f408284b909a61cdc1cd83e504a90d660dc894684cb308460a86431846154c60c4091985e04440a9865318a5011e0488046820f08e4138827d0ac103f613a840d0f1900f6273835880770994083403981fa00e401d8125147900ee07e8039150a29e454c8a9501fa00ec01c86e5007a29a207ec0fd00720d840928b7886c300e41b080fd08ca12a40758485171912a601c8485171d11960928b6a81fb00e401d804506c203f4254801108ca336c3328cde88cb11941e28d0a8953260c232896a81fb32cc4ae8c99002203f21b0c03b007a00e41b0812516b50d8601c803b007a316401d803d007232146338045129e00441b08c8288b312a4008804b0ca224fa01dc03b0072309a01dc03b095a001401c8459169112b601c8c410016310c1b08c1887b30f6423741c184e2070201dc03b007212a461f83b5984e296460c8c4301b309cc355403b807601b401c80d9076a0bfc1968c3f1882296460c850d18850ed61da8b4881b300e461f8c271882190c52c80d91831118600b8ada81b308e406c405f87de017a218c0171581102e00b8aee83ff07fc2a444078022250a202c01715550d4600b8ade83d308dc00584f10323072c2334039832200e41da820080bb004449d403983d2017451a81e90072002c02e865d007601b452a8a6114be09d41f7810509ce296a154c01112e109ae008894a80bb01740f4c0450323054c01c405d807201745a2819116a62d440758b4283232d0400585e9002a26ec01d8b4300da04460dc84cc80bb00e4387803900ba005c571405d8016123401d806d029609d41f7805d0a2208e419b8c4c80bb052c13a83ef084d016611b84668073049401c805900ba28ec51f8a43148a) (q (ReplayFast.packedGroup 6 0x2d0c60a80b9174e09d401e8c20827702e40b88c3117521c3c28b85bf0276309a0b8c0b7017205c400b849d080a2b8c141803c82e302dc05c81710aea06ac0d8803d02be31020d8cb4905162d420d5c379007a2ed20b8cb5318a607045db41238186306a01ec3a7007903ae19a8122819b16cc1af40938126313c60e8c2b019a296c0b88c4d14b6313c60e827301d609646064171989a101c0758112819b024c60e8c4f18563134066872113b6005413986e104b208dc60640cd81263134177840712860c0c0d5809312860c0c2038c1d01ca30ac1b380cd187e313c13981570dc2145c1db82bb065a187c0ee839902e208ac2cd84d683570f3c15d41138a26044c6064093812606ac6118c15168630641998295184106ae0498c15036230641998c23035601b43a88c208357294c19981ab0a1627542418d43091106c604980e5184230641998c23182a1d4403685c300160ccc1c489390e4219e40be41ab82a6048c49c4191870e094a0aac2e90c55024e049819102be005c3878ae304e605520c8c09303221c84199848d02ad06460af800b1a5a0dba031c5c300c6007a0c0c7090225024e2308092825709cc095417d883e0df2049c0931812309c0f28c4304e6353c6204093984e194c621406382b201242a784410532018c13d82af012505565708a2502570ce41dd40e581ca0d446228165189903960aa80e5025610140b2812b16a103960728155987a0ccc56e801702ad0446139825881cb03940be8ad5070630841cf81aa81cb05f408880e5093a057a072c3330956304c0728c30822305f41998155030201b420d8111185d06060aa817d030206441cf84ab15c6298400b83be83570db437d85c6830306040c8cc2f15c2314c0c1c38304d90606199839f095630c42a583df0d0609620bec4611882059628b85b3073e1ddc17186e882ab05542038943188a0c0c15d839f189905560aa807d02bf0ccc0abc2db05be185a0aacc3d02aa24fc18182f50b5e358c1b6838315b505561cf8c40828b0044091408b8606027c19c81e7011504de116834680770e9c01d4037809600da092c27309ce1492012c00d0049046608c8946823700343fa81128233003c57141138afa09cc0e483c10a1d035e11a82d50742035a083c3390579040e3db81aa820308e418b40e384b60e5413c40ab84e60fa427381450bc61492047c1dd045a05f2017c039015600bc6058c1b0a2a312436c8c44805f00e4055894115ba003c0178c1a806f117c19b81e708e61baa017c653189100660228019011e08041ca870f026e2b5a00cc04501563104055803700d6006408080e30072037c22c810314b22b6c1c1818d046e0e8c5a4802f072a0db42e785911b56310a081c5130ade060462041018156306200cc0ab00323022071c039187902ae02280ab020600dc05580e3020e005c2e58100820f08042a48395065a12c44dc40e38072037c0f7806c8157011401c80df015600e40c189d901c61522055c03703de02aa081c32102061654236410395c60e0c1008549072a0cb43654101935206544ee40fd87d20212071c51706420cb430640bf872a1482056c18103d20ef2055c04500d902561c18ae080e7013401c81ab05fe02540af820c806f01cc01b8045184d029e22280970c35026e1c1827509d900de03980370136029c3cc8045187d029e0228c40813701cc04d403780e600640228c08803300dc00c409b808a306204cc5dd1a72043a039c0450131001e003801b015607642ac815500e60ca46db4099815a023c0568045007215241968c4518921d44623403784020c3c2a48037052102462a181fa811f00e4614405f8d8a12dc5ae4019807208041878549062a0a440dc846301c600641ae402f82b201342e182a706ea040401782450562024a01cc1250071016e1168374808f04d401f403b84760b5a01bc1b908c600dc02340398072016c67a8ca1007631bc676805f05521a145f1810719e1017e0228c2e8073016c01c8b6716f200ec5ab8b7d17062dfc083805f166d01be2b185fb069900e6037805b011e00e46708cdb03ca1b2466e856b020e34a4133806a8073016c01d806f011e08ec124803919de02444b7801119d6041c5ef828104ee0fbc28b87410b7e05b43e3867d05ce1cfa048c045185500e6047803900b601bc11d81e50d92167c2b7856b0ada072c69c842d096a02442fb806f011e0794364856f00b61c244b94091840215241ca832d014e0c6418f832102aa282a047c05b00de328c0478153193202440838c9e81232f241f784bf0a2e30540d085bf00ce02144f7408f808a3052037c05b007631ac02d803b18aa319c638806f04d6023c5dd810718d9023e13b85170c3e0262037c0451809016e047805b00de2dcc5cd81e5174613e42be857b1a72351c0488107173d02465d18273171a2cf41f78215010a08644e2855916a101be02d808f007208d403780bf01362ff435d8011189a01144c6406f996e01bc0838cc680df332c5ea83ef020a27ec1c78c2080b7023c11b805b012201bc08380fd03ca2e6207ec17d174101be01c808f00b602440cf82370076092403f828101fa2cec5ce82710e2e1afc3a2858f0b16078427485550c3201bc1f78b8880df109c0ab811900de135207ec2370f322cfc13984e70e89024602d808f046e00ec1248b6f033e) (ReplayFast.packedGroup 6 0xe0c18186130cda05142e785a90e520bb41898cde81ff054c125405b80b603ec0a9825501fe0e0c10e821b0a2e143c2e785410e52132c085811f0c9213cc035411f926a02444c1410b8dd20e741cb85130afa145c30f85a9060605141768313069601ac12282710c5223246c2833a81ff054c08f810a80b703ec0a980ff02160e0c02d88ef0c9223da02dc3830cda144c0a086e90b52163c1ca805b13060c84178815680b718243248dab11f6016c492410b9226246c10288e281ff054c181811f07061894309810b1442184c0a9818d04e6182407f410b86060e0c312839d072e042c336819f0a1e05142e785a90c3e087410d85410e520bb426583210646091446483d6823f08844d9811f13710886181866d028a0aec2df85a90c3e01e4590881f10360c840b9c32f063605cc17640798a0e14a4289858f04e636ac24784fb076e1e4c118822f03be063c0e78221005a164c03c42458a26163c1398dab07c20edc247823109b103fe1ca80ff1342056413c82a706ea076c12f83db048a0ab43ad40fb81f6257c6588389197509866958d1f0c4e0d7a07dc0fb0706098447583030c2627ea130c0fb07060984132c96704862572130c1530606184c28b85a905da0c8465b40fb935a2c0c0a98af9064203ea12ac15304aa098427d827105ed09860a98ce917ba09dc1db81e519c509560a9825502ca145c28785cf0a82092c1c180cb17c604d42798a0a84ab054c0b2836509f5094e5018cd912da0c8418187fb19c5094650086491415067e0cf845109f6000c026827306862a9a125c165161d067e1c1866d0a1e13ec2e7854104d2067c39441c387061ca40e1806b07d22f5a124c38304870fa4227423b846e25e2113c50f098209cc6a38d290ba9087e6868981018634b40088609152d08361f48273042a35942c78d3905ce03120fec1470eb20fac17381fc835309dc1f781a8840b0c841f480151a8902f605e810e840300644b541ff802a27c20a3c645028d029e65689f1046e005405341fb80221a2a0d5c333021e16c469c81ab05e507d600a868a83df086416741e983ca0a320f1c2cd04c1033e19980cf05e5071e02681288387051c2798cb8838307740fa41b9942225ec5c38d01001a0f120dbc56f0b1e071a0d8cb750b7a2f5a0bec0b502f9060e006818282db02d40b6411f87d2130428b85b90b9e0c6c1738dc081bb0cdc0f186ab078a144c333811f0bda037424c40e781ce0ba414740e5866a03920c0c335051e0efc28b841d08460f0c2df83e3049605da088cb4b00722d1a083c0391a05036e1fa85f481b310d40b4401f807a007a046c33501b501f619c835e805f141c29985170bde16cc19c81e70d56041c1c9849901ba023200fc01f005e309461d8111182d00be00f8c251876305c52b81c101b2060200fc019007200bc00f807d187e1b9c627419f87be169a0c1c09f0055037e01c80de830300f461b416d82b2049a091c095023300e40314103803e30aa07fc39f0742271207bc32108d900be0178c28818f11540814095812a02fe00f8c44815303dc15c409580c6007c56f8c4f003230fc4a183e9001e1792031c03d00c501b6688898906660d7a031c01f186d01762cc83f880a30f64238403781fe08f201ac3db006a0422012c3ef006d007e00f8025007a00e461d8c25182e00e41398111180e07942b082371871009601e801f007207040128039180e30ec61286d9182d00de04285011ad1009601e801f0072070449e8c3b184a060460b401f804a006400f803718522b5c02e8ba90c9e309a01bc025006e00be0178c3c806f00dc00f806d04ea174403e8025007a0254031805115aa170449c40958ba202a41408094815735a46c9840e80c7070c031409580da09d40cf877109ce31042ed8c2080c70f2460c4037823230c4624801f176e009461186430c52304c2ed8c42804b00f461a801f175630ec612827515b20fb40db401f807a06e4012801f0016017408c836f038200bc1f4829f0bd200dc139834f0cc100de56a800f1271009600c8ad9184a30ec61a8183182d007e0dc81b1004a007c0d881b9006e30a456b8c31067e24ea01bc02f006e0fa40288ad518061ca42e385fd00c62d0c1c58c2080c7096c13c8c21072a19c2028c26d0db20e0c5694037805e308c5718c1307060f1437480e316a5007e0d881b9003e0096028802f0dce308c5308947066e079c28980df0a2e141c012857d0b7e14cc01b89dc803f06c40dc801f00a330a43738c30803f01340d881b9021600bc04a8ad5184624e409183e907520e0c394801f0b92171402786190a7e018c5a180f7018e01442688c20812b00bc05f80ab012a09b205fcae3128e037c0318b530ec2314a031c04d02b2018c380825b07be05b41fb8419075e09e4093822d017d06c601e8c251876305c0d8803d0ca630ea0dcc03d0372070e6198adb0032003c49f41c195b2003c49e41b9876a00f46198c19187a309c56d8c4304e60e0c0dc8b490d3e31020dccc43184e3064139801900c631041ef840f1b161ca20dbc7290b9218642078c388207040c11541b1984a305c36c8c0683570b7c3ce4171860604ee19087fa81b70efc06d841c8227196414740e58856140a049c44b086e10fc079403d8126039405c80b7007a30746278c2b06a22ec45a686bb022500f609d8c23016e))) (q (ReplayFast.packedGroup 6 0x9c00480b501860b3c5b6821904210026026801b001102b613884fa814b030c308405780ae009c00d80a508fa143c28980ad1a8e15bc1b88d6d144102b62288a20814b009c03ec01b00f9015e013801b002a143c2898d470ade04e4013801b002a089c25982cf043213ec1388015004e006c02b407d844e06fc317407989f6174c3c9406f86862a2202bc34300ad01b61db84fb0f26077c0f0821b043a361a02bcba31802170c553402b818e1672013c0270056015c4b988ed121e25a401c896d0492080202bc0270056015c01c806d12be2434475838304c901b6015802700ae00e403688f111c623dc477838304da23ca036c06d00de246c48980f707d20e5417f832d122e049448c406f80de260c4c08273046e15840f2897e80df0e0c06f81530642015437b8993126a08dc05683a31206249c0ac825b01e6263c1ca81e50a7a19cc2b0406d807226244c382370ad2261202bc95b12f625d411d856880ab0e0c016c6390189009e015815300aa009c01689af13fe00e4501838304a100b6016803902a6015c4da89b90dce26ca02bc03902a6015c50c8a1f142a0e0c06e83c5064e268c4e386e901c6274a02bc03904e601e413986e109f61e4c1db8231045e08740fb81d31b4a1b7433b402d942209cc50681e51a9e283a013c0550056054c013802d0072145c2df805716122c4407e8b0680af00e402b8ce919c20e0c190805b8c2e178c3744057807201f41c1864900de336a016c15319ae227c44d8cd100da3352013c153014a009c28b85bf0a2615f40168b2d164207941e285e101ba02141db8abd15a219cc519402d84e6016a013c0010a7e145c2d485130afa15bc06f8039005a015c1c186e9072a009c0f28d0b0642177c30b40578a2e16fc289857d1a0e344404281e503f60f142f080dd07be0edc0018b9717f22a7c1348352805b00e40164027876e064c0cb81c5041e0324065802700ae0bb2052c1530a2e16fc289857d014a33e40dc8d01010a07940fd85e101ba0f7c1db800517d62a44134854c814b054c289858f04e60edc6b681e519fd01f645388a319c601b4673406f83ca0edc28b85cf0a2617b41c187290dd20e5426784df05fd01b628985ed0afa15bc0f285eb1abe139c1db823d034606940e7849504de01ba016c5130b1e09cc01683b71ada0794687405b8a26163c1db8d6d03ca2caa016c5170b9e1ca41c1836d0846000429f84cb0b52144c30e858f04e636ac01683e1042a1e4c2478231045e0c14183821d039a159202ac02b00aa27c44fe89ad007227d41c189f30b4a370202ac02b02a601546518af51932325c01c86dd19350156015815300aa00e457b8caf194a0c8428b85bf1956021433e83df179602e43008ca906fe12241ca8a770b3a016c5b440558056054c28985170b1e180c2e785bf0076015465f8cb1197a0c8418c8085046e35b419684cf0e71015606f81530a2e16a42df85cf00aa0e0c0e1836d072a01b403e8dc119960e8c5ba407d96d60e8c65b406d82a6096c17e82ff04f203cc180832d02920bb4214832114f1016e11a862280ab2c0c07e8af88077329c57b8caf032a3292015c153005600ec47588ed11ee1b8411b88f4807700ec02a897312d60c844b781e5066600dc4b8405582a619b428985bf0afa015402d83210986263c33e893280b7260c035826712fd015633685b300aa057c4c785130b1e09cc6b6898c80ab144c2c7898304e618246d586f1076e23ec11681c1124900ee0a9895d0642130c4b0402b80aa054c01d805b01820e14036830300fa03340ab80e70a261e4c1db84fb065e163c0fb821d042e074c0c78585014a00aa066c15f136d03060608a0b140228140f2833306be03342d685190b7210b40e4835b0639030618182ef02a60aec03e815f01ce286c1ca80b906f60e1c4cf82790aad01f650a827300f30edc0f28a1280b700ec4f9838913ed00ee03e830300aa054c01d805b0cda144c15d85bf0b5215f41ca807901030c8404282ed07be0e041bb407999c201ac13b8d1b19b5016e181805b0cda144c03c85a90afa163c00280b7005a12cc2eb8b3e80b7144c02d8079000a1d6201dc07d00aa030405c830305de054c3368145057616fc2d4839501022c1c6708cdd06f60e1c66d852d19be09e401d8b78818302e40a98079860619b428982bb0b7e16a42b78395010201e40168d0b1a3208dc686407980f22c8203ec30300aa01f464c83210ff6327203ec30302a601f428b8513057603042df85a9072a03ec00280b7036e2dd45b58475166903ee040837f197201ac1ef85e680fb0c0c0a980b90182145c15d85b30b7e16a41ca8081197232d41bd8cb3070e01f465b8a79007609e45b540818642021404082ec81832be41c48afc80db0edc0f28a0480b701e4568405580b6030c0a980fb00aa2624036896c80ab00140a980c30606030402a8a0303ea338a07dc05b018600140a98c9b015e32f2060c9b5102a204458d866d0642055c15d85bf0b5205ca02dc05b04a6016c07d815301fe01544c4806d8db2261202ac05514321b6450b4055860610043368d2b0b5200b40368d06805b09cc27d85130b1e100429482731b560edc3c9818f005a00ac060805505d903fe0a989b5122a2c9c03cc3030cda187c03c405b80b6054c07f838304a219b42e7810b0e5225cc1f4896a8217) (q (ReplayFast.packedGroup 6 0x9c0ec815100ce068400e807b071e054c0468091844e2bda046c01d011a02940488b0115fa04845144091835609cc0968a2e811b2abc0d58ab880f72c645818b2d061a246a037c03b004e07640a8806703422c1457a890f061a2c2a024cafd041a2c8a013c049001200ec58289af15ea009c0a881cb064218c4585406d803a02bc5804059819a0dea01dc03b00de0064036801d00ce054c0d0807b011a01b40ec801d00b102360378cb7011a01b401d801900de007401c821f1a0902360368067034200ec00c806f02a6007403dc039193202c46968075150901be0368559043200ec00c806f00f60e3c00b838301120c9c09e83e90361022600e80bd068607f41068a4f053e291203dc0670342007401c8433017a02bc2838d1f032607a465e406f80da007401d801902a601bc06183831a5a01ec3248ca280f70d0c3248a8c80df00e417780ff193607ec671406d8076012600c80268077026400e803b03b20124666805919ed012604c801d03b2012402c8067007606fc65b898103f63422024c09900ce00ec024806d19b20e7c1c1862506060f32036cc9900ce06840df896b19b608242f58b790ade02942d8852d06bd012666f803b8132197c044803b0132019c0d08049195e054c03a8a90809301bc04c801d0112076402c808d195900ee04c865f011201bc04c804f0122156410c803b117a22e46578cfd02a60e0c056821100da04f45f58673170d00ee04c801d00f61d8c03780890122156411281e3043201240468ca702a60fa41c180c3007635942e2826909c614fc0ae84ff0195024600e80a503b20164083808d071e2da2046c273002e01e2044c0990cbe01bc04c801d011a024400780d70182022407280eb1501039600786dd111a29ec05784b303010306007801d044e0d0c3058a9f0b9e16a418180c10289035e04c806f011a0244007801d01ca0c0c073838301ae18941ca864916ea0764233822d064e0dd45eb40e7803a076402c8cbc81cb003c00e82270c1602bc2e785a90606051468980c187061dfc3944091803a0304048896711f203944af4091802e0242060c01d0182257c1c181b512c9030600e8017044e12cc03c85171312249c13485cf023e050c2a7408d80de026400e801701ce0234181828f0182076402c8a7e818307ec1138aa2811b007406080b70122023447c40e7802e029406080e7003a0e242598b6e81cf029400b801d03f6089c2598b9c81830074060838f1241030611380af132502461a180af120101be037865f013101be037809912d2007464b800f0a26043c668406f8132197c04c806f0182328c4ac8c9b01220e0c07282dd1792370453a8b670b8e34ac13081370525030600b801d0a26043c0608ce280df026403780e716ce029405b8a7500ce06840e88c9c81cf256418180670342327425783330a4501be04c8017003a144c08780e7014a01ba073c0170002149c00e8513021e019c4b781a10a762df2062c3350b6616fc33785a28133031404c8009199902660628099001227fc66b8249199d026600480c513fe335c6688321192e009c00d81510132072c54181a901f5031600480c4818f088c07340c5818a336c50080271932006c0fa40c58012031c07e8321023a03142618c9c823b009c00d80fd0642031c0a881cb0986327467780bb17be37142968a8909c2019207ec027003603f44f7410b80261e4207fcccf003225b206fc275004901ee03d8aff01fe156410c80df00f6005c2288cc681bf01ec64f40b18186336203dc0ff003a01ec2ac806703b208641c881a104c608a414e80b101be06fc0a982a5015a012c03540df960e2a1400b807481631564033826304520a5c14e821903b20074024812502a633741c780ad00d605b45c540a5816e1d5a03dc11d01fe042c03381bf0ab2019c1318229003a01ec058804b02a60d0c0b58a9d028e293203dc55900ce098c114807b052e0e3c14e801d009202940b680bd17d207f467d40bd81be34b2052cb93018634b203dc55900ce098c1148219003a01ec058804b014a054c1a18a4c814b054c056407b8ab2019c1318229052e0e3c14e821903b20074024807b063e02f409c81530a2e16fc18d83df014a04bc5fd41398eb202b469c82870865042e07f8067037e042a092c0490811047608e865f01fd047601c80ff00ce0684085811d1652054c23f411d803a0474007822703f6345208ec01d131606ac4bb410b82a6019c0d0847f19d503fe07f8009193d03fe0138009018e03fc00d868a81ff002467540fd8356281207dcdc517b103de4fa83211961039e0de818481c7258c66383030c2503761f6806a819b05f40ac813f0555031600480c5018f005400b89ae818b00240628a0b135e280c36e8a00818b002401380570036144c0878ce302ca33d466f8249161d03063348cef0c92336a02bccd7160a333c1248ccc8013009c02280570012005400b89ac8013002402b80270a2615bc00d858f027207bc0b340a787061bda004c027003600246e2802700ae029c00d850f0a82145c2d980af037e054416782191602047407a80c905c632dc6ce8a7e8013015c013801b001227c44d689f5070606d44fd400980ae009c004801b037e05441678219014e145c28780af0b7e15040608b010706032407a811c818332c41b48a7a814f006c053400980ae) (ReplayFast.packedGroup 6 0xc0c010806e816f02d41818021017e01be05a806f013d028604f80af016a02e400280c915ce2eec60280a11296031c4f08047043202dc0c440c795ce02844a580bf813e019c05bc1a106060102050cc55016e02e45dd81510396028463840b7802e2b9a05ac039000a02d46328033184902d601c8005016a2ba40198ad8816b00e40648c07017200e45de8c5704e200143ac87950be606fc4a640af812a031c0048aed002e02bc063800918d200141138c8a813f027c00480c3019a02dc05f409f819a02dc04a80cd016e030c06c809f016a2f0429b860f000a160a06dc0050cad036606680b7018d03360918009000a030c06c8123000a00cc06d81230012001420980cc81b72d14002800901b5015602a8b5681b700cc5ab40d980662ccc05c8b5c81af002408840cd8cae2d52064c0050066048a020c041095d031e2bf809481830e0c64540ab87de02aa056cc65180e15640118c5715d208641c184db18f502a624f816f0e39027e0618c6880e305a4224807080e7197c0a94031807201cc14d82fb05fe0d8c018409b8a3a11ba037c72d18220e9c15d406980de3192030c02300b304141f48c62807f09a409781310266052401f820f0151008e6048001804600a463e865f1902030c633801d129e004469680008053008c00e8c67190a00e46398c5904e600a4030402398b2016463e802302a20b3c0e5821918ce01a42af402398b2026c639802315d501ae6e280ca80b3319c01c8c7300b2006c0df879500d309cc642406180c2026c63e406198122bac642894f0606016403080670ab22d6c62c81a10432319c25782730dda14aa030cc0900b2316463f8c85016e320c3ab80cb0256319a02cc9e5129e0c0c0088c83190a2bac030806b18ce02e4575894f05de017416d82bb16b6014c1ca80590195018617788770d0204d42c782db0576319c1d38399074a09d410b8d8300c231fc029823307ca0cc4034409b929e0c0c57583830c26320a011c03918fa005c0618c670032253c6048c8100021d5c64289e5013609cc035804d1906082c3b08b5b02b2096c0798395071a0f7c2a781c700460b0c0564029837e1e52000c0cb18b22bac00085f118fd000628b85cf18121ca41c1836d08460e542d480010a4e21dc43981cb018200744f2809f039a031c0c182ed0052095c0d38325064603e422340c786020c0c17e8c728183031c28785410a261d640c5818700d6086411281bb0a36186c06482c516b608b407a815b01e102ce09780d9024d020e1a48c7680a7014c639833718ed014e19c833518fd008e15781f104f5007e011801f0066007c0d9801f0eea007c06080530c0202e4001801d0106023c0c280d300e210540f9827b040e049c059843b078e0dea059c4fd003d023e0eb82cd00e20acc0cc82b70b9a13ba041c01f003a000c05c860105820b4416481af044607cc13d8071030a0664093812f0122036a011c01f006602cc060801f0006001400e808f036613f43ba80d7045a0ac422e8185018e091c13d82190046096c38e846f02120c24252848b063e0cac2108417089204bc07680cd072a03745468083146503762368a85145a266c04d806a811f03745418a91003e1dd427e808f14ed037606e80b3011224045508389152d037600f80dd016623f41818a9b003a267409d8a9281bb007c29a801f0166037431b80e51536267447e8171152503960728a99044e29e2072c0e512060e2455140e5844e03bc53e40dd951a2a245438a8b09562a12028c051003d035e00f81d502fe066c391819c819f06bc2ad8184819b00e453d8a87099a292a065ca7314d2048c05e8a6b07d2032c4cb80850b76358c3948a268197299451380bd14d60fa439485cf0b2215640ba8a6280bb0e9c11c805c80a7002405e8053151a28ac52480170eea07740bc8a7480a7014c0658017149e002405e877503ba17e452340cb801202f4019877509fa002c00e81dd045a032c2128a80819709d410b858f0b1634a412786b51331014e00480bd1466288c13a803300a613f2060c0cb01822a3c00f84fd03661dd4158810d03e6128423740cb94de002452e40c18182290452e800914de038447f815306060aec1d38aa4818329740048a6f00a306cc38084fd0eea0144120820703e502f651380170072299c534815f14d902ce070801e8163012c3a54091847e0242057c0c318b502b611580b30c0d027600a89ec813302dc0c8409184820b32044c08902c902360048c1681130b94175861280f7005400b89aa80ab2d545ad8b4108262d645b2803916ba015419089bd003a089a02ac055155901d66a185dc80df0024081406d80123094024c009007900ee190810a804f0fa406e40098076009c58380490032002400e806715f2054c0d08075017a28b2004c0270076002458340498076009c5838b130012019c0d081bf12260c0c0248b1b07ce2c7a024c03b004e2c4c583800900ce06fc489830302a606840ec801d15f20d9c58e81e50bd610942b3856f00d6137404e85b10b0236e4149831f072a1e3c1764027804e15640248019007601bc10c8153071e01b401c801d044e0224593406f8092009c00c801d00762bd448781fb16150126046806f0076009c0ec815100ce06842ac8219003a01ec0a980490122054c0d58afb121a0fa4324830305ce033a046c03b00de)))) (q (q (ReplayFast.packedGroup 6 0x1c01c803f19ae011466a8cd1199a00dc00e8020806f00e4003803f009201146668cd10c02335466b89ff064206cc01080030eea077401b852d0076033c0698012807706cc047847b0b6d008601d80210eb9012601f80070072334a022c039007e001c02283cb13fd011601c803f000e33345ec84e319ae0094582403f8066002c002803d836613f411680358122014a00bc00900f5001e003803519d600d401e812300722c2c677801701c206cc4b78067060628146768cdb0642142405d852d17be180427e822d022e2df404c804b04f100f601c806d18d500d601a803900da2b9c00b815f004500d601e8035007e03840d98cdd12d6019c1818a01160e337c045801f035a13f4116811716f2010e04880d3015d00fe01e80e102a6027a01ac03900da305462a80e1036632744ac806719320c0c09d89ee8043072c310801e800f0124003802118ba00f401a89490712000201ac1510396008c01a801715c900d600d80050226032c03185c313be2ee4190879d0b6a14bc6b58ae48043011401e8007004600841ca80350196018c03d84c102be0aec298895313d20c0400d8151037e0c8402181cb0f6100d60aa83be8043001c0118039007e032c010803505be0a3a010c007019600f400b815315de05440e58020807f00f4003806300f6001c0af89e9007e0412022c007007a00e400883030a2e16fc2d482db05760e54011804502be020403189e8806b008c0228616800f001401c81230e021dd4003801f0026014401a804b8066000c27e83b3075a03a405482c6806b048c0028007003e00d401c80e10e021dd40098051009a058402540518366038427e870108a611541888457098e0244069404b87fa012a026c065009900d600284fd048200cc00180e10e02056403b83f300a20a9c037803507ba115a028c039029e02a41e84007800a048c27e82410066002c0d9877500fe07cc028820704061c7423781850602129c043804c800b001c09183cb000a001c05c8122800b001c00280550a0e34ac03a806b011a32dc26085b906421e74661408d8a26180c09183a70472028c25d830101a101d60358007000a048c02a85071a5603844758303014627ea035c5130afa001c09181b309fa08b43ba81dd038a072c029c1630309013e0bd8a10800b013c01c8007023200141e589f0809f013c0298153000a001c01c86531421014e08c80e1000d013e00383cb0231004e0f581ed0589001601c8013000a29dc0278039194a07fc19080751951001601c8013194a32bc60b800700aa014c4ad800d0a26145c2c785bf00d6000c57b8475010a13f45e583df045a001410b406b8072004c221800680a700e40098ca5195e305c02a801b007632a45e584e307de151c6564013800e00e4009805304e605ec12c811b1279014e01c8d03007230ec0038055047203840d9897b001a186c05985170432138c2df81891632000c06a8004802700e467c8039186605ec003c0550072004c0298007180e01ac01c89e3011a253400d8015016d023601c89e3001a144c2c7800f04e61e3463c406b800e004c01c8053180e01ac00e8039044e31ea035c0130072001c00b8ae880a7004c01c8c5700720232009c055012e012400980b51292014c03580530196125c011406b8046032c19a85170b6613946304013812e02d402489490162006c01189df001e004c28b85bf064211d40bb806b1771004e04b804900262b9204bc049004602d404b809f12a600f400d80b6812f008c00a80170816054c4d58053017a025c0f3851909f2003a05ac055016a01240088507013e34ac18180a3191902de113800e816b000401e405580aa02d40008b48816b01545b5812302f62e3a02ac05516de015405a80b70ca62e7202ac0b502be015205ac0b5016e02e60708152816f02d4004841300aa057c5af40b5807a015601c8b69016a015409180b7036618bc5c340b7816a015401c8b690ca62e1a05ac36701ad02ce2878d4704fe0eda034c03900d102c601c8c030092305a057c23f04820b12049c2ff0e86024c1a240a18a722f9204fc333083a0be41ca803f87be012a002c005007d024e0028092813b0014058409b800a02ca047c005011d025e00280c480f300142774077800a04a2037c00501e5019600281da80c700143ab405b800a34b2029c0050e410136002837a809700141bf4047835e026a022c0530b2d0106026816c80030024000400f8046304c00789570cbe27b404e804518f611dc647400f991e008c1c48c7b0082003c4f6404180460c84647838918f6004401c8c8b15e6030402d403b800a370a018c32d006100860f383330926019417085f0801f001400c895718e200e4645801115e60e0c0918c63003a144c09e83df0eb201e45e385bd009600fc5b2400581860012003c009024500160028009023202ba002c0c9014200142828ad3000e054c06d8ae4800f054416781cb043209345724005814202bc01c800f00c602d400b8021000a144c3ac80211292000404f84c10aa2363c01d80070196052c26481d900ed001e05c8006807700044ef8151039600ea010c0b9125602e4218809f059e08642ff861a801f028404f80af016a02e418180b70042003c4e484011a56028c5e2400f8606003c4ef809f000a011c04b8040801f003c04f8005082219340204021816a) (q (ReplayFast.packedGroup 5 0x5600080050012008c32f8151059e072c10c8015001e13ac634824913c10056002800915ce01f4007401180e6005a002c12300120064572800502460064008800d002a00244a483030706009200cc123003600ca00ac001012a0024070802300120384002865f00b2277a008c01b024600cc0918009003225240088005002a032c0118c5d0da2003a00ac01b00b6048c00480150066277a00ac01b0246002401980148037048c00d801d0069006e27e822d003a006c016800d006200dc65b8303000a0b4c1cf86130b5e0e0c6a38d63096a2c0c57a84bd042d00de4ae8031800a0224665820513f500b60058005005a0e0c58186e715f100b600e8005006200b465189ef04863262018c005135a2c0c1218af8805b00dc65b801d006e27ec27e8775056208b400d800b064200b40184037806e13f43ba82b10366007400d800500760c7c01e82070072010c19088eb13fa27dc08089be807b06cc023846f059a128c0c24039836600141038038807700dc27e8775056208b40d9801d0036002c0028031040e00b401cc04312ba32e4659810116d500b600280a7005900c60d9871d008e0c0416682ed030a16a410c8212805b077424d820703e600140168cc517ae00c408a4037800213f40d9801d000a11ac0fc8037001a33244fc8cc7056a0434660846f08f232d427383210ef900de002846b0036038a01ac009000a01844ef40258c263182002c0011836002462d80e102a600140008c1b0012316c27e822d036600d464d40058002257c64d8b6d000a00341818afb00ba32f2002c00115f6000460d800918b60f2c000895f16da000460d800918b632c400287270dfa13f42dc8545045a0c642f183f8802b00040308c5a801b048c01c800d13fe00244f1804f006d00360008057001200340078009001a008c00a824915d10036012800c802b0054000800918ea00dc3298cfc801b00f401d800d005200da01ec00100ad00ee4b48037002a194c4bd4039800200241e580ad18e900de0008ca708060004653800918ae32940d98067195e090c4f84029836613f40cd822d03ba0082012c00101c20252010c61b0a2608642be8d310309001e0eb8184800b03dc000c1190012008401c800718f2315c0348c7b04e631dc00280cb0d260002002c007004201a40028119001200e40128c7715d231e462b8c7b04e602944f1817d005202ac5de4025800e00e40108119001231dc034800518f2315c63d827307be103c1aa861d010634e406580a513c6021401440218246001c01c8021006e138c5e58039195e06cc03389f115ee00946524037800e00e40108c97000a02740ff803c8043) (ReplayFast.packedGroup 3 0x5400887750026089407083cb04320ee41f8829d089a00143ba81dd036608b40a980410032005c0108be0802f000400b8675029a2c3200cc77503ba274450380178e62001200ac01103661dd40c281ed0599004607084fd035e09740c281cb02a618b4002400b8066002c0148004800f0b2c0d9877509fa0abc151800704f5003e03c80710135002609180010022002400a801715da00640048023001e0fa400d801d020a26aa00dc227000900660048ae6802f002401180010012003c36e8c69000a0004004801713ce0c8413980df17821b8430b8105076e017c19683df005610ba00bc0050002002400e822718d1))) (q (ReplayFast.packedGroup 2 0x4c0088123000e000c019801d0016280a001c00101c2054c003800b19d23364001832101762f72001c09d0005001e00a809d01c2000e0198775000e000c158845d001e01e421d8092802b038400a800b02a62b1428b85ab160d0056005800101c2054c36d80270141004e09184fd00110046004812309fa) (q (ReplayFast.packedGroup 1 0x1c0058cd8800f0034044800b19d90016000800d01c2054c18182df0a2e16fc0bb897d01c200341818153011225c40028089005e2632001c0010012) (ReplayFast.packedGroup 0 0x48c00480110006007c0008005001a03840a98605051e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21414 : (runProg 6 (evenMask 217) (s21414,get4 s21414 0) p21414).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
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
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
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
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 60] [15] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 60] [63] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h34 h50 h67 h74 h89 h98 h116 h117 h118 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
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
  have u114 := (R u117 (R u113 Z2507 113) 117)
  have u115 := (R u117 (R u113 Z2511 113) 117)
  have u121 := (R u117 (R u113 Z2515 113) 117)
  have u97 := (R u117 (R u113 Z2516 113) 117)
  have u81 := (R u117 (R u113 Z2517 113) 117)
  have u52 := (R u50 (R u49 (R u34 Z2525 34) 49) 50)
  have u54 := (R u50 (R u49 (R u34 Z2528 34) 49) 50)
  have u58 := (R u50 (R u49 (R u34 Z2530 34) 49) 50)
  have u18 := (R u50 (R u49 (R u34 Z2532 34) 49) 50)
  have u119 := (R u118 (R u117 (R u113 Z2708 113) 117) 118)
  have u125 := (R u118 (R u117 (R u113 Z2712 113) 117) 118)
  have u101 := (R u118 (R u117 (R u113 Z2713 113) 117) 118)
  have u85 := (R u118 (R u117 (R u113 Z2714 113) 117) 118)
  have good : Claims4 f s21414 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R Z6174 u74 74),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u32 Z1221 32),(R (R Z6984 u89 89) u101 101),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2347 u101 101) u125 125),(R (R Z7488 u123 123) u125 125),(R (R Z2347 u101 101) u125 125),(R (R Z2347 u101 101) u125 125)⟩,Z3855⟩,⟨⟨Z308,(R Z6448 u125 125),Z308,Z308⟩,⟨(R (R (R Z1517 u85 85) u89 89) u125 125),(R (R Z7117 u85 85) u125 125),(R (R (R Z1517 u85 85) u89 89) u125 125),(R (R (R Z1517 u85 85) u89 89) u125 125)⟩,⟨(R u118 (R u117 Z2770 117) 118),(R (R Z7609 u58 58) u101 101),(R u118 (R u117 Z2770 117) 118),(R u118 (R u117 Z2770 117) 118)⟩,Z5053⟩,⟨⟨Z599,(R Z6746 u123 123),Z599,Z599⟩,⟨Z1818,(R (R (R Z7236 u74 74) u85 85) u123 123),Z1818,Z1818⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7793 u119 119) u125 125),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩,Z5414⟩,⟨⟨Z926,(R (R Z6861 u101 101) u123 123),Z926,Z926⟩,⟨Z2136,(R (R Z7351 u89 89) u123 123),Z2136,Z2136⟩,Z3528,Z5813⟩⟩,⟨⟨⟨Z141,(R (R Z6232 u74 74) u125 125),Z141,Z141⟩,⟨(R (R Z1333 u18 18) u58 58),(R (R Z7036 u123 123) u125 125),(R (R Z1333 u18 18) u58 58),(R (R Z1333 u18 18) u58 58)⟩,⟨(R u112 Z2389 112),(R (R (R Z7510 u18 18) u85 85) u123 123),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3873⟩,⟨⟨Z356,(R (R Z6502 u89 89) u101 101),Z356,Z356⟩,⟨(R u32 Z1574 32),(R (R Z7168 u119 119) u123 123),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u118 (R u116 Z2879 116) 118),(R (R (R Z7641 u85 85) u89 89) u123 123),(R u118 (R u116 Z2879 116) 118),(R u118 (R u116 Z2879 116) 118)⟩,Z5091⟩,⟨⟨Z651,(R Z6767 u85 85),Z651,Z651⟩,⟨(R u34 Z1931 34),(R (R (R Z7271 u74 74) u101 101) u125 125),(R u34 Z1931 34),(R u34 Z1931 34)⟩,Z3337,Z5558⟩,⟨⟨Z989,(R Z6899 u123 123),Z989,Z989⟩,⟨Z2204,(R (R Z7396 u58 58) u125 125),Z2204,Z2204⟩,Z3619,(R Z5962 u74 74)⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z6306 u89 89),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1403,(R Z7065 u58 58),Z1403,Z1403⟩,⟨(R u48 Z2457 48),(R (R (R Z7544 u18 18) u101 101) u123 123),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z4769⟩,⟨⟨Z475,(R (R Z6616 u101 101) u119 119),Z475,Z475⟩,⟨(R u96 Z1644 96),(R Z7189 u74 74),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z3075 u58 58),(R (R (R Z7682 u58 58) u85 85) u119 119),(R Z3075 u58 58),(R Z3075 u58 58)⟩,Z5173⟩,⟨⟨Z697,(R Z6799 u18 18),Z697,Z697⟩,⟨(R (R Z2024 u101 101) u119 119),(R Z7307 u18 18),(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,Z3417,Z5658⟩,⟨⟨Z1036,(R Z6921 u89 89),Z1036,Z1036⟩,⟨(R u48 Z2243 48),Z7416,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3672,(R Z6034 u74 74)⟩⟩,⟨⟨⟨Z277,(R (R Z6370 u18 18) u101 101),Z277,Z277⟩,⟨(R u96 Z1446 96),(R (R Z7094 u18 18) u125 125),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2485 112),(R (R Z7576 u85 85) u123 123),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z4875⟩,⟨⟨Z545,Z6713,Z545,Z545⟩,⟨(R u34 Z1725 34),(R (R (R Z7213 u18 18) u74 74) u123 123),(R u34 Z1725 34),(R u34 Z1725 34)⟩,⟨(R (R Z3184 u54 54) u58 58),(R (R (R Z7711 u89 89) u101 101) u125 125),(R (R Z3184 u54 54) u58 58),(R (R Z3184 u54 54) u58 58)⟩,Z5263⟩,⟨⟨Z768,(R (R Z6825 u85 85) u119 119),Z768,Z768⟩,⟨(R u112 Z2073 112),(R Z7329 u58 58),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3460,Z5724⟩,⟨⟨Z1159,(R Z6960 u89 89),Z1159,Z1159⟩,⟨Z2301,(R (R Z7441 u58 58) u89 89),Z2301,Z2301⟩,Z3762,(R Z6102 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R Z6190 u74 74) u89 89),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨(R u96 Z1238 96),(R (R Z6990 u89 89) u123 123),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2352 48),(R (R Z7493 u18 18) u101 101),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3859⟩,⟨⟨(R (R Z322 u3 3) u5 5),(R (R Z6462 u85 85) u101 101),(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1522 32),(R (R Z7124 u89 89) u119 119),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u118 Z2780 118),(R Z7616 u123 123),(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z5060⟩,⟨⟨(R Z617 u74 74),(R (R Z6750 u18 18) u74 74),(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u116 Z1850 116),(R (R Z7241 u74 74) u89 89),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z3320,(R (R (R Z7813 u101 101) u119 119) u123 123),Z3320,Z3320⟩,Z5459⟩,⟨⟨(R (R Z933 u81 81) u114 114),(R Z6868 u125 125),(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z2168,(R (R Z7373 u101 101) u119 119),Z2168,Z2168⟩,Z3555,Z5849⟩⟩,⟨⟨⟨(R Z163 u3 3),(R Z6246 u85 85),(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R (R Z1356 u74 74) u89 89),(R (R Z7041 u74 74) u85 85),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u48 Z2405 48),(R (R Z7515 u18 18) u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3877⟩,⟨⟨Z379,(R (R Z6518 u89 89) u119 119),Z379,Z379⟩,⟨(R u32 Z1579 32),(R Z7173 u74 74),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2991,(R (R Z7656 u85 85) u119 119),Z2991,Z2991⟩,Z5116⟩,⟨⟨Z666,(R Z6779 u18 18),Z666,Z666⟩,⟨(R u118 Z1970 118),(R (R (R Z7287 u58 58) u74 74) u119 119),(R u118 Z1970 118),(R u118 Z1970 118)⟩,Z3352,Z5579⟩,⟨⟨(R Z1014 u52 52),(R (R Z6903 u18 18) u74 74),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z2212,(R (R Z7400 u18 18) u89 89),Z2212,Z2212⟩,Z3641,(R Z5981 u85 85)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6324,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1410 u89 89) u123 123),(R Z7071 u89 89),(R (R Z1410 u89 89) u123 123),(R (R Z1410 u89 89) u123 123)⟩,⟨(R u112 Z2472 112),(R (R Z7551 u18 18) u125 125),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z4805⟩,⟨⟨(R Z483 u9 9),(R (R Z6627 u101 101) u125 125),(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u96 Z1648 96),(R (R Z7194 u74 74) u101 101),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z3108,(R (R (R Z7686 u58 58) u85 85) u125 125),Z3108,Z3108⟩,Z5186⟩,⟨⟨Z724,(R Z6806 u85 85),Z724,Z724⟩,⟨(R (R Z2029 u101 101) u119 119),(R (R Z7312 u18 18) u101 101),(R (R Z2029 u101 101) u119 119),(R (R Z2029 u101 101) u119 119)⟩,Z3430,Z5678⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z6933,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u48 Z2260 48),(R (R Z7423 u85 85) u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3701,Z6042⟩⟩,⟨⟨⟨Z287,(R (R Z6400 u18 18) u125 125),Z287,Z287⟩,⟨Z1466,(R Z7099 u101 101),Z1466,Z1466⟩,⟨(R u116 Z2673 116),(R Z7581 u89 89),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z4900⟩,⟨⟨Z557,Z6718,Z557,Z557⟩,⟨(R u50 (R u34 Z1731 34) 50),(R Z7218 u74 74),(R u50 (R u34 Z1731 34) 50),(R u50 (R u34 Z1731 34) 50)⟩,⟨Z3223,(R (R Z7717 u89 89) u125 125),Z3223,Z3223⟩,Z5267⟩,⟨⟨Z775,(R Z6830 u89 89),Z775,Z775⟩,⟨Z2084,(R Z7334 u85 85),Z2084,Z2084⟩,Z3500,Z5737⟩,⟨⟨Z1167,(R Z6967 u119 119),Z1167,Z1167⟩,⟨Z2312,(R Z7458 u58 58),Z2312,Z2312⟩,Z3821,(R Z6121 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R Z6205 u74 74),(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R (R Z1275 u9 9) u17 17),(R Z7008 u125 125),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2362 48),(R (R Z7499 u18 18) u123 123),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3863⟩,⟨⟨Z336,(R (R Z6478 u85 85) u119 119),Z336,Z336⟩,⟨(R u32 Z1533 32),(R Z7144 u125 125),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2797,(R (R Z7630 u58 58) u123 123),Z2797,Z2797⟩,Z5066⟩,⟨⟨Z628,(R Z6755 u74 74),Z628,Z628⟩,⟨(R Z1866 u98 98),(R (R (R Z7247 u74 74) u89 89) u125 125),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z3324,(R (R Z7829 u119 119) u125 125),Z3324,Z3324⟩,Z5524⟩,⟨⟨(R (R Z957 u3 3) u17 17),(R (R Z6882 u58 58) u125 125),(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R (R Z2187 u74 74) u98 98),(R Z7379 u119 119),(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,Z3561,Z5865⟩⟩,⟨⟨⟨Z180,(R Z6280 u119 119),Z180,Z180⟩,⟨Z1371,(R (R Z7050 u58 58) u74 74),Z1371,Z1371⟩,⟨(R u112 Z2428 112),(R (R (R Z7521 u18 18) u89 89) u125 125),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3886⟩,⟨⟨Z404,(R Z6570 u101 101),Z404,Z404⟩,⟨(R u96 Z1603 96),(R (R Z7177 u74 74) u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z3005,(R (R Z7660 u85 85) u101 101),Z3005,Z3005⟩,Z5141⟩,⟨⟨Z670,(R Z6785 u101 101),Z670,Z670⟩,⟨Z1983,(R Z7293 u18 18),Z1983,Z1983⟩,Z3375,Z5586⟩,⟨⟨Z1018,(R Z6908 u74 74),Z1018,Z1018⟩,⟨Z2226,(R (R Z7407 u18 18) u119 119),Z2226,Z2226⟩,Z3649,Z6004⟩⟩,⟨⟨⟨Z261,(R Z6344 u123 123),Z261,Z261⟩,⟨(R u32 Z1424 32),(R Z7082 u18 18),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2476 112),(R (R (R Z7565 u18 18) u58 58) u125 125),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z4833⟩,⟨⟨Z519,(R (R Z6694 u119 119) u123 123),Z519,Z519⟩,⟨(R u96 Z1652 96),(R (R Z7201 u74 74) u125 125),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R Z3126 u53 53) u57 57),(R (R Z7701 u89 89) u119 119),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩,Z5211⟩,⟨⟨Z740,Z6811,Z740,Z740⟩,⟨(R u48 Z2041 48),(R (R Z7318 u18 18) u123 123),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3445,Z5692⟩,⟨⟨(R Z1119 u54 54),(R Z6943 u58 58),(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R u112 Z2274 112),(R (R Z7430 u85 85) u119 119),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3710,(R Z6058 u89 89)⟩⟩,⟨⟨⟨Z291,Z6414,Z291,Z291⟩,⟨Z1483,(R Z7105 u123 123),Z1483,Z1483⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R (R Z7587 u89 89) u125 125),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,Z4916⟩,⟨⟨(R Z563 u67 67),Z6724,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1770,(R (R Z7225 u74 74) u123 123),Z1770,Z1770⟩,⟨(R (R Z3260 u123 123) u125 125),(R (R (R Z7730 u58 58) u89 89) u123 123),(R (R Z3260 u123 123) u125 125),(R (R Z3260 u123 123) u125 125)⟩,Z5303⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z6837 u89 89) u123 123),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7340 u58 58) u85 85),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3506,Z5746⟩,⟨⟨(R (R Z1196 u85 85) u119 119),(R Z6973 u85 85),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z2319,(R (R Z7465 u58 58) u101 101),Z2319,Z2319⟩,Z3827,Z6134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z6224 u58 58) u74 74),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1307,(R Z7021 u125 125),Z1307,Z1307⟩,⟨(R u112 Z2378 112),(R (R (R Z7504 u18 18) u85 85) u101 101),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3869⟩,⟨⟨(R Z351 u67 67),(R (R Z6492 u85 85) u125 125),(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1548 96),(R (R Z7151 u101 101) u125 125),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R (R Z7635 u85 85) u89 89) u101 101),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z5071⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R (R Z6762 u74 74) u123 123),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R Z7264 u74 74) u125 125),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,Z3328,Z5537⟩,⟨⟨(R (R Z983 u67 67) u81 81),(R Z6889 u85 85),(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z2197,(R (R Z7392 u58 58) u119 119),Z2197,Z2197⟩,Z3615,Z5872⟩⟩,⟨⟨⟨Z185,(R Z6290 u125 125),Z185,Z185⟩,⟨Z1376,(R Z7056 u85 85),Z1376,Z1376⟩,⟨(R u112 Z2433 112),(R (R Z7537 u18 18) u123 123),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z4754⟩,⟨⟨(R u65 Z450 65),(R Z6597 u125 125),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1629 32),(R (R Z7184 u74 74) u119 119),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R (R Z7666 u85 85) u101 101) u125 125),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z5146⟩,⟨⟨Z678,(R (R Z6794 u18 18) u85 85),Z678,Z678⟩,⟨Z1996,(R Z7299 u101 101),Z1996,Z1996⟩,Z3393,Z5624⟩,⟨⟨(R u116 Z1025 116),(R (R Z6916 u74 74) u125 125),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R Z2238 u123 123),(R Z7411 u85 85),(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3665,(R Z6022 u123 123)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z6353 u18 18) u85 85),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u32 Z1431 32),(R (R Z7087 u18 18) u101 101),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2480 112),(R (R Z7570 u85 85) u101 101),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z4854⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R (R Z6704 u58 58) u123 123),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1656 96),(R (R Z7206 u18 18) u74 74),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z3158,(R (R Z7705 u89 89) u101 101),Z3158,Z3158⟩,Z5236⟩,⟨⟨Z761,(R (R Z6818 u85 85) u89 89),Z761,Z761⟩,⟨(R u48 Z2050 48),Z7323,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3451,Z5707⟩,⟨⟨(R u118 Z1140 118),(R Z6952 u18 18),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u112 Z2285 112),(R Z7435 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3758,(R Z6086 u119 119)⟩⟩,⟨⟨⟨Z297,(R Z6434 u119 119),Z297,Z297⟩,⟨(R (R Z1513 u85 85) u89 89),(R (R Z7110 u85 85) u101 101),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u118 (R u117 Z2763 117) 118),(R Z7603 u123 123),(R u118 (R u117 Z2763 117) 118),(R u118 (R u117 Z2763 117) 118)⟩,Z4971⟩,⟨⟨Z580,(R Z6736 u85 85),Z580,Z580⟩,⟨Z1796,(R (R (R Z7230 u74 74) u85 85) u101 101),Z1796,Z1796⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7775 u101 101) u125 125),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z5309⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6854 u123 123),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z2131 u97 97),(R (R Z7345 u89 89) u101 101),(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z3521,Z5788⟩,⟨⟨(R u32 Z1215 32),(R (R Z6979 u58 58) u85 85),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2343 u101 101),(R Z7473 u125 125),(R Z2343 u101 101),(R Z2343 u101 101)⟩,Z3831,(R Z6156 u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z6185 u74 74) u85 85),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u96 Z1229 96),(R Z6985 u89 89),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2349 48),(R (R Z7489 u18 18) u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3856⟩,⟨⟨Z309,(R Z6457 u85 85),Z309,Z309⟩,⟨(R (R (R Z1518 u85 85) u89 89) u125 125),(R Z7119 u89 89),(R (R (R Z1518 u85 85) u89 89) u125 125),(R (R (R Z1518 u85 85) u89 89) u125 125)⟩,⟨(R u118 Z2774 118),(R (R Z7610 u101 101) u123 123),(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z5056⟩,⟨⟨(R Z613 u74 74),(R Z6747 u125 125),(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u34 Z1822 34),(R (R (R Z7237 u74 74) u85 85) u125 125),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7796 u123 123) u125 125),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩,Z5417⟩,⟨⟨(R Z930 u81 81),(R (R Z6862 u101 101) u125 125),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u34 Z2145 34),(R (R Z7352 u89 89) u125 125),(R u34 Z2145 34),(R u34 Z2145 34)⟩,Z3531,Z5815⟩⟩,⟨⟨⟨Z158,(R Z6240 u18 18),Z158,Z158⟩,⟨Z1348,(R Z7038 u74 74),Z1348,Z1348⟩,⟨(R u48 Z2402 48),(R (R (R Z7511 u18 18) u85 85) u125 125),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3874⟩,⟨⟨Z359,(R Z6505 u89 89),Z359,Z359⟩,⟨(R u32 Z1575 32),(R (R Z7169 u119 119) u125 125),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2984,(R (R (R Z7642 u85 85) u89 89) u125 125),Z2984,Z2984⟩,Z5097⟩,⟨⟨Z652,(R Z6768 u89 89),Z652,Z652⟩,⟨(R u34 Z1937 34),(R (R Z7274 u74 74) u119 119),(R u34 Z1937 34),(R u34 Z1937 34)⟩,Z3339,Z5561⟩,⟨⟨Z995,(R Z6900 u125 125),Z995,Z995⟩,⟨Z2205,(R (R Z7397 u123 123) u125 125),Z2205,Z2205⟩,Z3620,(R Z5964 u74 74)⟩⟩,⟨⟨⟨(R Z190 u67 67),Z6314,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R Z1407 u89 89),(R Z7066 u123 123),(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u48 Z2462 48),(R (R (R Z7545 u18 18) u101 101) u125 125),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z4773⟩,⟨⟨Z478,(R (R Z6622 u101 101) u123 123),Z478,Z478⟩,⟨(R u96 Z1645 96),(R (R Z7190 u74 74) u85 85),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R Z3078 u52 52) u58 58),(R (R (R Z7683 u85 85) u119 119) u123 123),(R (R Z3078 u52 52) u58 58),(R (R Z3078 u52 52) u58 58)⟩,Z5183⟩,⟨⟨Z706,(R (R Z6802 u18 18) u119 119),Z706,Z706⟩,⟨(R (R Z2026 u101 101) u119 119),(R (R Z7308 u18 18) u85 85),(R (R Z2026 u101 101) u119 119),(R (R Z2026 u101 101) u119 119)⟩,Z3424,Z5661⟩,⟨⟨(R (R Z1064 u17 17) u53 53),(R Z6928 u119 119),(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R u48 Z2247 48),(R Z7419 u119 119),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3684,(R Z6036 u74 74)⟩⟩,⟨⟨⟨Z284,(R (R Z6388 u18 18) u119 119),Z284,Z284⟩,⟨(R u96 Z1450 96),(R Z7095 u85 85),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2487 112),(R (R Z7577 u85 85) u125 125),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z4884⟩,⟨⟨Z548,(R Z6714 u74 74),Z548,Z548⟩,⟨(R u50 (R u34 Z1726 34) 50),(R (R (R Z7214 u18 18) u74 74) u125 125),(R u50 (R u34 Z1726 34) 50),(R u50 (R u34 Z1726 34) 50)⟩,⟨(R u118 Z3201 118),(R (R Z7714 u89 89) u119 119),(R u118 Z3201 118),(R u118 Z3201 118)⟩,Z5264⟩,⟨⟨Z772,(R (R Z6826 u58 58) u85 85),Z772,Z772⟩,⟨(R u112 Z2074 112),(R Z7330 u123 123),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3462,Z5727⟩,⟨⟨Z1160,Z6962,Z1160,Z1160⟩,⟨Z2303,(R (R Z7442 u89 89) u123 123),Z2303,Z2303⟩,Z3763,(R Z6104 u74 74)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z6192 u74 74) u89 89),Z35,Z35⟩,⟨(R u96 Z1241 96),(R (R Z6991 u89 89) u125 125),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2359 48),(R Z7494 u18 18),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3860⟩,⟨⟨(R (R Z323 u3 3) u5 5),(R Z6466 u85 85),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1523 32),(R (R Z7126 u89 89) u123 123),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u118 (R Z2786 u114 114) 118),(R Z7617 u125 125),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩,Z5062⟩,⟨⟨Z618,(R Z6751 u74 74),Z618,Z618⟩,⟨Z1851,(R (R (R Z7244 u74 74) u89 89) u119 119),Z1851,Z1851⟩,⟨Z3321,(R (R (R Z7814 u101 101) u119 119) u125 125),Z3321,Z3321⟩,Z5463⟩,⟨⟨(R (R Z934 u81 81) u114 114),(R (R Z6878 u58 58) u119 119),(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R (R Z2184 u74 74) u98 98),(R (R Z7374 u58 58) u101 101),(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,Z3557,Z5852⟩⟩,⟨⟨⟨(R Z164 u3 3),(R Z6250 u89 89),(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R Z1359 u74 74),(R (R Z7042 u74 74) u89 89),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u48 Z2407 48),(R (R (R Z7518 u18 18) u89 89) u119 119),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3878⟩,⟨⟨Z380,(R (R Z6520 u89 89) u119 119),Z380,Z380⟩,⟨(R u32 Z1582 32),(R (R Z7174 u18 18) u74 74),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R (R Z2993 u114 114) u121 121),(R (R Z7657 u58 58) u85 85),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,Z5122⟩,⟨⟨Z667,Z6780,Z667,Z667⟩,⟨(R (R Z1972 u98 98) u101 101),(R (R (R Z7288 u74 74) u119 119) u123 123),(R (R Z1972 u98 98) u101 101),(R (R Z1972 u98 98) u101 101)⟩,Z3355,Z5580⟩,⟨⟨(R (R Z1015 u18 18) u52 52),(R Z6904 u74 74),(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,⟨Z2217,(R Z7402 u18 18),Z2217,Z2217⟩,Z3644,(R Z5982 u85 85)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z6334 u119 119),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1411 u123 123),Z7075,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨(R u112 Z2473 112),(R (R (R Z7561 u18 18) u58 58) u119 119),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z4818⟩,⟨⟨(R Z484 u9 9),(R Z6640 u119 119),(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u96 Z1649 96),(R Z7195 u74 74),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z3109,(R (R (R Z7687 u85 85) u123 123) u125 125),Z3109,Z3109⟩,Z5189⟩,⟨⟨Z735,(R Z6807 u89 89),Z735,Z735⟩,⟨(R u48 Z2032 48),(R Z7313 u18 18),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3433,Z5679⟩,⟨⟨Z1095,(R Z6934 u85 85),Z1095,Z1095⟩,⟨(R u48 Z2261 48),(R Z7425 u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3703,Z6050⟩⟩,⟨⟨⟨Z288,(R Z6402 u85 85),Z288,Z288⟩,⟨Z1476,Z7100,Z1476,Z1476⟩,⟨(R u116 Z2674 116),(R (R Z7584 u89 89) u119 119),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z4903⟩,⟨⟨(R Z559 u67 67),(R Z6719 u85 85),(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u50 (R u34 Z1732 34) 50),(R (R Z7219 u74 74) u101 101),(R u50 (R u34 Z1732 34) 50),(R u50 (R u34 Z1732 34) 50)⟩,⟨Z3234,(R (R (R Z7727 u58 58) u89 89) u119 119),Z3234,Z3234⟩,Z5280⟩,⟨⟨Z777,(R (R Z6831 u89 89) u101 101),Z777,Z777⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z7335 u85 85) u101 101),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3501,Z5743⟩,⟨⟨Z1180,(R Z6969 u123 123),Z1180,Z1180⟩,⟨Z2313,(R Z7460 u125 125),Z2313,Z2313⟩,Z3823,(R Z6122 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z6206 u74 74),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z7012 u101 101) u119 119),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2364 48),(R (R Z7500 u18 18) u125 125),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3866⟩,⟨⟨(R Z347 u67 67),(R (R Z6480 u85 85) u119 119),(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1534 32),(R Z7145 u101 101),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2807,(R (R Z7631 u58 58) u125 125),Z2807,Z2807⟩,Z5068⟩,⟨⟨Z634,(R (R Z6756 u74 74) u101 101),Z634,Z634⟩,⟨Z1873,(R (R Z7257 u74 74) u101 101),Z1873,Z1873⟩,⟨Z3325,(R (R Z7832 u123 123) u125 125),Z3325,Z3325⟩,Z5530⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R Z6883 u123 123) u125 125),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z2188 u74 74) u98 98),(R Z7380 u58 58),(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,Z3564,Z5868⟩⟩,⟨⟨⟨Z181,(R Z6284 u58 58),Z181,Z181⟩,⟨Z1373,(R (R Z7052 u74 74) u125 125),Z1373,Z1373⟩,⟨(R u112 Z2429 112),(R (R Z7531 u18 18) u101 101),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z4740⟩,⟨⟨Z405,(R Z6572 u101 101),Z405,Z405⟩,⟨(R u96 Z1604 96),(R Z7179 u74 74),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z3006,(R (R (R Z7663 u85 85) u101 101) u119 119),Z3006,Z3006⟩,Z5143⟩,⟨⟨Z671,(R Z6789 u119 119),Z671,Z671⟩,⟨Z1989,Z7294,Z1989,Z1989⟩,Z3384,Z5597⟩,⟨⟨(R u116 Z1019 116),(R (R Z6909 u74 74) u101 101),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z2228,(R (R Z7408 u18 18) u58 58),Z2228,Z2228⟩,Z3651,(R Z6014 u119 119)⟩⟩,⟨⟨⟨Z262,(R Z6346 u125 125),Z262,Z262⟩,⟨(R u32 Z1425 32),(R (R Z7083 u18 18) u85 85),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2477 112),(R (R (R Z7566 u18 18) u123 123) u125 125),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z4848⟩,⟨⟨Z522,(R (R Z6696 u119 119) u123 123),Z522,Z522⟩,⟨(R u96 Z1653 96),(R (R Z7202 u18 18) u74 74),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R Z7702 u58 58) u89 89),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩,Z5217⟩,⟨⟨Z747,(R Z6814 u119 119),Z747,Z747⟩,⟨(R u48 Z2044 48),(R (R Z7319 u18 18) u125 125),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3446,Z5699⟩,⟨⟨(R (R Z1121 u18 18) u54 54),(R Z6945 u125 125),(R (R Z1121 u18 18) u54 54),(R (R Z1121 u18 18) u54 54)⟩,⟨(R u112 Z2275 112),(R (R Z7431 u58 58) u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3719,Z6066⟩⟩,⟨⟨⟨Z294,(R Z6417 u101 101),Z294,Z294⟩,⟨Z1484,(R Z7106 u125 125),Z1484,Z1484⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R Z7597 u101 101),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,Z4926⟩,⟨⟨(R Z564 u67 67),(R Z6727 u119 119),(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z7226 u74 74) u125 125),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z3264,(R (R (R Z7731 u58 58) u89 89) u125 125),Z3264,Z3264⟩,Z5304⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z6838 u89 89) u125 125),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z2110,(R (R Z7341 u85 85) u123 123),Z2110,Z2110⟩,Z3514,Z5749⟩,⟨⟨(R (R Z1198 u85 85) u119 119),(R (R Z6974 u85 85) u101 101),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2328,(R (R Z7466 u101 101) u123 123),Z2328,Z2328⟩,Z3828,(R Z6138 u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z6229 u74 74) u125 125),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1310,(R (R Z7031 u58 58) u119 119),Z1310,Z1310⟩,⟨(R u112 Z2385 112),(R (R Z7505 u18 18) u85 85),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3870⟩,⟨⟨(R Z352 u67 67),(R Z6497 u89 89),(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1556 96),(R Z7154 u119 119),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2840,(R (R Z7636 u85 85) u89 89),Z2840,Z2840⟩,Z5072⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R (R Z6763 u74 74) u125 125),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R Z7265 u74 74) u101 101),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,Z3331,Z5538⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R Z6893 u101 101),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z2199,(R (R Z7393 u119 119) u123 123),Z2199,Z2199⟩,Z3616,Z5954⟩⟩,⟨⟨⟨Z186,(R Z6292 u125 125),Z186,Z186⟩,⟨Z1380,(R Z7057 u89 89),Z1380,Z1380⟩,⟨(R u112 Z2434 112),(R (R Z7538 u18 18) u125 125),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z4757⟩,⟨⟨Z470,(R Z6598 u125 125),Z470,Z470⟩,⟨(R u32 Z1633 32),(R (R Z7186 u74 74) u123 123),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7669 u85 85) u119 119),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z5147⟩,⟨⟨Z679,(R (R Z6795 u18 18) u89 89),Z679,Z679⟩,⟨Z2001,(R Z7303 u119 119),Z2001,Z2001⟩,Z3394,Z5649⟩,⟨⟨(R u116 Z1028 116),(R Z6918 u18 18),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R Z2239 u123 123),(R Z7412 u89 89),(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3666,(R Z6026 u125 125)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z6358 u18 18) u89 89),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u32 Z1432 32),(R (R Z7091 u18 18) u119 119),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2482 112),(R Z7571 u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z4857⟩,⟨⟨Z539,(R (R Z6706 u58 58) u125 125),Z539,Z539⟩,⟨(R u96 Z1657 96),(R (R (R Z7207 u18 18) u74 74) u101 101),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R (R Z3179 u54 54) u58 58),(R (R (R Z7708 u89 89) u101 101) u119 119),(R (R Z3179 u54 54) u58 58),(R (R Z3179 u54 54) u58 58)⟩,Z5242⟩,⟨⟨Z762,(R Z6820 u85 85),Z762,Z762⟩,⟨(R u112 Z2061 112),(R Z7324 u101 101),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3452,Z5710⟩,⟨⟨(R Z1142 u85 85),(R (R Z6955 u18 18) u119 119),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u112 Z2286 112),(R (R Z7436 u89 89) u101 101),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3759,(R Z6088 u119 119)⟩⟩,⟨⟨⟨Z298,(R Z6436 u119 119),Z298,Z298⟩,⟨(R (R (R Z1514 u85 85) u89 89) u125 125),(R Z7111 u85 85),(R (R (R Z1514 u85 85) u89 89) u125 125),(R (R (R Z1514 u85 85) u89 89) u125 125)⟩,⟨(R u118 (R u117 Z2764 117) 118),(R Z7604 u125 125),(R u118 (R u117 Z2764 117) 118),(R u118 (R u117 Z2764 117) 118)⟩,Z5001⟩,⟨⟨Z588,(R Z6740 u101 101),Z588,Z588⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z7231 u74 74) u85 85),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7779 u58 58),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z5312⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6855 u125 125),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z2133 u97 97) u121 121),(R Z7346 u89 89),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,Z3522,Z5795⟩,⟨⟨(R u32 Z1216 32),(R (R Z6980 u85 85) u123 123),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2344 u125 125),(R (R Z7483 u58 58) u119 119),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3832,(R Z6160 u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6186 u74 74) u85 85),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 Z1235 96),(R (R Z6988 u89 89) u119 119),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2350 48),(R (R Z7490 u18 18) u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3857⟩,⟨⟨Z310,(R Z6458 u85 85),Z310,Z310⟩,⟨(R u32 Z1520 32),(R (R Z7120 u89 89) u101 101),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u118 Z2775 118),(R (R Z7611 u101 101) u125 125),(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z5057⟩,⟨⟨(R Z614 u74 74),(R Z6748 u74 74),(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u34 Z1831 34),(R (R Z7239 u74 74) u89 89),(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨Z3317,(R (R Z7801 u101 101) u123 123),Z3317,Z3317⟩,Z5453⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R Z6865 u119 119),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R Z2159 u58 58),(R Z7362 u101 101),(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3533,Z5816⟩⟩,⟨⟨⟨Z159,Z6242,Z159,Z159⟩,⟨Z1351,(R (R Z7039 u18 18) u74 74),Z1351,Z1351⟩,⟨(R u48 Z2403 48),(R (R Z7513 u18 18) u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3875⟩,⟨⟨Z377,(R Z6506 u89 89),Z377,Z377⟩,⟨(R u32 Z1576 32),(R (R Z7170 u58 58) u123 123),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2985,(R (R Z7652 u85 85) u101 101),Z2985,Z2985⟩,Z5100⟩,⟨⟨Z659,(R Z6771 u101 101),Z659,Z659⟩,⟨(R u34 Z1942 34),(R (R Z7276 u74 74) u123 123),(R u34 Z1942 34),(R u34 Z1942 34)⟩,Z3341,Z5564⟩,⟨⟨Z997,(R Z6901 u74 74),Z997,Z997⟩,⟨Z2206,(R Z7398 u18 18),Z2206,Z2206⟩,Z3632,Z5966⟩⟩,⟨⟨⟨(R Z191 u67 67),(R Z6318 u101 101),(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R (R Z1408 u89 89) u123 123),(R Z7067 u125 125),(R (R Z1408 u89 89) u123 123),(R (R Z1408 u89 89) u123 123)⟩,⟨(R u48 Z2465 48),(R (R Z7548 u18 18) u119 119),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z4779⟩,⟨⟨(R Z480 u9 9),(R (R Z6624 u101 101) u123 123),(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u96 Z1646 96),(R (R Z7191 u74 74) u89 89),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u116 Z3093 116),(R (R (R Z7684 u85 85) u119 119) u125 125),(R u116 Z3093 116),(R u116 Z3093 116)⟩,Z5184⟩,⟨⟨(R Z720 u74 74),(R (R Z6804 u18 18) u123 123),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R (R Z2027 u101 101) u119 119),(R (R Z7309 u18 18) u89 89),(R (R Z2027 u101 101) u119 119),(R (R Z2027 u101 101) u119 119)⟩,Z3427,Z5662⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R Z6930 u123 123),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R u48 Z2248 48),(R Z7421 u123 123),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3697,Z6038⟩⟩,⟨⟨⟨Z285,(R (R Z6392 u18 18) u58 58),Z285,Z285⟩,⟨(R u96 Z1456 96),(R Z7096 u89 89),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u116 Z2671 116),(R Z7579 u89 89),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z4896⟩,⟨⟨Z550,Z6715,Z550,Z550⟩,⟨(R u50 (R u34 Z1728 34) 50),(R (R Z7215 u74 74) u85 85),(R u50 (R u34 Z1728 34) 50),(R u50 (R u34 Z1728 34) 50)⟩,⟨(R Z3207 u125 125),(R (R Z7715 u58 58) u89 89),(R Z3207 u125 125),(R Z3207 u125 125)⟩,Z5265⟩,⟨⟨Z773,(R (R Z6827 u85 85) u123 123),Z773,Z773⟩,⟨(R u112 Z2076 112),(R Z7331 u125 125),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3467,Z5731⟩,⟨⟨Z1161,(R Z6963 u101 101),Z1161,Z1161⟩,⟨Z2305,(R (R Z7443 u89 89) u125 125),Z2305,Z2305⟩,Z3764,Z6106⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6198 u74 74),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 Z1247 96),(R Z7005 u119 119),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2360 48),(R (R Z7497 u18 18) u119 119),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3861⟩,⟨⟨(R (R Z326 u3 3) u5 5),(R Z6467 u85 85),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1531 32),(R (R Z7127 u89 89) u125 125),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2795,(R (R Z7628 u119 119) u123 123),Z2795,Z2795⟩,Z5064⟩,⟨⟨Z621,(R (R Z6752 u74 74) u85 85),Z621,Z621⟩,⟨(R u116 Z1852 116),(R (R (R Z7245 u58 58) u74 74) u89 89),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z3322,(R (R (R Z7817 u101 101) u123 123) u125 125),Z3322,Z3322⟩,Z5505⟩,⟨⟨Z936,(R (R Z6879 u119 119) u123 123),Z936,Z936⟩,⟨(R Z2185 u74 74),(R (R Z7375 u101 101) u123 123),(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3559,Z5859⟩⟩,⟨⟨⟨(R Z165 u3 3),(R Z6252 u89 89),(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1360,(R (R Z7045 u74 74) u101 101),Z1360,Z1360⟩,⟨(R u48 Z2408 48),(R (R (R Z7519 u18 18) u58 58) u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3881⟩,⟨⟨Z392,(R (R Z6524 u58 58) u89 89),Z392,Z392⟩,⟨(R u96 Z1599 96),(R Z7175 u74 74),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R (R Z2994 u114 114) u121 121),(R (R Z7658 u85 85) u123 123),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩,Z5137⟩,⟨⟨Z668,(R Z6781 u85 85),Z668,Z668⟩,⟨Z1977,(R (R (R Z7289 u74 74) u119 119) u125 125),Z1977,Z1977⟩,Z3359,Z5583⟩,⟨⟨Z1016,(R (R Z6905 u74 74) u85 85),Z1016,Z1016⟩,⟨Z2219,(R (R Z7403 u18 18) u101 101),Z2219,Z2219⟩,Z3645,Z5994⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z6336 u119 119),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1412 u89 89) u123 123),(R Z7079 u58 58),(R (R Z1412 u89 89) u123 123),(R (R Z1412 u89 89) u123 123)⟩,⟨(R u112 Z2474 112),(R (R (R Z7562 u18 18) u119 119) u123 123),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z4822⟩,⟨⟨Z512,(R (R Z6690 u58 58) u119 119),Z512,Z512⟩,⟨(R u96 Z1650 96),(R (R Z7198 u74 74) u119 119),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z3115,(R (R Z7697 u89 89) u101 101),Z3115,Z3115⟩,Z5192⟩,⟨⟨Z737,Z6809,Z737,Z737⟩,⟨(R u48 Z2038 48),(R (R Z7316 u18 18) u119 119),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3434,Z5680⟩,⟨⟨Z1098,(R Z6935 u89 89),Z1098,Z1098⟩,⟨(R u112 Z2269 112),(R (R Z7426 u85 85) u101 101),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3704,(R Z6053 u85 85)⟩⟩,⟨⟨⟨Z289,(R Z6404 u85 85),Z289,Z289⟩,⟨Z1477,(R Z7103 u119 119),Z1477,Z1477⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R (R Z7585 u58 58) u89 89),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,Z4904⟩,⟨⟨(R Z560 u67 67),(R Z6720 u89 89),(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u34 (R Z1734 u33 33) 34),(R Z7220 u74 74),(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨Z3236,(R (R (R Z7728 u89 89) u119 119) u123 123),Z3236,Z3236⟩,Z5288⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6832 u89 89),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7336 u85 85),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3503,Z5744⟩,⟨⟨Z1191,(R Z6970 u125 125),Z1191,Z1191⟩,⟨Z2314,(R Z7461 u101 101),Z2314,Z2314⟩,Z3824,(R Z6124 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R Z6207 u74 74),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z7015 u101 101) u125 125),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2375 112),(R (R (R Z7501 u18 18) u85 85) u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3867⟩,⟨⟨(R Z348 u67 67),(R (R Z6484 u58 58) u85 85),(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1535 32),(R (R Z7148 u101 101) u119 119),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R (R Z2809 u51 51) u53 53),(R (R Z7632 u123 123) u125 125),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,Z5069⟩,⟨⟨(R (R Z639 u5 5) u9 9),(R Z6757 u74 74),(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R (R Z1892 u33 33) u53 53),(R (R Z7261 u74 74) u119 119),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z3326,(R (R (R Z7850 u58 58) u119 119) u125 125),Z3326,Z3326⟩,Z5531⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z6887 u18 18),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z2189,(R Z7381 u123 123),Z2189,Z2189⟩,Z3572,Z5870⟩⟩,⟨⟨⟨Z182,(R Z6286 u123 123),Z182,Z182⟩,⟨Z1374,(R Z7054 u18 18),Z1374,Z1374⟩,⟨(R u112 Z2431 112),(R Z7532 u18 18),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z4746⟩,⟨⟨(R u65 Z443 65),(R Z6586 u119 119),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1605 96),(R (R Z7180 u74 74) u101 101),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z3009,(R (R (R Z7664 u58 58) u85 85) u101 101),Z3009,Z3009⟩,Z5144⟩,⟨⟨Z676,(R Z6792 u125 125),Z676,Z676⟩,⟨Z1990,(R Z7295 u85 85),Z1990,Z1990⟩,Z3385,Z5603⟩,⟨⟨(R u116 Z1022 116),(R Z6910 u74 74),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z2230,(R (R Z7409 u18 18) u123 123),Z2230,Z2230⟩,Z3661,(R Z6016 u119 119)⟩⟩,⟨⟨⟨Z263,(R Z6348 u125 125),Z263,Z263⟩,⟨(R u32 Z1426 32),(R (R Z7084 u18 18) u89 89),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2478 112),(R (R Z7567 u85 85) u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z4850⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R (R Z6700 u119 119) u125 125),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1654 96),(R (R (R Z7203 u18 18) u74 74) u85 85),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7703 u89 89) u123 123),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,Z5227⟩,⟨⟨Z748,(R Z6816 u123 123),Z748,Z748⟩,⟨(R u48 Z2045 48),(R Z7320 u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3447,Z5700⟩,⟨⟨(R u118 Z1134 118),(R (R Z6947 u18 18) u85 85),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u112 Z2279 112),(R (R Z7432 u85 85) u123 123),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3735,Z6073⟩⟩,⟨⟨⟨Z295,(R Z6418 u101 101),Z295,Z295⟩,⟨Z1485,(R (R Z7107 u85 85) u89 89),Z1485,Z1485⟩,⟨(R u116 (R Z2680 u114 114) 116),Z7598,(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,Z4932⟩,⟨⟨Z565,(R Z6729 u123 123),Z565,Z565⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z7227 u74 74) u85 85) u89 89),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7732 u89 89) u123 123) u125 125),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z5305⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6852 u119 119),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z2113,(R (R Z7342 u85 85) u125 125),Z2113,Z2113⟩,Z3515,Z5752⟩,⟨⟨(R Z1199 u119 119),(R Z6975 u85 85),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2334,(R (R Z7467 u101 101) u125 125),Z2334,Z2334⟩,Z3829,(R Z6140 u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R (R Z6230 u74 74) u125 125),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1313,(R (R Z7032 u119 119) u123 123),Z1313,Z1313⟩,⟨(R u112 Z2386 112),(R (R (R Z7508 u18 18) u85 85) u119 119),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3871⟩,⟨⟨Z353,(R Z6498 u89 89),Z353,Z353⟩,⟨(R u96 Z1557 96),(R Z7155 u58 58),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R (R Z2866 u52 52) u54 54),(R (R (R Z7639 u85 85) u89 89) u119 119),(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩,Z5077⟩,⟨⟨Z645,(R Z6765 u18 18),Z645,Z645⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z7268 u74 74) u101 101) u119 119),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,Z3333,Z5540⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z6894,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z2200,(R (R Z7394 u119 119) u125 125),Z2200,Z2200⟩,Z3617,Z5956⟩⟩,⟨⟨⟨Z187,(R Z6294 u18 18),Z187,Z187⟩,⟨Z1385,(R Z7060 u101 101),Z1385,Z1385⟩,⟨(R u112 Z2435 112),(R (R Z7539 u18 18) u101 101),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z4760⟩,⟨⟨Z471,(R Z6599 u125 125),Z471,Z471⟩,⟨(R u32 Z1642 32),(R (R Z7187 u74 74) u125 125),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7671 u85 85) u123 123),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z5160⟩,⟨⟨Z680,(R Z6797 u18 18),Z680,Z680⟩,⟨Z2010,(R Z7305 u123 123),Z2010,Z2010⟩,Z3397,Z5652⟩,⟨⟨(R u116 Z1030 116),Z6919,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R Z2240 u123 123),Z7414,(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3668,(R Z6028 u125 125)⟩⟩,⟨⟨⟨(R Z272 u5 5),(R Z6366 u18 18),(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u96 Z1440 96),(R (R Z7092 u18 18) u58 58),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2483 112),(R (R Z7574 u85 85) u119 119),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z4858⟩,⟨⟨Z541,(R (R Z6708 u58 58) u125 125),Z541,Z541⟩,⟨(R u96 Z1658 96),(R (R Z7208 u18 18) u74 74),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R Z3180 u54 54) u58 58),(R (R (R Z7709 u58 58) u89 89) u101 101),(R (R Z3180 u54 54) u58 58),(R (R Z3180 u54 54) u58 58)⟩,Z5259⟩,⟨⟨Z764,(R (R Z6821 u85 85) u101 101),Z764,Z764⟩,⟨(R u112 Z2065 112),Z7325,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3455,Z5712⟩,⟨⟨Z1148,(R (R Z6958 u18 18) u125 125),Z1148,Z1148⟩,⟨(R u112 Z2287 112),(R Z7437 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3760,(R Z6092 u58 58)⟩⟩,⟨⟨⟨Z299,(R Z6440 u58 58),Z299,Z299⟩,⟨(R (R Z1515 u89 89) u125 125),(R (R Z7114 u85 85) u119 119),(R (R Z1515 u89 89) u125 125),(R (R Z1515 u89 89) u125 125)⟩,⟨(R u118 (R u117 Z2768 117) 118),(R Z7605 u101 101),(R u118 (R u117 Z2768 117) 118),(R u118 (R u117 Z2768 117) 118)⟩,Z5007⟩,⟨⟨Z590,Z6741,Z590,Z590⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z7234 u74 74) u85 85) u119 119),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7781 u125 125),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩,Z5362⟩,⟨⟨Z920,(R Z6856 u101 101),Z920,Z920⟩,⟨(R (R Z2134 u97 97) u121 121),(R (R Z7349 u89 89) u119 119),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,Z3524,Z5801⟩,⟨⟨(R u32 Z1218 32),(R (R Z6981 u85 85) u125 125),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2345 u101 101) u125 125),(R (R Z7484 u119 119) u123 123),(R (R Z2345 u101 101) u125 125),(R (R Z2345 u101 101) u125 125)⟩,Z3852,(R Z6168 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R (R Z6188 u74 74) u85 85),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z1236 96),(R (R Z6989 u58 58) u89 89),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2351 48),(R Z7492 u18 18),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3858⟩,⟨⟨Z320,(R (R Z6461 u85 85) u101 101),Z320,Z320⟩,⟨(R u32 Z1521 32),(R Z7121 u89 89),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u118 Z2776 118),(R Z7614 u119 119),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z5058⟩,⟨⟨Z616,(R Z6749 u74 74),Z616,Z616⟩,⟨(R u34 Z1833 34),(R (R (R Z7240 u74 74) u89 89) u101 101),(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨Z3319,(R (R Z7802 u101 101) u125 125),Z3319,Z3319⟩,Z5455⟩,⟨⟨(R (R Z932 u81 81) u114 114),(R Z6867 u123 123),(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z2165,(R Z7369 u125 125),Z2165,Z2165⟩,Z3553,Z5837⟩⟩,⟨⟨⟨Z161,Z6244,Z161,Z161⟩,⟨(R (R Z1354 u74 74) u89 89),(R Z7040 u74 74),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u48 Z2404 48),(R (R (R Z7514 u18 18) u89 89) u101 101),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3876⟩,⟨⟨Z378,(R Z6507 u89 89),Z378,Z378⟩,⟨(R u32 Z1578 32),(R (R Z7172 u123 123) u125 125),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2988,(R Z7653 u85 85),Z2988,Z2988⟩,Z5107⟩,⟨⟨Z665,(R Z6778 u125 125),Z665,Z665⟩,⟨(R Z1948 u54 54),(R (R Z7277 u74 74) u125 125),(R Z1948 u54 54),(R Z1948 u54 54)⟩,Z3351,Z5565⟩,⟨⟨(R (R Z1011 u18 18) u52 52),(R Z6902 u74 74),(R (R Z1011 u18 18) u52 52),(R (R Z1011 u18 18) u52 52)⟩,⟨Z2209,(R (R Z7399 u18 18) u85 85),Z2209,Z2209⟩,Z3639,(R Z5974 u18 18)⟩⟩,⟨⟨⟨(R Z192 u67 67),Z6322,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R (R Z1409 u89 89) u123 123),(R Z7070 u85 85),(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,⟨(R u48 Z2471 48),(R (R Z7550 u18 18) u123 123),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z4799⟩,⟨⟨(R Z481 u9 9),(R (R Z6626 u101 101) u125 125),(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u96 Z1647 96),(R Z7193 u74 74),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R Z3101 u123 123),(R (R (R Z7685 u58 58) u85 85) u123 123),(R Z3101 u123 123),(R Z3101 u123 123)⟩,Z5185⟩,⟨⟨(R Z723 u74 74),(R (R Z6805 u18 18) u125 125),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R Z2028 u119 119),(R Z7311 u18 18),(R Z2028 u119 119),(R Z2028 u119 119)⟩,Z3428,Z5676⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R Z6931 u125 125),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u48 Z2259 48),(R Z7422 u125 125),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3699,Z6040⟩⟩,⟨⟨⟨Z286,(R (R Z6396 u18 18) u123 123),Z286,Z286⟩,⟨(R u96 Z1458 96),Z7098,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u116 Z2672 116),(R (R Z7580 u89 89) u101 101),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z4897⟩,⟨⟨Z551,(R Z6717 u18 18),Z551,Z551⟩,⟨(R u50 (R u34 Z1729 34) 50),(R (R Z7216 u74 74) u89 89),(R u50 (R u34 Z1729 34) 50),(R u50 (R u34 Z1729 34) 50)⟩,⟨Z3222,(R (R Z7716 u89 89) u123 123),Z3222,Z3222⟩,Z5266⟩,⟨⟨Z774,(R (R Z6828 u85 85) u125 125),Z774,Z774⟩,⟨Z2083,(R (R Z7332 u85 85) u89 89),Z2083,Z2083⟩,Z3498,Z5733⟩,⟨⟨Z1164,Z6964,Z1164,Z1164⟩,⟨Z2311,(R Z7453 u101 101),Z2311,Z2311⟩,Z3820,Z6118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z6202 u74 74) u101 101),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1255,(R Z7007 u123 123),Z1255,Z1255⟩,⟨(R u48 Z2361 48),(R (R Z7498 u18 18) u58 58),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3862⟩,⟨⟨Z330,(R (R Z6477 u85 85) u119 119),Z330,Z330⟩,⟨(R u32 Z1532 32),(R Z7142 u58 58),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2796,(R (R Z7629 u119 119) u125 125),Z2796,Z2796⟩,Z5065⟩,⟨⟨Z622,(R (R Z6753 u74 74) u89 89),Z622,Z622⟩,⟨(R u116 Z1854 116),(R (R (R Z7246 u74 74) u89 89) u123 123),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z3323,(R (R Z7828 u119 119) u123 123),Z3323,Z3323⟩,Z5508⟩,⟨⟨Z941,(R (R Z6880 u119 119) u125 125),Z941,Z941⟩,⟨(R (R Z2186 u74 74) u98 98),(R (R Z7376 u101 101) u125 125),(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,Z3560,Z5862⟩⟩,⟨⟨⟨Z178,(R Z6262 u101 101),Z178,Z178⟩,⟨Z1362,(R (R Z7049 u74 74) u119 119),Z1362,Z1362⟩,⟨(R u48 Z2411 48),(R (R (R Z7520 u18 18) u89 89) u123 123),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3883⟩,⟨⟨Z403,(R (R Z6528 u89 89) u123 123),Z403,Z403⟩,⟨(R u96 Z1600 96),(R (R Z7176 u74 74) u85 85),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R (R Z2997 u114 114) u121 121),(R (R Z7659 u85 85) u125 125),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩,Z5139⟩,⟨⟨Z669,(R Z6782 u89 89),Z669,Z669⟩,⟨Z1978,(R (R (R Z7292 u74 74) u123 123) u125 125),Z1978,Z1978⟩,Z3372,Z5584⟩,⟨⟨Z1017,(R (R Z6906 u74 74) u89 89),Z1017,Z1017⟩,⟨Z2224,(R Z7404 u18 18),Z2224,Z2224⟩,Z3647,Z6002⟩⟩,⟨⟨⟨Z247,(R Z6340 u58 58),Z247,Z247⟩,⟨(R u32 Z1420 32),(R Z7081 u125 125),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2475 112),(R (R (R Z7563 u18 18) u119 119) u125 125),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z4827⟩,⟨⟨Z518,(R (R Z6692 u58 58) u119 119),Z518,Z518⟩,⟨(R u96 Z1651 96),(R (R Z7200 u74 74) u123 123),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z3121,(R Z7698 u89 89),Z3121,Z3121⟩,Z5203⟩,⟨⟨Z739,(R Z6810 u101 101),Z739,Z739⟩,⟨(R u48 Z2039 48),(R (R Z7317 u18 18) u58 58),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3437,Z5688⟩,⟨⟨Z1103,(R Z6938 u101 101),Z1103,Z1103⟩,⟨(R u112 Z2273 112),(R Z7427 u85 85),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3706,(R Z6054 u85 85)⟩⟩,⟨⟨⟨Z290,(R Z6408 u89 89),Z290,Z290⟩,⟨Z1481,(R Z7104 u58 58),Z1481,Z1481⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R (R Z7586 u89 89) u123 123),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,Z4910⟩,⟨⟨(R Z562 u67 67),(R Z6723 u101 101),(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1765,(R (R Z7223 u74 74) u119 119),Z1765,Z1765⟩,⟨(R (R (R Z3258 u119 119) u123 123) u125 125),(R (R (R Z7729 u89 89) u119 119) u125 125),(R (R (R Z3258 u119 119) u123 123) u125 125),(R (R (R Z3258 u119 119) u123 123) u125 125)⟩,Z5291⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6835 u89 89) u119 119),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z7339 u85 85) u119 119),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3505,Z5745⟩,⟨⟨(R Z1195 u85 85),(R (R Z6971 u85 85) u89 89),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2315,(R (R Z7464 u101 101) u119 119),Z2315,Z2315⟩,Z3825,(R Z6126 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R (R Z6220 u74 74) u119 119),(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z7018 u119 119),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2376 112),(R (R Z7503 u18 18) u85 85),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3868⟩,⟨⟨(R Z349 u67 67),(R (R Z6488 u85 85) u123 123),(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1546 96),(R (R Z7150 u101 101) u123 123),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z7634 u85 85) u89 89),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z5070⟩,⟨⟨(R (R Z640 u5 5) u9 9),(R (R Z6760 u74 74) u119 119),(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R (R Z1893 u5 5) u33 33),(R (R Z7263 u74 74) u123 123),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z3327,(R (R (R Z7851 u119 119) u123 123) u125 125),Z3327,Z3327⟩,Z5534⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z6888,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z2191,(R Z7382 u125 125),Z2191,Z2191⟩,Z3613,Z5871⟩⟩,⟨⟨⟨Z184,(R Z6288 u123 123),Z184,Z184⟩,⟨Z1375,Z7055,Z1375,Z1375⟩,⟨(R u112 Z2432 112),(R (R Z7535 u18 18) u119 119),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z4751⟩,⟨⟨(R u65 Z447 65),(R Z6588 u119 119),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1606 96),(R Z7181 u74 74),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z3018,(R (R (R Z7665 u85 85) u101 101) u123 123),Z3018,Z3018⟩,Z5145⟩,⟨⟨Z677,(R Z6793 u18 18),Z677,Z677⟩,⟨Z1993,(R Z7296 u89 89),Z1993,Z1993⟩,Z3392,Z5607⟩,⟨⟨(R u116 Z1024 116),(R (R Z6913 u74 74) u119 119),(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z2237,(R (R Z7410 u18 18) u125 125),Z2237,Z2237⟩,Z3663,(R Z6020 u58 58)⟩⟩,⟨⟨⟨Z267,(R Z6352 u18 18),Z267,Z267⟩,⟨(R u32 Z1430 32),(R Z7086 u18 18),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2479 112),(R Z7569 u85 85),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z4852⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R (R Z6702 u58 58) u123 123),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1655 96),(R (R (R Z7204 u18 18) u74 74) u89 89),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7704 u89 89) u125 125),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,Z5231⟩,⟨⟨Z749,(R Z6817 u125 125),Z749,Z749⟩,⟨(R u48 Z2048 48),(R Z7321 u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3449,Z5704⟩,⟨⟨(R u118 Z1139 118),(R (R Z6951 u18 18) u101 101),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u112 Z2281 112),(R (R Z7433 u85 85) u125 125),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3756,Z6075⟩⟩,⟨⟨⟨Z296,(R Z6419 u101 101),Z296,Z296⟩,⟨Z1486,(R Z7109 u85 85),Z1486,Z1486⟩,⟨(R u118 (R u117 Z2762 117) 118),(R Z7601 u119 119),(R u118 (R u117 Z2762 117) 118),(R u118 (R u117 Z2762 117) 118)⟩,Z4967⟩,⟨⟨Z567,(R Z6730 u125 125),Z567,Z567⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z7229 u74 74) u85 85),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7774 u101 101) u123 123),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z5306⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6853 u58 58),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z7344 u89 89),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3519,Z5785⟩,⟨⟨(R u32 Z1203 32),(R (R Z6978 u85 85) u119 119),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R Z2342 u101 101) u125 125),(R Z7470 u119 119),(R (R Z2342 u101 101) u125 125),(R (R Z2342 u101 101) u125 125)⟩,Z3830,(R Z6154 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u98 98),(R (R Z6231 u74 74) u125 125),(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R Z1330 u58 58),(R (R Z7033 u119 119) u125 125),(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨(R u112 Z2387 112),(R (R (R Z7509 u18 18) u58 58) u85 85),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3872⟩,⟨⟨Z354,(R Z6499 u89 89),Z354,Z354⟩,⟨(R u32 Z1573 32),(R Z7157 u125 125),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u118 (R u116 Z2878 116) 118),(R (R (R Z7640 u58 58) u85 85) u89 89),(R u118 (R u116 Z2878 116) 118),(R u118 (R u116 Z2878 116) 118)⟩,Z5083⟩,⟨⟨Z650,Z6766,Z650,Z650⟩,⟨Z1924,(R (R (R Z7270 u74 74) u101 101) u123 123),Z1924,Z1924⟩,Z3335,Z5541⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z6897 u119 119),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z2203,(R (R Z7395 u58 58) u123 123),Z2203,Z2203⟩,Z3618,Z5958⟩⟩,⟨⟨⟨(R Z188 u67 67),(R Z6302 u85 85),(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1394,(R Z7064 u119 119),Z1394,Z1394⟩,⟨(R u112 Z2436 112),(R (R (R Z7542 u18 18) u101 101) u119 119),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z4763⟩,⟨⟨Z472,(R (R Z6614 u101 101) u119 119),Z472,Z472⟩,⟨(R u96 Z1643 96),(R (R Z7188 u18 18) u74 74),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z3052,(R (R Z7672 u85 85) u125 125),Z3052,Z3052⟩,Z5164⟩,⟨⟨Z695,(R (R Z6798 u18 18) u101 101),Z695,Z695⟩,⟨Z2021,(R Z7306 u125 125),Z2021,Z2021⟩,Z3412,Z5656⟩,⟨⟨(R u116 Z1031 116),(R Z6920 u85 85),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R Z2241 u123 123),(R Z7415 u101 101),(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3670,Z6030⟩⟩,⟨⟨⟨Z276,(R Z6368 u18 18),Z276,Z276⟩,⟨(R u96 Z1445 96),(R (R Z7093 u18 18) u123 123),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2484 112),(R (R Z7575 u58 58) u85 85),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z4863⟩,⟨⟨Z542,(R (R Z6712 u123 123) u125 125),Z542,Z542⟩,⟨(R u50 (R u34 Z1724 34) 50),(R (R (R Z7211 u18 18) u74 74) u119 119),(R u50 (R u34 Z1724 34) 50),(R u50 (R u34 Z1724 34) 50)⟩,⟨(R Z3181 u58 58),(R (R (R Z7710 u89 89) u101 101) u123 123),(R Z3181 u58 58),(R Z3181 u58 58)⟩,Z5261⟩,⟨⟨Z765,(R Z6822 u85 85),Z765,Z765⟩,⟨(R u112 Z2071 112),(R Z7328 u119 119),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3456,Z5720⟩,⟨⟨Z1149,(R Z6959 u85 85),Z1149,Z1149⟩,⟨Z2295,(R (R Z7440 u89 89) u119 119),Z2295,Z2295⟩,Z3761,(R Z6098 u125 125)⟩⟩,⟨⟨⟨Z300,(R Z6444 u123 123),Z300,Z300⟩,⟨(R (R Z1516 u85 85) u125 125),(R (R Z7116 u85 85) u123 123),(R (R Z1516 u85 85) u125 125),(R (R Z1516 u85 85) u125 125)⟩,⟨(R u118 (R u117 Z2769 117) 118),(R (R Z7608 u101 101) u119 119),(R u118 (R u117 Z2769 117) 118),(R u118 (R u117 Z2769 117) 118)⟩,Z5028⟩,⟨⟨Z591,(R Z6745 u58 58),Z591,Z591⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z7235 u58 58) u74 74) u85 85),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7792 u119 119) u123 123),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩,Z5368⟩,⟨⟨Z921,(R (R Z6859 u101 101) u119 119),Z921,Z921⟩,⟨(R (R Z2135 u97 97) u121 121),(R (R Z7350 u58 58) u89 89),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,Z3525,Z5810⟩,⟨⟨(R u32 Z1219 32),(R Z6983 u89 89),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2346 u101 101) u125 125),(R (R Z7485 u119 119) u125 125),(R (R Z2346 u101 101) u125 125),(R (R Z2346 u101 101) u125 125)⟩,Z3854,(R Z6170 u74 74)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21414 ok21414)

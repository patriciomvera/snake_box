import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s19413 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 9298140893534214635566) (lf 1204363) (lf 1204363)) (node (lf 16845889723) (lf 78074452787214) (lf 16845889723) (lf 16845889723)) (lf 8523604055) (lf 3408193)) (node (node (lf 696349) (lf 9298239990318203011150) (lf 696349) (lf 696349)) (node (lf 125907840344261) (lf 8707809036785230168078) (lf 125907840344261) (lf 125907840344261)) (lf 15906726091) (lf 981891931754414110)) (node (node (lf 270353) (lf 141296774529038) (lf 270353) (lf 270353)) (node (lf 999913480378728646) (lf 107763280494630) (lf 999913480378728646) (lf 999913480378728646)) (lf 9298276040563618513076) (lf 8043555121041219354652)) (node (node (lf 7583703087) (lf 13154656360) (lf 7583703087) (lf 7583703087)) (lf 9076798002144061571270) (lf 2089087) (lf 8043735266125826129950))) (node (node (node (lf 1171595) (lf 9150566944242804670516) (lf 1171595) (lf 1171595)) (node (lf 12684992669) (lf 13154451506) (lf 12684992669) (lf 12684992669)) (lf 761937) (lf 3293523)) (node (node (lf 100615985488019) (lf 9372081014206750490710) (lf 100615985488019) (lf 100615985488019)) (node (lf 119310502125765) (lf 747680008897871894) (lf 119310502125765) (lf 119310502125765)) (lf 132507057627309) (lf 9371765723749927010320)) (node (node (lf 11678318759) (lf 17247387674) (lf 11678318759) (lf 11678318759)) (node (lf 16174948557) (lf 1126010965704917042) (lf 16174948557) (lf 16174948557)) (lf 135805995245751) (lf 7822257242551085383708)) (node (node (lf 168229171806259) (lf 1098987171535028294) (lf 168229171806259) (lf 168229171806259)) (lf 16711885013) (lf 2105593) (lf 9371846801737359360040))) (node (node (node (lf 25840603766799) (lf 9298276005921082507318) (lf 25840603766799) (lf 25840603766799)) (node (lf 17114325175) (lf 1126035155900645494) (lf 17114325175) (lf 17114325175)) (lf 1777825) (lf 3506545)) (node (node (lf 50029859676187) (lf 141297311612950) (lf 50029859676187) (lf 50029859676187)) (node (lf 8043708269824413548682) (lf 7382827034) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 62129856946281) (lf 7895918115857467949080)) (node (node (lf 15772115117) (lf 134151425761396) (lf 15772115117) (lf 15772115117)) (node (lf 8043744303020015894674) (lf 1126035159927177334) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 9445854497302812229816) (lf 9371927859933582409756)) (node (node (lf 93696104730989123407757334) (lf 141301337931858) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 122610245066955) (lf 3490065) (lf 8855364991469339918380))) (node (node (node (lf 10035389090458612408334) (lf 9372062984415078187066) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 1548473) (lf 945833992576516110) (lf 1548473) (lf 1548473)) (lf 909417) (lf 3342715)) (node (node (lf 52228882915351) (lf 115459526590546) (lf 52228882915351) (lf 52228882915351)) (node (lf 130305886822541) (lf 108862657904710) (lf 130305886822541) (lf 130305886822541)) (lf 2007157) (lf 6346391615862070296604)) (node (node (lf 15906218125) (lf 1157560355305472038) (lf 15906218125) (lf 15906218125)) (lf 48934106587159) (lf 9298289549712696230074) (lf 7600878300367170224158)) (node (node (lf 3825541145) (lf 1157562559026380908) (lf 3825541145) (lf 3825541145)) (lf 8389369933) (lf 3408159) (lf 9150404811357684154414)))) (node (node (node (node (lf 92919001391241) (lf 9372026949020989390894) (lf 92919001391241) (lf 92919001391241)) (node (lf 4094124061) (lf 13154451482) (lf 4094124061) (lf 4094124061)) (lf 14967070927) (lf 3522881)) (node (node (lf 47830836387863) (lf 9150566961834990714964) (lf 47830836387863) (lf 47830836387863)) (node (lf 1026932878649893058) (lf 1098956382189453326) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 1925323) (lf 1144052856904466556)) (node (node (lf 1319057) (lf 1157540563022135318) (lf 1319057) (lf 1319057)) (node (lf 7583965263) (lf 891803993067012134) (lf 7583965263) (lf 7583965263)) (lf 2023543) (lf 8855220867485170778140)) (node (node (lf 7583703081) (lf 17248583790) (lf 7583703081) (lf 7583703081)) (lf 5973401685) (lf 115457138711704186097745982) (lf 8855419026968287068190))) (node (node (node (lf 112709673787531) (lf 8043618185729653817398) (lf 112709673787531) (lf 112709673787531)) (node (lf 8523341883) (lf 137452107923578) (lf 8523341883) (lf 8523341883)) (lf 106390194915959185433296928) (lf 3408225)) (node (node (lf 819742003801809042) (lf 9298276025712291807322) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 972891882211819716) (lf 891795196973989910) (lf 972891882211819716) (lf 972891882211819716)) (lf 9298240007368016167116) (lf 9298140877041540218896)) (node (node (lf 97318121824421) (lf 10805379098) (lf 97318121824421) (lf 97318121824421)) (node (lf 1728595) (lf 111063828594762) (lf 1728595) (lf 1728595)) (lf 1117028513516011702) (lf 9297996768450533867548)) (node (node (lf 134702859460773) (lf 111061479784522) (lf 134702859460773) (lf 134702859460773)) (lf 1794139) (lf 3416479) (lf 9372026945722454507560))) (node (node (node (lf 113809185431691) (lf 8043708259921224646714) (lf 113809185431691) (lf 113809185431691)) (node (lf 516157) (lf 11007000686) (lf 516157) (lf 516157)) (lf 1925349) (lf 3252619)) (node (node (lf 1270064576834273307) (lf 141303082975340) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1679437) (lf 1107976778805067814) (lf 1679437) (lf 1679437)) (lf 111225898279995991730552880) (lf 7822230218754297856024)) (node (node (lf 128654538801290) (lf 141298384650278) (lf 128654538801290) (lf 128654538801290)) (node (lf 1744981) (lf 1107994367903989830) (lf 1744981) (lf 1744981)) (lf 69827377979483) (lf 8043537107742221467678)) (node (node (lf 135802505322663) (lf 1157562557281550418) (lf 135802505322663) (lf 135802505322663)) (lf 9224371956933029675210) (lf 3408153) (lf 8855419034664868462636))) (node (node (node (lf 6493974569610265067656) (lf 9372081006510169096264) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1515697) (lf 90169483837454) (lf 1515697) (lf 1515697)) (lf 974959) (lf 3506557)) (node (node (lf 34636696838159) (lf 141303083008108) (lf 34636696838159) (lf 34636696838159)) (node (lf 8707854109071898083468) (lf 129753378816104) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 68727329169461) (lf 7526983236581629083676)) (node (node (lf 1433647) (lf 141301337702450) (lf 1433647) (lf 1433647)) (lf 65427317907479) (lf 68727329366109) (lf 7527109338470707314718)) (node (node (lf 12416639145) (lf 137449758998638) (lf 12416639145) (lf 12416639145)) (lf 14832853197) (lf 3391789) (lf 9371783754641110941742)))) (node (node (node (node (lf 92369178460297) (lf 9371765743541136310324) (lf 92369178460297) (lf 92369178460297)) (node (lf 8389107757) (lf 11006967858) (lf 8389107757) (lf 8389107757)) (lf 17114587351) (lf 3490121)) (node (node (lf 1252047977422454807) (lf 9372026969911710318676) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 118211393167559) (lf 1107963581578461198) (lf 118211393167559) (lf 118211393167559)) (lf 62129722466349) (lf 6862891436130552741904)) (node (node (lf 98967590600869) (lf 1157554856673509398) (lf 98967590600869) (lf 98967590600869)) (node (lf 7583965257) (lf 945847188595556390) (lf 7583965257) (lf 7583965257)) (lf 66528440148023) (lf 8043591149838238384156)) (node (node (lf 11879702673) (lf 141303754555510) (lf 11879702673) (lf 11879702673)) (lf 5973385241) (lf 1153061708849987774) (lf 9150666011339979096094))) (node (node (node (lf 112711552868493) (lf 9371864823832450269238) (lf 112711552868493) (lf 112711552868493)) (node (lf 8523341871) (lf 129751499767912) (lf 8523341871) (lf 8523341871)) (lf 2105567) (lf 3514795)) (node (node (lf 963870386419851410) (lf 9372081028500401651824) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1486237360290627659) (lf 11006754842) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 9298240007367613317292) (lf 9298275985030361579536)) (node (node (lf 97318121808009) (lf 17247879194) (lf 97318121808009) (lf 97318121808009)) (node (lf 185823505596499) (lf 129755526299752) (lf 185823505596499) (lf 185823505596499)) (lf 66528440393833) (lf 9371864809538799108124)) (node (node (lf 134152768102564) (lf 141300801060938) (lf 134152768102564) (lf 134152768102564)) (lf 52232909840411) (lf 3547567) (lf 9297942734051098345516))) (node (node (node (lf 113811198697611) (lf 8043744288718243676218) (lf 113811198697611) (lf 113811198697611)) (node (lf 499761) (lf 108864805634118) (lf 499761) (lf 499761)) (lf 1925315) (lf 3449251)) (node (node (lf 6241361947) (lf 141304022499450) (lf 6241361947) (lf 6241361947)) (node (lf 114912724082885) (lf 135250937036850) (lf 114912724082885) (lf 114912724082885)) (lf 140753663295664) (lf 9371864807339775852568)) (node (node (lf 164930771091501) (lf 1157540564095877158) (lf 164930771091501) (lf 164930771091501)) (node (lf 121510330785989) (lf 1107996566927245386) (lf 121510330785989) (lf 121510330785989)) (lf 1702429936633724986) (lf 6862972508620426952734)) (node (node (lf 1107989974287310998) (lf 141303619682408) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 1126020867820241098) (lf 3522841) (lf 7822230230848925761582))) (node (node (node (lf 7674638256168252833928) (lf 8855419052257054507084) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 2105521) (lf 9076545759876487626766) (lf 2105521) (lf 2105521)) (lf 974887) (lf 3408255)) (node (node (lf 999887088878010510) (lf 141303619879028) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 61028197556239) (lf 129753378832492) (lf 61028197556239) (lf 61028197556239)) (lf 134706483601589) (lf 8043492070646436053020)) (node (node (lf 11879702671) (lf 10805428274) (lf 11879702671) (lf 11879702671)) (lf 135804250415303) (lf 114852675792889672658288700) (lf 8043618172535514284062)) (node (node (lf 12416622745) (lf 1157562559697469558) (lf 12416622745) (lf 12416622745)) (lf 16980353237) (lf 3195187) (lf 9150539919346505515054)))) (node (node (node (node (lf 900812294652559497) (lf 9371864822732938641460) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16980091067) (lf 135250937184374) (lf 16980091067) (lf 16980091067)) (lf 17114587295) (lf 3293515)) (node (node (lf 118207768879251) (lf 9150666042126304673878) (lf 118207768879251) (lf 118207768879251)) (node (lf 117661570228418) (lf 90170020659222) (lf 117661570228418) (lf 117661570228418)) (lf 139104127639725) (lf 8043492064049366286352)) (node (node (lf 125356406571173) (lf 1157560354231730198) (lf 125356406571173) (lf 125356406571173)) (node (lf 14027448521) (lf 13154189362) (lf 14027448521) (lf 14027448521)) (lf 140204444672215) (lf 9371765730346996776988)) (node (node (lf 16174686381) (lf 108862456528966) (lf 16174686381) (lf 16174686381)) (lf 14564384969) (lf 1056889) (lf 9371765736944066543656))) (node (node (node (lf 918828891648401546) (lf 9298140897932261146678) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12819325087) (lf 137448081277032) (lf 12819325087) (lf 12819325087)) (lf 2105565) (lf 3408241)) (node (node (lf 972878685320454294) (lf 141303753916449) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 113813212455051) (lf 13154189338) (lf 113813212455051) (lf 113813212455051)) (lf 69826572574767) (lf 8043483061248158040088)) (node (node (lf 12550791341) (lf 141304022384666) (lf 12550791341) (lf 12550791341)) (node (lf 120410819158163) (lf 137452107808872) (lf 120410819158163) (lf 120410819158163)) (lf 113643749955258445145505848) (lf 8043744272225569259548)) (node (node (lf 30239992635415) (lf 115459526295634) (lf 30239992635415) (lf 30239992635415)) (lf 67626072629275) (lf 3375377) (lf 9371846803936382615596))) (node (node (node (lf 927837191354318991) (lf 9371927876426256826426) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1564857) (lf 137452107956346) (lf 1564857) (lf 1564857)) (lf 15906676901) (lf 3187075)) (node (node (lf 990895282853224588) (lf 17248124978) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 112713566560397) (lf 13154680942) (lf 112713566560397) (lf 112713566560397)) (lf 16443662547) (lf 9371927857734559154200)) (node (node (lf 12684992677) (lf 91270270533670) (lf 12684992677) (lf 12684992677)) (node (lf 990910679573217476) (lf 137447141654632) (lf 990910679573217476) (lf 990910679573217476)) (lf 9372081034555501134042) (lf 7600869293167915466782)) (node (node (lf 3825655833) (lf 141303082762348) (lf 3825655833) (lf 3825655833)) (lf 8389369947) (lf 3391773) (lf 7379517380278345973806))) (node (node (node (lf 3557007385) (lf 9372062994310682837068) (lf 3557007385) (lf 3557007385)) (node (lf 1630403) (lf 7748542316153569624078) (lf 1630403) (lf 1630403)) (lf 66528037642281) (lf 878288799225069596)) (node (node (lf 1318945) (lf 90170759168014) (lf 1318945) (lf 1318945)) (node (lf 122609439695047) (lf 107763280003110) (lf 122609439695047) (lf 122609439695047)) (lf 139104664461525) (lf 9371657643955939688476)) (node (node (lf 105015105872015) (lf 141304022384690) (lf 105015105872015) (lf 105015105872015)) (lf 118211661586583) (lf 9445872513900345131196) (lf 9371783745845017919518)) (node (node (lf 1531963) (lf 9396355182) (lf 1531963) (lf 1531963)) (lf 6376087639) (lf 3359031) (lf 9298122879135705120814))))) (node (node (node (node (node (lf 1597579) (lf 9371927869829187059758) (lf 1597579) (lf 1597579)) (node (lf 137451705696443) (lf 1107963582786486286) (lf 137451705696443) (lf 137451705696443)) (lf 6376054815) (lf 3440961)) (node (node (lf 5704687645) (lf 9372026966613175435342) (lf 5704687645) (lf 5704687645)) (node (lf 125908377215173) (lf 945833994456023054) (lf 125908377215173) (lf 125908377215173)) (lf 1941739) (lf 1144021519950659638)) (node (node (lf 1319071) (lf 1157559254183215118) (lf 1319071) (lf 1319071)) (node (lf 8191291231262545068174) (lf 1107993271613702182) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 9298276040563618382004) (lf 9297933718055750565916)) (node (node (lf 3288702993) (lf 17248583784) (lf 3288702993) (lf 3288702993)) (lf 8191327264458147414166) (lf 69827243729007) (lf 9371900839435329765406))) (node (node (node (lf 13624270987) (lf 9298140896832749518900) (lf 13624270987) (lf 13624270987)) (node (lf 4228341815) (lf 9127657522) (lf 4228341815) (lf 4228341815)) (lf 1056857) (lf 3342675)) (node (node (lf 118208171532435) (lf 9150666044325327929434) (lf 118208171532435) (lf 118208171532435)) (node (lf 110514274869385) (lf 107762206703638) (lf 110514274869385) (lf 110514274869385)) (lf 139104127590605) (lf 8043618164838932889616)) (node (node (lf 12215189671) (lf 141300800765978) (lf 12215189671) (lf 12215189671)) (node (lf 14027432081) (lf 7382827058) (lf 14027432081) (lf 14027432081)) (lf 140204310192311) (lf 8043618171436002656284)) (node (node (lf 1482805) (lf 1107994370789785670) (lf 1482805) (lf 1482805)) (lf 14564368537) (lf 2105585) (lf 9371864816135868874792))) (node (node (node (lf 43432789811215) (lf 9372062982216054931510) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819226783) (lf 78074721665038) (lf 12819226783) (lf 12819226783)) (lf 2105553) (lf 3539313)) (node (node (lf 50031738724379) (lf 11007172744) (lf 50031738724379) (lf 50031738724379)) (node (lf 8634004080183119200394) (lf 91270471811110) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 62129722695761) (lf 8043492068447412797464)) (node (node (lf 15772000395) (lf 135250937389174) (lf 15772000395) (lf 15772000395)) (node (lf 8929188018558074372242) (lf 1062958370959196230) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1153058410315055288) (lf 9372026939125384740892)) (node (node (lf 101717107859607) (lf 1157559258746617938) (lf 101717107859607) (lf 101717107859607)) (lf 138003676356819) (lf 3522833) (lf 9371873825534146887724))) (node (node (node (lf 10035389090458612408334) (lf 9372080998813587701818) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 1548465) (lf 90169483345934) (lf 1548465) (lf 1548465)) (lf 974953) (lf 3375485)) (node (node (lf 34636696870927) (lf 141301338177618) (lf 34636696870927) (lf 34636696870927)) (node (lf 8707854109071898132676) (lf 111061681111114) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 68727597867093) (lf 6641539521041959993372)) (node (node (lf 97318390243469) (lf 1157562554328760358) (lf 97318390243469) (lf 97318390243469)) (lf 52232641470487) (lf 9372076526007534436538) (lf 8043600158137004769310)) (node (node (lf 8120639529) (lf 141303619682414) (lf 8120639529) (lf 8120639529)) (lf 6241755165) (lf 3424553) (lf 9297978763947629002798)))) (node (node (node (node (lf 110511187435657) (lf 9298276001523035996206) (lf 110511187435657) (lf 110511187435657)) (node (lf 8389107771) (lf 9127657498) (lf 8389107771) (lf 8389107771)) (lf 17114587355) (lf 3547567)) (node (node (lf 47832447000599) (lf 9298140914424935563348) (lf 47832447000599) (lf 47832447000599)) (node (lf 1026937276696404162) (lf 1107963581578412046) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 1941613) (lf 7895891089861657165840)) (node (node (lf 99517413531813) (lf 88520753217558) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436465169) (lf 909818391173873702) (lf 5436465169) (lf 5436465169)) (lf 8523817079) (lf 9371729701549977747484)) (node (node (lf 7583703057) (lf 134153573245044) (lf 7583703057) (lf 7583703057)) (lf 8120901719) (lf 115457138711701987074490430) (lf 9150566932148176764958))) (node (node (node (lf 112710479093899) (lf 9297996782744185028662) (lf 112710479093899) (lf 112710479093899)) (node (lf 4228309039) (lf 108860778807366) (lf 4228309039) (lf 4228309039)) (lf 1827037) (lf 3440993)) (node (node (lf 963857191877664914) (lf 9372063002007264231514) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 972891882211819656) (lf 82470754910230) (lf 972891882211819656) (lf 972891882211819656)) (lf 9298240007368016167084) (lf 9371927853336512643088)) (node (node (lf 101716168335525) (lf 17247830042) (lf 101716168335525) (lf 101716168335525)) (node (lf 50033618231379) (lf 111063828643914) (lf 50033618231379) (lf 50033618231379)) (lf 1144050661371592886) (lf 9371783744745506291740)) (node (node (lf 103366442524836) (lf 141300801011786) (lf 103366442524836) (lf 103366442524836)) (lf 51133398212635) (lf 3449251) (lf 9372080988917983051816))) (node (node (node (lf 113810124972175) (lf 9298086856935755857978) (lf 113810124972175) (lf 113810124972175)) (node (lf 516153) (lf 91268860756006) (lf 516153) (lf 516153)) (lf 1990885) (lf 3375481)) (node (node (lf 1270064576834289691) (lf 134151224230004) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 59928820162635) (lf 13154680882) (lf 59928820162635) (lf 59928820162635)) (lf 111225898279994892218925104) (lf 7600878297068635340824)) (node (node (lf 128655344107658) (lf 141300398866470) (lf 128655344107658) (lf 128655344107658)) (node (lf 7852433491) (lf 1107994367904038982) (lf 7852433491) (lf 7852433491)) (lf 69827377979451) (lf 6862963501421172195358)) (node (node (lf 135801968320663) (lf 141303082745960) (lf 135801968320663) (lf 135801968320663)) (lf 999920078253867210) (lf 3424537) (lf 9298140892434703007788))) (node (node (node (lf 7674566190327676371080) (lf 8855365009061525962828) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1515681) (lf 1107975677817045006) (lf 1515681) (lf 1515681)) (lf 909383) (lf 3539325)) (node (node (lf 52228882882575) (lf 10805674094) (lf 52228882882575) (lf 52228882882575)) (node (lf 1695823) (lf 11006754920) (lf 1695823) (lf 1695823)) (lf 1675405039931916340) (lf 7600770212876601507868)) (node (node (lf 61026049777679) (lf 10805379122) (lf 61026049777679) (lf 61026049777679)) (lf 65426780905495) (lf 68727329366077) (lf 7600896314765679738910)) (node (node (lf 12416639129) (lf 141304022384750) (lf 12416639129) (lf 12416639129)) (lf 16980353243) (lf 3522861) (lf 9371846805035894243374)))) (node (node (node (node (lf 109961364504713) (lf 7822257255745224917044) (lf 109961364504713) (lf 109961364504713)) (node (lf 8389107741) (lf 11006967912) (lf 8389107741) (lf 8389107741)) (lf 14967038111) (lf 3539273)) (node (node (lf 1252047979033116695) (lf 9372081013107238862932) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 963883583378350274) (lf 1125977980356378638) (lf 963883583378350274) (lf 963883583378350274)) (lf 68726792233005) (lf 8043483056850111528976)) (node (node (lf 1026919682631073957) (lf 88520753266710) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 5436416017) (lf 91266847932454) (lf 5436416017) (lf 5436416017)) (lf 69826975031351) (lf 9371756723147742019612)) (node (node (lf 16174686383) (lf 141304022990970) (lf 16174686383) (lf 16174686383)) (lf 8120901705) (lf 2105473) (lf 9372026940224896368670))) (node (node (node (lf 112711552966797) (lf 7896134305132256542774) (lf 112711552966797) (lf 112711552966797)) (node (lf 8523341855) (lf 9127706728) (lf 8523341855) (lf 8523341855)) (lf 1826977) (lf 3539297)) (node (node (lf 10330573028833030774806) (lf 9372081032898448162936) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 181425459003467) (lf 107763279904794) (lf 181425459003467) (lf 181425459003467)) (lf 8523751535) (lf 9372080975723843518480)) (node (node (lf 828759099802173604) (lf 134151224066074) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 120410953392339) (lf 13154238568) (lf 120410953392339) (lf 120410953392339)) (lf 66528305946681) (lf 8043708243428550230044)) (node (node (lf 134153036538020) (lf 1098989370558283850) (lf 134153036538020) (lf 134153036538020)) (lf 67626072694859) (lf 3383707) (lf 9371729710346070769708))) (node (node (node (lf 113811198828687) (lf 8855419042361449857082) (lf 113811198828687) (lf 113811198828687)) (node (lf 466993) (lf 111063828889674) (lf 466993) (lf 466993)) (lf 133056612303042) (lf 3473785)) (node (node (lf 6241624093) (lf 141296774774798) (lf 6241624093) (lf 6241624093)) (node (lf 130306155323595) (lf 111063829086282) (lf 130306155323595) (lf 130306155323595)) (lf 1153054011597390000) (lf 7896134288639582126104)) (node (node (lf 1351139265865973805) (lf 91270270484518) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 134705007206611) (lf 1107996566927294538) (lf 134705007206611) (lf 134705007206611)) (lf 140204713140467) (lf 8043564129339985739806)) (node (node (lf 1107986675685179542) (lf 141303753916520) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 1126021967331868874) (lf 3195163) (lf 8043591159733843034158))) (node (node (node (lf 14161207443) (lf 9298140910026889052236) (lf 14161207443) (lf 14161207443)) (node (lf 2105505) (lf 107761669832718) (lf 2105505) (lf 2105505)) (lf 581671) (lf 3473791)) (node (node (lf 999903581619609750) (lf 141304022532218) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 61028197523471) (lf 134151425392750) (lf 61028197523471) (lf 61028197523471)) (lf 139104933028053) (lf 8855148809891132719132)) (node (node (lf 12819226791) (lf 17247879218) (lf 12819226791) (lf 12819226791)) (lf 122609976631495) (lf 114852675792889672121417788) (lf 8855274911780210950174)) (node (node (lf 16711622837) (lf 13154484360) (lf 16711622837) (lf 16711622837)) (lf 14832803997) (lf 3277107) (lf 9298113871936450363438)))) (node (node (node (node (lf 9597722763) (lf 8855392017465150701620) (lf 9597722763) (lf 9597722763)) (node (lf 12685058221) (lf 91268592762918) (lf 12685058221) (lf 12685058221)) (lf 778333) (lf 3342667)) (node (node (lf 100615985504407) (lf 9372026971011221946454) (lf 100615985504407) (lf 100615985504407)) (node (lf 12101532535098593321030) (lf 90170020708374) (lf 12101532535098593321030) (lf 12101532535098593321030)) (lf 139104396091621) (lf 9371657637358869921808)) (node (node (lf 1368103) (lf 1125988427595989014) (lf 1368103) (lf 1368103)) (node (lf 16174948559) (lf 13154238514) (lf 16174948559) (lf 16174948559)) (lf 140204444672183) (lf 7379535384781250838556)) (node (node (lf 11879653521) (lf 141300532576326) (lf 11879653521) (lf 11879653521)) (lf 16711885015) (lf 1056881) (lf 8043618178033072422952))) (node (node (node (lf 918828892453707914) (lf 9371927874227233570870) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 17114325179) (lf 134149546344558) (lf 17114325179) (lf 17114325179)) (lf 1810593) (lf 3441009)) (node (node (lf 7969822190145161576584) (lf 141304022384673) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 120410282221707) (lf 13154238490) (lf 120410282221707) (lf 120410282221707)) (lf 62129856700463) (lf 9371648634557661675544)) (node (node (lf 11745468555) (lf 13154680993) (lf 11745468555) (lf 11745468555)) (node (lf 120410953375891) (lf 134153572876398) (lf 120410953375891) (lf 120410953375891)) (lf 113643749955257345633878072) (lf 8855419025868775440412)) (node (node (lf 65424633258023) (lf 141301337882706) (lf 65424633258023) (lf 65424633258023)) (lf 121510733439179) (lf 3408145) (lf 7600977387255553949740))) (node (node (node (lf 927837191354310794) (lf 9298239979323086733370) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1564849) (lf 129751768219756) (lf 1564849) (lf 1564849)) (lf 16443547845) (lf 3219847)) (node (node (lf 990895282853224588) (lf 13154656396) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 130306960629963) (lf 135253084897398) (lf 130306960629963) (lf 130306960629963)) (lf 16846348531) (lf 9150666008041444212760)) (node (node (lf 11611185293) (lf 141298385141798) (lf 11611185293) (lf 11611185293)) (lf 1098999269854716114) (lf 9372081034555501134010) (lf 7822230222052832739358)) (node (node (lf 8120639543) (lf 1157559260491448428) (lf 8120639543) (lf 8120639543)) (lf 6241869853) (lf 3440925) (lf 7600878309163263246382))) (node (node (node (lf 5704491033) (lf 9372081008709192351820) (lf 5704491033) (lf 5704491033)) (node (lf 1663171) (lf 909805197034340366) (lf 1663171) (lf 1663171)) (lf 62129453998121) (lf 878304192388087836)) (node (node (lf 270367) (lf 1157516373229092878) (lf 270367) (lf 270367)) (node (lf 113813078204559) (lf 91266444836902) (lf 113813078204559) (lf 113813078204559)) (lf 139104664461493) (lf 8043537106642709839900)) (node (node (lf 855780697969049742) (lf 141300801765450) (lf 855780697969049742) (lf 855780697969049742)) (lf 135804116164759) (lf 9445872513900345000124) (lf 9371846796239801221150)) (node (node (lf 67624059232283) (lf 135249326571638) (lf 67624059232283) (lf 67624059232283)) (lf 6376087631) (lf 3522871) (lf 9371909855430677545006))))) (node (node (node (node (node (lf 1597587) (lf 9150666020136072118318) (lf 1597587) (lf 1597587)) (node (lf 4094124085) (lf 82472499740694) (lf 4094124085) (lf 4094124085)) (lf 8523603999) (lf 3473729)) (node (node (lf 1237015) (lf 9372081009808703979598) (lf 1237015) (lf 1237015)) (node (lf 8412670172896167502018) (lf 9224317870850037137422) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16846250187) (lf 1144026468625399884)) (node (node (lf 1319069) (lf 1157516373765963798) (lf 1319069) (lf 1319069)) (node (lf 999913480378728590) (lf 1126007670123216934) (lf 999913480378728590) (lf 999913480378728590)) (lf 9298262528114529304756) (lf 9371720694350722990108)) (node (node (lf 7583703085) (lf 141303083466860) (lf 7583703085) (lf 7583703085)) (lf 9076798002144061571222) (lf 115457138711704186634747966) (lf 8043744273325080887326))) (node (node (node (lf 1663115) (lf 9372026952319524274228) (lf 1663115) (lf 1663115)) (node (lf 4228341807) (lf 135249057988658) (lf 4228341807) (lf 4228341807)) (lf 729121) (lf 3318163)) (node (node (lf 118209782145171) (lf 9298239996915272777818) (lf 118209782145171) (lf 118209782145171)) (node (lf 119310502125705) (lf 107762206752790) (lf 119310502125705) (lf 119310502125705)) (lf 139104127590573) (lf 9371864802941729341456)) (node (node (lf 12215238823) (lf 115459526115354) (lf 12215238823) (lf 12215238823)) (node (lf 16174948553) (lf 108864805339206) (lf 16174948553) (lf 16174948553)) (lf 1144050661371822294) (lf 8855274910680699322396)) (node (node (lf 7852171315) (lf 945866983227408458) (lf 7852171315) (lf 7852171315)) (lf 16711885001) (lf 3285391) (lf 9298140890235679752232))) (node (node (node (lf 43433863553039) (lf 9372080996614564446262) (lf 43433863553039) (lf 43433863553039)) (node (lf 17114325167) (lf 1062927586781134862) (lf 17114325167) (lf 17114325167)) (lf 1712289) (lf 3178869)) (node (node (lf 50031738740763) (lf 17248583816) (lf 50031738740763) (lf 50031738740763)) (node (lf 8634058123378647646346) (lf 91270471860262) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 62129722499121) (lf 9371657641756916432920)) (node (node (lf 12550791307) (lf 141303754293366) (lf 12550791307) (lf 12550791307)) (node (lf 8929206032956583854226) (lf 108859033976902) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 1153058410180837560) (lf 9372062967922403770396)) (node (node (lf 135802102669479) (lf 1108000967859552338) (lf 135802102669479) (lf 135802102669479)) (lf 138003676356811) (lf 3211543) (lf 9371900847131911159852))) (node (node (node (lf 1225023082331373585) (lf 9371864833728054919240) (lf 1225023082331373585) (lf 1225023082331373585)) (node (lf 1548449) (lf 107763146539022) (lf 1548449) (lf 1548449)) (lf 860231) (lf 3391869)) (node (node (lf 52228882915343) (lf 10805674088) (lf 52228882915343) (lf 52228882915343)) (node (lf 8117504253868195217548) (lf 115459727622226) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 68727597867061) (lf 6862900449926877265948)) (node (node (lf 103915460010125) (lf 17248583730) (lf 103915460010125) (lf 103915460010125)) (lf 65426781003847) (lf 2072701) (lf 9297978755151535980574)) (node (node (lf 8120639513) (lf 135250735710318) (lf 8120639513) (lf 8120639513)) (lf 8389369885) (lf 3457321) (lf 8043618181331607306286)))) (node (node (node (node (lf 110512261177481) (lf 9372062977818008420398) (lf 110512261177481) (lf 110512261177481)) (node (lf 4094074909) (lf 9127706650) (lf 4094074909) (lf 4094074909)) (lf 14967070879) (lf 3424585)) (node (node (lf 47832447049751) (lf 9371927890719907987540) (lf 47832447049751) (lf 47832447049751)) (node (lf 1026937276964839618) (lf 1125977980356329486) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 68727060930637) (lf 9371630615761105649680)) (node (node (lf 125905692598437) (lf 141297311350806) (lf 125905692598437) (lf 125905692598437)) (node (lf 7583965261) (lf 909818391576526886) (lf 7583965261) (lf 7583965261)) (lf 69827109511255) (lf 6862999529118679597084)) (node (node (lf 11879702701) (lf 141303620337780) (lf 11879702701) (lf 11879702701)) (lf 5973401625) (lf 9445881521099733975230) (lf 9298140884738121613342))) (node (node (node (lf 112711552835723) (lf 9371846809433940754486) (lf 112711552835723) (lf 112711552835723)) (node (lf 4228309023) (lf 108860778856518) (lf 4228309023) (lf 4228309023)) (lf 1827033) (lf 3473761)) (node (node (lf 963870386017198226) (lf 9372081016405773746266) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 972891882211803272) (lf 1107967979624923158) (lf 972891882211803272) (lf 972891882211803272)) (lf 9298240007368015970476) (lf 9150666003643397701648)) (node (node (lf 92919941079177) (lf 141303082745882) (lf 92919941079177) (lf 92919941079177)) (node (lf 185823237144659) (lf 115461875105874) (lf 185823237144659) (lf 185823237144659)) (lf 1144050111280234678) (lf 9371846795140289593372)) (node (node (lf 1098981675520925860) (lf 1157554860163170378) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 67626206978075) (lf 3482023) (lf 7600842279266732589100))) (node (node (node (lf 113811198713999) (lf 9371873833230728282170) (lf 113811198713999) (lf 113811198713999)) (node (lf 516145) (lf 91268861198374) (lf 516145) (lf 516145)) (lf 1876163) (lf 3408249)) (node (node (lf 1286173) (lf 141303619846260) (lf 1286173) (lf 1286173)) (node (lf 59929625469003) (lf 11006705714) (lf 59929625469003) (lf 59929625469003)) (lf 140753663525072) (lf 9371765728147973521432)) (node (node (lf 128655344124042) (lf 891803996489564198) (lf 128655344124042) (lf 128655344124042)) (node (lf 119311307530437) (lf 1126008766681956422) (lf 119311307530437) (lf 119311307530437)) (lf 68727731871803) (lf 8043555122140730982430)) (node (node (lf 855785096552431766) (lf 10805428328) (lf 855785096552431766) (lf 855785096552431766)) (lf 1126021967399051474) (lf 3473689) (lf 9372026947921477763116))) (node (node (node (lf 7674638256168252850316) (lf 9298086866831360507980) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 2105529) (lf 1125990076326559758) (lf 2105529) (lf 2105529)) (lf 909351) (lf 3359103)) (node (node (lf 52231030431767) (lf 17248125038) (lf 52231030431767) (lf 52231030431767)) (node (lf 61028197556295) (lf 134151425392744) (lf 61028197556295) (lf 61028197556295)) (lf 1675407238955171892) (lf 7822131141761518780444)) (node (node (lf 91277957943850287122137102) (lf 17247830066) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 119311441748167) (lf 114852675792889672658419804) (lf 7822257243650597011486)) (node (node (lf 16711622839) (lf 1108019659557224564) (lf 16711622839) (lf 16711622839)) (lf 14832853149) (lf 3359023) (lf 8855355985369596788782)))) (node (node (node (node (lf 109962438246537) (lf 8043618184630142189620) (lf 109962438246537) (lf 109962438246537)) (node (lf 12685107381) (lf 11006967918) (lf 12685107381) (lf 12685107381)) (lf 17114587343) (lf 3244363)) (node (node (lf 87421443301523) (lf 9150566962934502342742) (lf 87421443301523) (lf 87421443301523)) (node (lf 113263121064130) (lf 9224480000436622770190) (lf 113263121064130) (lf 113263121064130)) (lf 132507057873101) (lf 9371648630159615164432)) (node (node (lf 125355869667493) (lf 141297311399958) (lf 125355869667493) (lf 125355869667493)) (node (lf 7583965201) (lf 1107976775717945382) (lf 7583965201) (lf 7583965201)) (lf 140204444672243) (lf 6863008536317934354460)) (node (node (lf 11879686313) (lf 909835987185123398) (lf 11879686313) (lf 11879686313)) (lf 8120901657) (lf 1056895) (lf 9372080983420424912926))) (node (node (node (lf 774704907479523466) (lf 9371900852629469298742) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12819325111) (lf 134149546344552) (lf 12819325111) (lf 12819325111)) (lf 1810649) (lf 3285391)) (node (node (lf 828750302635278472) (lf 17247830049) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 181425459019851) (lf 91266444738586) (lf 181425459019851) (lf 181425459019851)) (lf 7584210991) (lf 5829873772398985314328)) (node (node (lf 828759099802173576) (lf 141303619682330) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 133605092925651) (lf 134153572876392) (lf 133605092925651) (lf 133605092925651)) (lf 113643749955258445950943288) (lf 8043735265026314502172)) (node (node (lf 1098981675520925860) (lf 1157560357721391178) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 50033349713947) (lf 3211535) (lf 9371765739143089799212))) (node (node (node (lf 783713206245908618) (lf 9150566947541339553850) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 96718788214909369626001440) (lf 13154484328) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 16443613413) (lf 3506553)) (node (node (lf 10478164998020239958042) (lf 141297311645718) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 121509793849541) (lf 115461875597394) (lf 121509793849541) (lf 121509793849541)) (lf 16577896691) (lf 9150548914451132366872)) (node (node (lf 1351139265865973805) (lf 141298385092646) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 134704470319301) (lf 115456103743570) (lf 134704470319301) (lf 134704470319301)) (lf 140204713140459) (lf 6715425577628246376478)) (node (node (lf 9076653869361651826838) (lf 137449758998632) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 6241869909) (lf 3277083) (lf 9150395804158429397038))) (node (node (node (lf 14094090387) (lf 9150666036628746534988) (lf 14094090387) (lf 14094090387)) (node (lf 9445588753034933305504) (lf 107761669881870) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 8121098345) (lf 3506559)) (node (node (lf 999903581619609742) (lf 1157507577135939598) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 114912858300615) (lf 135250937036910) (lf 114912858300615) (lf 114912858300615)) (lf 139104933028021) (lf 9150296715071022415900)) (node (node (lf 11745419407) (lf 141303619682354) (lf 11745419407) (lf 11745419407)) (lf 135804653068499) (lf 114852675792886373586534460) (lf 9150422816960100646942)) (node (node (lf 12416524441) (lf 108861047504966) (lf 12416524441) (lf 12416524441)) (lf 16980353229) (lf 3309875) (lf 9371900848231422787630)))) (node (node (node (node (lf 1155211) (lf 9150539922645040398388) (lf 1155211) (lf 1155211)) (node (lf 12685058205) (lf 91268592812070) (lf 12685058205) (lf 12685058205)) (lf 778329) (lf 3391821)) (node (node (lf 118208171548823) (lf 9298276023513268551766) (lf 118208171548823) (lf 118208171548823)) (node (lf 1477237858288402505) (lf 1107975678353915926) (lf 1477237858288402505) (lf 1477237858288402505)) (lf 139104396091597) (lf 9371720687753653223440)) (node (node (lf 100617059377319) (lf 1157562553255018518) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027448465) (lf 135253084520498) (lf 14027448465) (lf 14027448465)) (lf 136905775308983) (lf 7527109337371195686940)) (node (node (lf 168228903354419) (lf 108862456578118) (lf 168228903354419) (lf 168228903354419)) (lf 14564384921) (lf 2105599) (lf 9297996775047603634216))) (node (node (node (lf 918828892453732493) (lf 9150666024534118629430) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12819292335) (lf 135249057988718) (lf 12819292335) (lf 12819292335)) (lf 1777873) (lf 3457393)) (node (node (lf 972878685320454280) (lf 137449759055994) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 129207314800843) (lf 111057654333466) (lf 129207314800843) (lf 129207314800843)) (lf 8523735087) (lf 6862900447727854010392)) (node (node (lf 15772016813) (lf 17248321640) (lf 15772016813) (lf 15772016813)) (node (lf 133605361344659) (lf 135253084520558) (lf 133605361344659) (lf 133605361344659)) (lf 136905775554745) (lf 9150566931048665137180)) (node (node (lf 65424633258007) (lf 1157554860700041298) (lf 65424633258007) (lf 65424633258007)) (lf 138003542139091) (lf 3440913) (lf 8043699245025388494892))) (node (node (node (lf 1187857) (lf 9372026955618059157562) (lf 1187857) (lf 1187857)) (node (lf 1564833) (lf 135249326424174) (lf 1564833) (lf 1564833)) (lf 16443547813) (lf 3277179)) (node (node (lf 17044242358287) (lf 17248583820) (lf 17044242358287) (lf 17044242358287)) (node (lf 114912724033677) (lf 137452108152954) (lf 114912724033677) (lf 114912724033677)) (lf 16577880275) (lf 9372026936926361485336)) (node (node (lf 15906218149) (lf 1098969579348983846) (lf 15906218149) (lf 15906218149)) (lf 1098999269854716100) (lf 9372081034555501002938) (lf 8043591150937750011934)) (node (node (lf 3825639449) (lf 1157560360003092588) (lf 3825639449) (lf 3825639449)) (lf 8389369941) (lf 3473693) (lf 7896026214343152943150))) (node (node (node (lf 5704687641) (lf 9298140911126400680014) (lf 5704687641) (lf 5704687641)) (node (lf 1728707) (lf 909805197436993550) (lf 1728707) (lf 1728707)) (lf 66527500509225) (lf 981891931620196380)) (node (node (lf 270365) (lf 891801246435426318) (lf 270365) (lf 270365)) (node (lf 122609439694991) (lf 91266847490086) (lf 122609439694991) (lf 122609439694991)) (lf 139104664330421) (lf 9371702679952213475356)) (node (node (lf 3288719405) (lf 115461875572818) (lf 3288719405) (lf 3288719405)) (lf 135804653068487) (lf 9445872513899808129212) (lf 8043699237328807100446)) (node (node (lf 67623924949019) (lf 675618018558132238) (lf 67623924949019) (lf 67623924949019)) (lf 8523604059) (lf 3350935) (lf 8855419035764380090414))))) (node (node (node (node (node (lf 13020315786) (lf 9298239972726016966702) (lf 13020315786) (lf 13020315786)) (node (lf 4094124077) (lf 1107967980832997398) (lf 4094124077) (lf 4094124077)) (lf 14967070935) (lf 3506497)) (node (node (lf 30238650343447) (lf 9150548947436481200212) (lf 30238650343447) (lf 30238650343447)) (node (lf 954875284611965122) (lf 78072708399118) (lf 954875284611965122) (lf 954875284611965122)) (lf 2056427) (lf 1144046259834699888)) (node (node (lf 1319065) (lf 141297310908438) (lf 1319065) (lf 1319065)) (node (lf 999913480378695822) (lf 891803992664358950) (lf 999913480378695822) (lf 999913480378695822)) (lf 9298276040562678857908) (lf 8043564128240474112028)) (node (node (lf 3288670225) (lf 13154656366) (lf 3288670225) (lf 3288670225)) (lf 9076798002144061472918) (lf 115457138711704186634616894) (lf 9150548917749667250206))) (node (node (node (lf 95117487743115) (lf 9372080995515052818484) (lf 95117487743115) (lf 95117487743115)) (node (lf 4228341791) (lf 135253084668022) (lf 4228341791) (lf 4228341791)) (lf 1056849) (lf 3375457)) (node (node (lf 118209782210711) (lf 9372026973210245202010) (lf 118209782210711) (lf 118209782210711)) (node (lf 119310502109321) (lf 891795196571336726) (lf 119310502109321) (lf 119310502109321)) (lf 139104127393965) (lf 9150566924451595370512)) (node (node (lf 1333122668064800809) (lf 141301337702426) (lf 1333122668064800809) (lf 1333122668064800809)) (node (lf 14027399313) (lf 108864805388358) (lf 14027399313) (lf 14027399313)) (lf 1144050661371822262) (lf 9150422815860589019164)) (node (node (lf 134702591025317) (lf 1157540566511796298) (lf 134702591025317) (lf 134702591025317)) (lf 14564270233) (lf 3318163) (lf 9371927866530652176424))) (node (node (node (lf 1216014783430770703) (lf 8043699252721969889338) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 17114325151) (lf 13154680972) (lf 17114325151) (lf 17114325151)) (lf 9445732885817342951584) (lf 3309941)) (node (node (lf 1270046982769180699) (lf 17248092264) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 8634058124478159274122) (lf 1098969579550310438) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 111225898279995991998988336) (lf 9371720692151699734552)) (node (node (lf 102266259734666) (lf 141304022728826) (lf 102266259734666) (lf 102266259734666)) (node (lf 8929206034056095482002) (lf 1098987168515031110) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 2056315) (lf 9372080982320913285148)) (node (node (lf 105015642742935) (lf 1157560358258262098) (lf 105015642742935) (lf 105015642742935)) (lf 138003407855819) (lf 3375385) (lf 9371909854331165917228))) (node (node (node (lf 79724190736521) (lf 9372026963314640552008) (lf 79724190736521) (lf 79724190736521)) (node (lf 2105533) (lf 90169483788302) (lf 2105533) (lf 2105533)) (lf 860199) (lf 3416479)) (node (node (lf 52231030431771) (lf 17248125032) (lf 52231030431771) (lf 52231030431771)) (node (lf 8707854109071898132620) (lf 115459727671378) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 66528305913909) (lf 7379409283991684235292)) (node (node (lf 8707709976289488437388) (lf 141300800766002) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 65426781003799) (lf 68727732084845) (lf 9371765731446508404766)) (node (node (lf 12416639157) (lf 141303753916526) (lf 12416639157) (lf 12416639157)) (lf 14832853205) (lf 3522857) (lf 8855274920576303972398)))) (node (node (node (node (lf 110512261243017) (lf 9372080992216517935150) (lf 110512261243017) (lf 110512261243017)) (node (lf 4094009373) (lf 91270472073254) (lf 4094009373) (lf 4094009373)) (lf 14967038159) (lf 3457353)) (node (node (lf 1252030385236410391) (lf 9298239993616737894484) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 1630279) (lf 1098956382189502478) (lf 1630279) (lf 1630279)) (lf 68727060930605) (lf 5829873768000938803216)) (node (node (lf 125906229502117) (lf 1062938032812687382) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436448785) (lf 945847188192903206) (lf 5436448785) (lf 5436448785)) (lf 69827109511223) (lf 7822230220953321111580)) (node (node (lf 11879702697) (lf 135253084872822) (lf 11879702697) (lf 11879702697)) (lf 8120901717) (lf 1153061709118423230) (lf 9371927861033094037534))) (node (node (node (lf 112710479126669) (lf 9150503894947532996662) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228243487) (lf 111059802062922) (lf 4228243487) (lf 4228243487)) (lf 1827025) (lf 3490145)) (node (node (lf 963870386419859607) (lf 9372063014101892137072) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1663051) (lf 11006705690) (lf 1663051) (lf 1663051)) (lf 9298226494919463764140) (lf 9372026932528314974224)) (node (node (lf 101716168335497) (lf 10805428250) (lf 101716168335497) (lf 101716168335497)) (node (lf 185823505580115) (lf 115461875155026) (lf 185823505580115) (lf 185823505580115)) (lf 2039929) (lf 8043699236229295472668)) (node (node (lf 134153036562613) (lf 111061479833674) (lf 134153036562613) (lf 134153036562613)) (lf 52232909905947) (lf 3514795) (lf 8855220876281263800364))) (node (node (node (lf 96217938911371) (lf 8043735281518988918842) (lf 96217938911371) (lf 96217938911371)) (node (lf 499769) (lf 91268861247526) (lf 499769) (lf 499769)) (lf 1990891) (lf 3424633)) (node (node (lf 4093878299) (lf 141303754063990) (lf 4093878299) (lf 4093878299)) (node (lf 1495245659191222346) (lf 11006754866) (lf 1495245659191222346) (lf 1495245659191222346)) (lf 140753663525040) (lf 8043618169236979400728)) (node (node (lf 1417261) (lf 945847192018108454) (lf 1417261) (lf 1417261)) (node (lf 134704738771155) (lf 111058057232458) (lf 134704738771155) (lf 134704738771155)) (lf 69827243499579) (lf 9371720695450234617886)) (node (node (lf 1107989974287311014) (lf 17247879272) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 1126021967399051466) (lf 3490073) (lf 9372080991117006307372))) (node (node (node (lf 7674638256168252850312) (lf 9371900864724097204300) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1450145) (lf 747675610448707598) (lf 1450145) (lf 1450145)) (lf 974919) (lf 3383707)) (node (node (lf 86441664369572614550765582) (lf 134151224262772) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 43435743043599) (lf 137449960325224) (lf 43435743043599) (lf 43435743043599)) (lf 139104664576213) (lf 7895918118056491204636)) (node (node (lf 11879702695) (lf 141303082745906) (lf 11879702695) (lf 11879702695)) (lf 135804250415315) (lf 114852675792889672658419772) (lf 7896044219945569435678)) (node (node (lf 12416622761) (lf 1157560360539963508) (lf 12416622761) (lf 12416622761)) (lf 14832804045) (lf 3162419) (lf 9371864819434403758126)))) (node (node (node (node (lf 109962438312073) (lf 9297996781644673400884) (lf 109962438312073) (lf 109962438312073)) (node (lf 12685107373) (lf 134151425556596) (lf 12685107373) (lf 12685107373)) (lf 14966972575) (lf 3260747)) (node (node (lf 100615582834835) (lf 9298140915524447191126) (lf 100615582834835) (lf 100615582834835)) (node (lf 117661167575234) (lf 107763146604566) (lf 117661167575234) (lf 117661167575234)) (lf 139104127639757) (lf 6862900443329807499280)) (node (node (lf 125356406538405) (lf 1157559254720086038) (lf 125356406538405) (lf 125356406538405)) (node (lf 14027448525) (lf 1107976775717994534) (lf 14027448525) (lf 14027448525)) (lf 136905775538359) (lf 8043600157037493141532)) (node (node (lf 11879686289) (lf 945864784204152902) (lf 11879686289) (lf 11879686289)) (lf 14564384981) (lf 1056893) (lf 9371729708147047514152))) (node (node (node (lf 918820095555379338) (lf 9371909859828724056118) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 12819325103) (lf 135249057988712) (lf 12819325103) (lf 12819325103)) (lf 1810641) (lf 3375473)) (node (node (lf 972865490711134344) (lf 17247879201) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 120410416455883) (lf 91266847391770) (lf 120410416455883) (lf 120410416455883)) (lf 69826572574799) (lf 6862891440528599253016)) (node (node (lf 828759099802157192) (lf 141303753916442) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 118211795902611) (lf 135253084520552) (lf 118211795902611) (lf 118211795902611)) (lf 113643749955258445950812216) (lf 9371900838335818137628)) (node (node (lf 1499191) (lf 1126010968322555978) (lf 1499191) (lf 1499191)) (lf 67626072694811) (lf 3326223) (lf 8043618180232095678508))) (node (node (node (lf 927828394321764490) (lf 9298140900131284402234) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1564861) (lf 135253084700790) (lf 1564861) (lf 1564861)) (lf 15906676933) (lf 3539321)) (node (node (lf 120958896832669) (lf 17248124954) (lf 120958896832669) (lf 120958896832669)) (node (lf 130305886871749) (lf 13154680936) (lf 130305886871749) (lf 130305886871749)) (lf 16846332147) (lf 9150566928849641881624)) (node (node (lf 11879686309) (lf 1157554857747251238) (lf 11879686309) (lf 11879686309)) (node (lf 9003002018649834406084) (lf 135247849963624) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 138004481663163) (lf 6862999530218191224862)) (node (node (lf 1107989974220062870) (lf 141304022384744) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 6241869901) (lf 3293467) (lf 9371756733043346669614))) (node (node (node (lf 237593) (lf 9372026965513663807564) (lf 237593) (lf 237593)) (node (lf 1614019) (lf 1107993270003089422) (lf 1614019) (lf 1614019)) (lf 66528037642313) (lf 3539327)) (node (node (lf 8191210140627843072142) (lf 141296773840910) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 114912858300559) (lf 1126035157779693686) (lf 114912858300559) (lf 114912858300559)) (lf 136905641074869) (lf 9297870667660967264284)) (node (node (lf 12819226767) (lf 141303753916466) (lf 12819226767) (lf 12819226767)) (lf 135804116164807) (lf 139105067245805) (lf 9297996769550045495326)) (node (node (lf 16711622825) (lf 115458117271634) (lf 16711622825) (lf 16711622825)) (lf 14832738461) (lf 3326259) (lf 9150548926545760272430)))) (node (node (node (node (lf 13624254603) (lf 9298113875234985246772) (lf 13624254603) (lf 13624254603)) (node (lf 16980091061) (lf 1107976776926019622) (lf 16980091061) (lf 16980091061)) (lf 761945) (lf 3227987)) (node (node (lf 118209782161559) (lf 9372062999808240975958) (lf 118209782161559) (lf 118209782161559)) (node (lf 114912455614661) (lf 747680008495218710) (lf 114912455614661) (lf 114912455614661)) (lf 139104396091565) (lf 8043591143241168617488)) (node (node (lf 100067236446375) (lf 141298384551962) (lf 100067236446375) (lf 100067236446375)) (node (lf 14027432137) (lf 1062960569982206002) (lf 14027432137) (lf 14027432137)) (lf 140204310421719) (lf 7600896313666168111132)) (node (node (lf 168229171789875) (lf 141300532625478) (lf 168229171789875) (lf 168229171789875)) (lf 14564368585) (lf 2105597) (lf 9371783751342576058408))) (node (node (node (lf 1171471) (lf 9372026953419035902006) (lf 1171471) (lf 1171471)) (node (lf 12819292319) (lf 137448081277038) (lf 12819292319) (lf 12819292319)) (lf 2105561) (lf 3482023)) (node (node (lf 32437673631771) (lf 17248125064) (lf 32437673631771) (lf 32437673631771)) (node (lf 8634058124478226456770) (lf 111058056986650) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 69826438094895) (lf 7600770210677578252312)) (node (node (lf 12550774923) (lf 17248321646) (lf 12550774923) (lf 12550774923)) (node (lf 8929206034056162730178) (lf 137452107808878) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 1153058410315284664) (lf 9298140883638609985564)) (node (node (lf 65424633159703) (lf 115459526344786) (lf 65424633159703) (lf 65424633159703)) (lf 138003542139083) (lf 3457297) (lf 9371864818334892130348))) (node (node (node (lf 1225005489071464462) (lf 9298276008120105762874) (lf 1225005489071464462) (lf 1225005489071464462)) (node (lf 2105535) (lf 738672811790483470) (lf 2105535) (lf 2105535)) (lf 15369543845) (lf 3309947)) (node (node (lf 34636696870935) (lf 111061480079434) (lf 34636696870935) (lf 34636696870935)) (node (lf 121509793800333) (lf 108862657855558) (lf 121509793800333) (lf 121509793800333)) (lf 16846315731) (lf 9372080980121890029592)) (node (node (lf 12684992653) (lf 1157559255793827878) (lf 12684992653) (lf 12684992653)) (lf 1761367) (lf 9372081034554964132026) (lf 6863008537417445982238)) (node (node (lf 8120639541) (lf 1126029660020228204) (lf 8120639541) (lf 8120639541)) (lf 6241820701) (lf 3490077) (lf 8855256906177794457646))) (node (node (node (lf 434205) (lf 9371927887421373104206) (lf 434205) (lf 434205)) (node (lf 117111747322053) (lf 945833994053369870) (lf 117111747322053) (lf 117111747322053)) (lf 16846266603) (lf 878304192522305566)) (node (node (lf 270361) (lf 141296774479886) (lf 270361) (lf 270361)) (node (lf 122609439662223) (lf 107763280445478) (lf 122609439662223) (lf 122609439662223)) (lf 9298276040563618513108) (lf 6862963500321660567580)) (node (node (lf 3288719377) (lf 141301338636370) (lf 3288719377) (lf 3288719377)) (lf 135804116066455) (lf 9445872510601273245884) (lf 7896134291938117009438)) (node (node (lf 16845873339) (lf 90169484050446) (lf 16845873339) (lf 16845873339)) (lf 6376087583) (lf 3375425) (lf 9150566940944269787182))))))
set_option maxRecDepth 524288 in
private def p19413 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16742d1883f0b42210c2f2882d08ee0e4c317859f108a110c21c89cb091e12343da8831106a0ba401880330d421c643b381e303be1e64408810b127920d62ce85a3107e167c422862f0b42210c2f2882d08ee272c2468831091e1ed4270838f072609b4133835508b620d416c8031006620ec350871909ae1d9c28081e317821e6241ac59d0b4620fc2d088430bca20b423b88e6871f16742d1883f0b42210c2f2882d08ee167c4228683106a138c4c2838e979f1ed45e3c48f13952616145845b13a10e3e2ce88350872110c317859d0b3e21142d1883f0bca20b44c2883105d21684421847704da099c4e5848f0f6a00c401986a10e320e3c0f181df0f3220445e0c10b035526162468984919b116c14648c9803e001a3b3c59f0b3a211410983e50b4620fc18a818b02021684421859304e61d9a1c7c59f0b3a211410983e50b4620fc18a818b02021684421859304e6138c1c787678a76193432785a90b5617642de862b01aa018421480e5007e2ebc3b345e58c5e16742d088430b4620fc2cf8845088610fc138826d0bca11e43cc8bc111920ab409b848f091a117c3da8831021609fc408850709ca23325e0c59d0b4620fc2d088430bca11e43cc800d0d42003c3668bd317a216742d1883f062a1684421839501fe10e4139826700ca16f42df85ab0b5a172c302862d016620dc06b8718906f02142cf859d108a164c218827304be0f94109842904aa03b407987668bcb18bc2ce85a11086168c41f859f108a1a0c221843f08722f54247848d0f6a20c45e385e5179e0b8c174801f00621a840808bc106b20e2c41b8337000d2f1e2ce85a1108610fc139826d03ca2f4c5e345e5918e16742d08843106a0e3c2cf884509c6164c29d86530b5a179432785ab0b7a168c41f8bd5091a20c424787b50c5e110c21c827104ce2f445dc82e902ce0a044e881270a0e042c3cc4bb980621a840808bb897ab18bc4e54bd383c607943cc800f0d992f460c4818b0f3200343504bcf8c5e16742d1883f0b3e211413f8bcd906212344e54bc18c5e16742d088430b4620fc2cf88450b26110c21f843904e6099c1ae80d709c21c6429d8bcd0c9e123c24685ab0f6a20c42de82e900621a840c58bb9862a0192317c59d0b42210c2cf8845087e10e45e0862f08ae11544e884e306ba20d2317c4830b3a168442185a30b3e10fc21c84a9177218bc1c78393106a20b413f8358934f0ee44d3463983160c54265462f9772168c2cf8483095212ac2ce843904e6099c5e786390c5e1c6231ccbc1091616742d088430b4620fc2cf88450b2610fc139826d07ca084c2ba8bcd0cca094c0f181e50b521e643668639017a132c007831110592f3e2ce85a11086167c422843f08721384271835b10692f3610983e50a7615d45e5c64d1787199c3324bb98b46167c24184a909562f04245859d0b42210c41f88450b2610e4139826717861e640f1818917922f2c29d864d0c9e16a42d586650c76132c21083150aea1a84109803117712f2e2d1859f090612a42ce85a11086110c21f827304da0e2c1c78393072a20dc41a882d0d9a09fc05c837905512f262cf859d0b42210c422826d04ce138427281af10212f1e05e86cc978b110c1398271006201c25e1c5a30b3e120c255859d0b42210c422868304da2f0c0d6881109ca120c2d1859f095605844784bc389b2114a5e0c59d0b42210c2d18475107d20ee4d589d70b3a10e421883c913760ecc41d4bbf93ae26ac1d989ba977b274c23489ce9777030c2a689389773036438c4bb786f2169a5dac5a30b3e120c2544bb38b3a10542234239847203d2381cbb30416081c3814bb38dfe08443944bb18b320e2c1fc8428975f097c21880f4975b04740bd4b9f820a035a1a0c3410795237613b831908122e9c5cf8447056e0e7c14648db91b6237413a4bab886210cc13a4ba989b60742269c5a309a52e9e1f383e905192e963008254973f0c645cf844686830d041a184df079d2e8e13b828a8cdb19b412a4ba189aa149a078c10301e12e7e1508302973b136c2924b9b8b6218ca5ccc5ab0c9d054612a81510c02199c2f4462f806603622d7c5af0c5e10a2336c5ff0cb719bc33645c58cb617125cbc01d000d2e5608581369727136c22941ad8216086c0d640b5820e02d25c8c45708a502ee08380ba971f185430f465f8c4a197a5c6c48708a52e2e2448452971309ec24482c686c70d8c1b08428852709e4149458b8b2a162a5c3c6670bb12e1612a863d0c7e18122d2c0cb0baa169430b82b49707199c31c4647803a056c01a462188ba114a2d3c279053113b6197862109da169c3234b8186ee14a23f7c5a30b3e16744078809091a1fba4b3c44304e609c4018806c8ba7037406580470ba616d632d85b48c930de405846158c921852490c967076a24825bfc46708da273a5b8c5a30b3e2dc25bec27b05b20a325b9c5a30b3e2dca5bdc4e509c62de60cf8b7796da0cba5bac6250c412dce0ae84aa96e30b5c2544b6f866206845b6c6210c4a17d25b5c1b9123117ce31a85f296cb144c40647b18b46167c5b287b096d3189430c4b678b4216741bb852496cb168c2cf84910926201a3d8c7b1091a1eba5b1c93113620ed44e04b6186f20d1a5afc4910926229223dc311031211ec2644b5d84e209b408e813296b7110c21f82910551) (ReplayFast.packedGroup 6 0x17c343801d000e10e413980d70e86084c1f280950dba141c270807301fe164c21885d90cca03542b880c10a8e0f3445345078b3a168c21f843904e609b41338073035e0d6c06b860f1121017e2ce85a3012a1b74343826d04ce017c47a88fb000e23044ab81af0b4616842cf859d087e10c4136825f08ba16c40e684ff005a022c44d83370a0e0e124abc5a30b3a16ae412859d0b4610e413982670b5523062ce85a3012a1b7421c827304ce1a8446045b18b46167421f843104da097c26a84d903aa0e142d848fb80362dfc47d48f580be16742d180950dba10c4139826d04be00fc07b8793010e073401648c1904a16ae06b80790e85017e138825f11ea05ec2ce85a10b4622bc04a86dd03ca0e5407f827104da00fc460806701661abc00885cb0b5604cc2de815b00be060c3e648f5920a16742d18809122a05ac47a88c1007e16742d085a3115e025436e81e5072a03fc03380b30d5e172c0bf85ab0b7a017a2fdc5cb0ca216f22d8c89b011600b204ac8f712ae02142d1859d0b3e22c42d088af0b2602544088099012e01cc3c98743113600b4295838b0a22076c1168937138e25dc06080bf16f614dc5bf8657038216c42fd49578b4616743438b969223138427281af104923de139826d087e02e215dc5a30b3a110c21c827304e2099c17282bb00460ae4453806d01b22ebc44186af0e861e4c02180c111ed1e86011800688fb168c2ce87a108ee11f23d0c5a30b3a1e8443348f184e209b45ca48c788f2231a466c4290b96194431545ad8b5a16fa43cc53b08c614da43bc5a30b3e16743ca848d0f2521be4c4886588c2260a421c5a10b3e167426a85250a4e14041af81b7034620fe1968b6d033920ee488896f04da097c0e889dd037a00b241bc3050b4d1a0e3418006906b16842ce826d04be07340e784d506fe14923d1c27104ce059c34180368da3168c2d0859d0f451a962d1859f0b3a1a9436888b090630edc49647ef92de2774136825f0fdd11f623e87a89033117408b47a188f21e823dfc477118d1e8e398848d115e1e66288889a8e6316842cf859d1166144445046d189221f3a352c5a30b3a1a92366c97716d62582352c48d09261f32350c26d04ce06aa31dc175024105562d885c2821f16842ce88790b4621dc0aa87a308f2043c49e4155821e09c40aa826d026e16842ce88790b4621dc31d88650d0b11dc49e463b8d42099c138810f02ce1a0c21c8273001a035c01b4155821e1a842ce85a110f2167c43d85a310ee10e4139827104da099c3df848f139611dc23c88650f4604dc006863b0e62036400e8038821f1a842ce85a110f2167c43d85a310ee05543d18479021e2f1c3df410f82b6043a2f4c26d04ce06ba0aac59d0d0a168443c859f10f6168c43b85930d4a2194188847702aa1efc085810d10320a2427289d1030b16842cf843f0872140428184d906b105560c2848f042205542658b830bd11a962ce859f10f6168c43b8799001a1a94080818b062a01942dd85a90bd21b3440c810b0f7e123c10881548d9b16743cc800f0d9a1b42416c44304e609c401e803b003601ba3ccc10f0b3a110c21f827304e209b43cc86a500de006c40887310076042c4188818902309cc21c826701ad1e66087843904e6099c02e87990216035c01e47998b3a10fc139826d10321e64366c59d087209cc13380790d99043e2d0859d10f2168c43b843f087209cc1368267021e11dc23c88650f462044085881901b620b2418c0bd00f21b42408c59d0b4621dc350859f10f61efc24788e88fdf255c0e787b5837600b2087c6a10b42167443c859f10f6168c43b89cb091e1efc3da845d021e274427288188f6b1a842ce859f10f6272c34287b513a2159c4eb8b8d09b62ef23dac59d0d0a1ed4229859d0b3e1a142d0843f087209cc136826709b21fbc40c85031022036c08b8289105b1cc403c86d1001e02f2408c43f08720d623f7c59d0d0a13c446689828f6b16742d188770b3e21ec35089cb091e1efc09e87ef096a273a350c6a10ecf11545da46a18d42167c2d1859d0b4221e443d8877088610fc21c876709c621bc5da844b08ae0d5c473853108ee21941548b6713211e6605e86d08ecf1a84478471988f22742389c5a30b42167c22a8501089e12a2366c0d70e611a862cf85a302c212b2258c5ad0c7912b6258844909591a0e1388267003a059a31dc0cd029e123c01e88e88c5f04dc09145078b42167429345038a0e112c281460f80fa01ec38945e5886209cc12f80f2805b168c2d0859f0b3a164c422883f108617944168311072611dc01687b5030a123c265863b0b56183414e402d8b3a168c41f85a11086179441684770c5e167c4228bcd0b3a1684421802d0d9a079407f85e5105a0e4c2d1883f0622183c01980310e321a840c58bb90b7a16fc2d585ad0b96181431688370165183e2ce85a11086167c422860f09ca204401686cd03ca168c41f85e5105a11dc1c983110c5e09c4133816702160a743cc86130312049c2d885e68c1f16742d08843005a1b340f285a3107e1794416847707260c442c9838f8a76194c2d6860f053900b62ce85a3107e167c42287670c5e2f244ed848d106220d41c78683087e10e4139826d06b602e40398007005a23c241ac59d0b4620fc2d088430bca20b423b862f0b3e2f3c422476789c2)) (q (ReplayFast.packedGroup 6 0x10c41e78489079a13642f4c27908a5178613c8621057517661db88e28b9309e403984d916c1050e01081428423167c2ce82108b63167c2ce843908620f3c1e5847f09be156a2d5c5a30b3e16c20a1c143004a16aa2d8c455095516ae22184390b520b9c077810e8b53168c2cf8455090612aa201cb850995050e1398baf088609c421c826701b2013c2d0859d04da009409f81430626059c15d845505ca05f409988e708061d1423c86fc8aaf0a8c00a4403887210c41e58273175e1674473838b0666235a1c5c04f0b42167443084790f3d0cce06180bf0f1d0c4e221843902ba20d4173810f062617e43f743138872099c13980d9009e167c2ce848d11ae21dc3a380bf10c5050e0128431088604ec182813f028610e4133827301b209e4138826d024a0a5414c8121036e0d7c189845b02fa0a8c22983cb026e135c0ae82b911ce0ccc49889eb12e62d8c4e081fd16dd0cce027859d098212ec49689e1135a0ee443f4313888610e417282bb021a042c0c242bb84e2099c3b3816685731674385859f0b3a203c4018bbb0fd108e6061893880bf25544e981bb12d9013e2d1859d087209cc133805f009e03643a1422b8546004a108c47f0abd076e25680ee809f03f42cf859d0b4622c41f282130422224402780d50b3a168c11c86dd00f22094136826703b613840d741db8bb216a4326859d0b4608e436e85a1115e0e540f2859310f1013e0ed804f010a168c2ce843f087210c4139826d04be03cc3c980bf0182217445383cf0aae08aa108c59d0b460ae20edc04f010a168c2cf859d086209cc136825f01e61e4c0ed88a7018208e436e8087005a084449c848517521562108c59f0b3a168c458826704be151c2a685b083b7013c042859d0b4610fc139826d042216742d1848903b601ec44842b9847201ec36e4239809e021447b422b83b6084605c86dc83b716742d1825f0862013c042827301e61e4c2cf88b10d0e16844578593087e10e41ca81e50112021c44d802d06660e141e685090a42151c22981c109c213941ab882508be1a820e0c21307ca15c45e5853682ff115417440ef8d4a23a204ec025000d013e2d1859d0b3e22c42d088af04da099c488804e81370084003404f809e16a433285d90b3e16742d188b104260f942c985710a8e167c2ce85a31162084c1f280fd00be099c12f80d50406183c46c409784e209b4133825f11b5025622f828a809f16742d180fd0b4222bc2e4804f0dba0e540f280b2809f10fc139826d0172017c2ce85a10b4622bc221827304e2013c357809700e1013e2ce85a10b4622bc04e889b01de20940bf804f03c607043d4404f8b3a168c0778825013a226c30080fd0b3e16742d188b10426164c326817f04aa18a40e0827304da10fc05e805d0b3a16842d188af07161a1c2c98267002a013c0038095035e138429b404f8b3a16842d188af0716167c45883e501fa017c2c984430862013c3c98403045e10a4404830f0616043c44182bb00a20ae41518302809f168c2ce843104e6026c016822304562174404804f04710706139826d087e02f42ce85a10b4622bc1c586290b76167c45883e501fa164c0078867062610a40318403007e2ebc3c9417f8b4616741368267030e060c3d48bc10f9902762ce85a30c02167c458821301fa16844578593013a026404f8793005a076c11682550b3a168c02f85a1115e10fc139826d017a05fc3578097812e239a0bfc5a30b3a1a1c0c1817f0f9a202409d800681df17842ce85a301fa017c2d088af088609cc13880790dba070420e838b113623dc04e809f0f2600b411680ef007e01b4357859d0b46168445781c10726219c1c5889b00f21b740ef86010b3e22c410980fd00be164c46a809d013e1e4c016822d04aa061c3d4800f117d07062ce85a30b4222bc03c86dd03be167c45884e50c9a16ec07e86870b2610fc139826d0a6e14ec04180bd0172224404a8007012e1abc10881c100c9084602f85a30b3a0c3c189810f10ce09fc15d41c18b4616740c1817f0f9a04ec40440978012002c23e40958b3a16842d188af0132025c44d85110059017e2d1859d012a1b742d5805f04da099c2f481ab08ba05460ad811480bf16742d181c10f26017c04a86dd088610e4139827104da099c0d581af08ba04b408587cd118a05440168087024a05f42fc82110152000406b803502ea01ba2fcc5a10b3a2e82108c59d0b42168c457843f086224641c2879882fb16842cf835509b213fa0a8c59f0b3a168c458821103821e4c02f85a1115e025436e81e501fe164c08e8809045e05f40a845cb84aa02cc30185b38ca2172a0e0c01b0b461674343826d04be07042d981d10142001a2d9c1c100be10c4139825f039603ca0e0c02d003616742d186870382001a283c60304a907062ce85a10b4622bc218827304be0704288889b014603ca00dc27300362eba0e0c43104e6097c079808500be046c2ce85a10b4622bc04a86dd03ca0e542cf88b10b2610e4139826704be141c06b84e10e8614dc1f282130c9619342d985a90bf219940e085710446151c2d8c20310b9017e2d1859d0d0e1684457805f003a001c2d887930142028c016889b0a5614445bf89608c1f07f442e45b18b3a168c02f80950dba02142d088af03ca0e5407f85b10b52172405945b18b3e16742d188b104ce) (ReplayFast.packedGroup 6 0x1b7c02e800b0b4222cc027843910221d1c03d889306ba03dc00d41898b3a167c139826d087e02f436f85a1116605f4027418585b2007c01b4009801216742cf844304e209cc03786b3087e013c2d088b304da02f436f817d055621a20bec395062a062c080847700ca0a742e1860b0c25034e1398bae8013167c2ce85a11166013c1398443087e10e4133800908ee11e443487ab02da0aa4007800d0dbe1acc07f81e5072a0c5403285c10b8616fc318860b0c7e181c31985cd0166034c06b80f78016167c2ce826d04ce1d1c03d80791126209c13f81b5021600f2069c59f0b3a10c412f8273010a03dc3ca85930872099c46980db01d203ac3a3825501a610a2077c74700f2209a004c00902da013c2cf859d0b2609cc221843f086209c447f82a9133605f407784c9062a0c2418686b3110a21ec03682d9060503be004816d0b3e16742d088b30c7a190c31f860b0bce03bc36f800f0f56049e0f1812681df173432988b51336167c2ce85a11166164c21f843103ca0e5429c80b30a120dac04280ee82db013c2cf859d0312062c3d5800d0d6500262cf859d0b4222cc027859310d20c441c9816d0dbe23fc4cd829d0c2218c4320817d099211ec0c587ab00121aca0bec59f0b3a110c21882f3030905b60be816c830b0c1c442417d809e167c2ce8869062216844598393010a03fc0f280b30ba2182c309829c82db167c2ce843104be09cc07b879511fe243406e892a828718c42e0406183160c5403040ef870e2282005c2730872099c06b800a8037231c3d5400b80162314005859d0b3e03bc413874701fa13842d088b30d12013c2c98443087e09b412f814303ca0e540be847708f221a43d582a9001a0364359818b062a01942dc85c10b7e19bc318863f0bda19542e68537016614240428185000e006c3ca8089010e22844228b5b03aa0474442811b101e010c11784bb02d90616136826700022f0401a417d8016260a0a1c00b0b3e16742d088b3009e1b7c0a1800f0f5611e44c141438b3a167c00585a11166013c43484771305002e2ce859f0e8e03f427085a11166013c2c9800b10d20c4423b839302860ba414e825303c6079430687ab0dbe194400485bd00ca1aca0a1c04f0b3e16742d087bf1165002e0be859d0b3e03bc413874701fa13842d088b3009e164c1398443087e10e4218826d001602f415586df01b207941ca814310f620b418683e311e21eac23c89bb0a76193432786670ca2187431582cf085224ac15783af079622b20a1c59f0b3a0e3a005c59f0b3a1684459800b03c607943d5800f0dbd002e151817d09c2167c2ce85a11166013c2c9843f0862002c36f8395028611e43d5800d0d66062c18a81850a6e14241c088a106d20d8a1c7c27f00f6224a1b4c0fd07c601942e185bf0c1618fc31985cd08520da40594185809e0c540c580fd03090d8e03d887b04fe224a0a1c59f0b3a1684459800b0dbe0e54151817d01fa13840278593087e10c44dd853b00f6193c32a88930ca218c413f862b0b9e21ec059830d07c602141b183831141002e151817d01fa13842cf859d0b4222cc02785930016003c35987ab03160c5423c89bb1336050c29a81858c9e19442de80648287167c2ce843f086214241b28381114103be2cf859d0e8e03bc27085a11166013c2c981a303be061428180790dbe0ba4434827f0e26050a174c31108ee0e4c1c7414381de0614139826d087e02f42cf85a10a0609fc005800f10321e8c01e814281df167c2ce86890b4209cc21f826d04be112c22e84550b56172417487cf0d0601cc19b80b90a4a1b7c0e880ee85d3117422d82730872099c23e80d705d111f62cf859d0b4222cc221843f04e209b409b82ad08fa24f2174c2e908ba053c22a845b088610e42ec82e3003e00d42cf859d0b4222cc02785df0bc31a1443445df88ba167c2ce85a11166013c00687ab08f224f22ecc14f0b3e16742d088b3009e21ec416803d0922272c23b847910d200343d542e988b6180417481428b93099c136845d0b3e16840d585028b57116c2cf859d0b4222cc0278443087e10e41ac8893130611dc23c88690f560ab400786df0b3e1674139843904ce16a603d80d70e8d03be0778844869305d402d433386f202aa189c27905460a22174c44308720b9417484810b5505f622d817c81df167c2ce873101de228214cc4d510860d2427f41db8c62177a0bfc4d508a50506151801681df022c48c40d984ce097c06c820301b209e426b814109ae09e40778143821e168c2cf81da8283110c21c80ef0b520b9c174848908b6114a077c6010282114a06cc43904ce09cc06c81430b3a17840bf80ef089e13540a6829906260aee15d87410e56031437c429984f210c4139825f01e62ebc02982990146001a189c93708c624aa15dc3330ef2030442c413d9262130449540ef8872110c2e4848309120b9c08780ef0872110c2e4848909060b9c08785a10b3e112428085e102fe099c0a18279009e1674138813d02ce042c003812105760c4c41a8075005a17e405187ef0da2123446b89f10bb222b22e4c14304f2052c3008452857718042218439086209cc12f85c901e605f4172831305751806138826708ba11540b345e18b3e167426b84870ab505fe0a18443087210c41e783cd091213640a585e10c02116c0bf46018872))) (q (q (ReplayFast.packedGroup 6 0x199e47188e104e91996493892504e904d615181348cbf0e04055465d874602e20ccc19909a5196633685848ca707bc09a465186460a6a327c317060919362318b44851715842ad8241051508662b18559043215fa325c21f0afd19160de81a083af0a8c14b41d383ae09640e943bd877a0f0c22346438ac215fc12b85908c7f11c431ec46315fd18e622d82888c6b0d54146463389be0d1a318cb8f065d0cb61a5832c8c170ed4305462d971e0ad2315c2a31745157e14f82948abb157c227855c822304b408846298a6213aa313c1e903a1069e0d3812b103118960d2819c8c43117c08c461d8aa6114a30cc1290241184e16f828c8c230d7c307c2eb0b4d18361da8295052e0bac1af860b856a2e3c2c446098696069441f46078b5e19d2302c45f051917f626b86208b130ed4198453b8962180211cc3a90471078e13b81e28383165c0e041818b3606020b6c59702d914e62cc853a81fb166429c40d581fa03522c3c5950b0d16162ca85888adf16542c245378b3214da080c5970add019608080648997166c26540b381fe02ca2b8c5970ae115d62cb85748adb165c2b645738b2e15ca263c59b098d17ae30585ea8bef17f42fb45d78c4a175a2eac6350ba9180e32c8644885318cc21446018c5a10a22ffc62b085117e631484288bdb189c21442558c0e09522f3c60504a9018e080806285171674145429b82120a6a0dac1090369002e083800a803709ec00d4061820201822f1c59b0c71178613b8ba6835b07bc0d64071821201c2035c10900d501a6084806880df0424037428984ee0a22036c10900d90b0e13d82c281e7040c07944d18b461342267c5a3099d13362d184cc850f09dc143428d84ee0a321a1c27d06850cfe13e833e850b09dc142429784f20a5a14ac27905290d1613e8344868f09f41a342bf84f60afa163c27b058d02f608380bc816f041c05b40b9820e02e2160c27b05810b1613d82c4890312045b8457f8b3e15fa2a2c5a10a8916462ce85908a8716842a145418b42150229fc5a10a7d03d608180f48b1f16742c7458d8b3a16322bec59f0af915ee2cf857a8af3167c2bc45ab803a16aa04fc107013d177e0128b888bb319442f145d184aa10a45cd86088b9f17fc12a45c984aa182c30445c380ce01522e0c2d902cd16fe2df899f08c2266a1a4c021069103be01080ee8b7f11ac23289ce8b6f154432f86188b57120c0b0814a8b5305d40924363939e118c4f3433986720da42cf859d06c515364b981bb13cd14d62c1804e8a2317f42db438f871e258a277c4e30fe9139e31a865c8993279c4b981bd122912fe25f89a7124d12fe1db83b3124511f62d0859d009e22ac23c87a686d70dac1b4847c89770edc42c447d8b3e00b41b5854b107111ee2d1859f009e22942a58852881704e425543e387720ad21c9c95b12e606e448a438f92f206e448e41bf837e241436681bd129106fe36681bb037e241a139c5a10b3a09cc1c7850f0a1a1f721c7c59d0b4209cc01685110ff5017e136825f039e017c016436b8b3e00b4414854910550da62a7854d00110d8e19c887f0a9621f219cc59f0b3a2124426854910950c7e3d784b70f590c4625b87fc861b1edc2a587ca847308e4184c4bf0976013a11cc5a3057212dc3f387090a9e08e2022c043008a1d4a174c87310e2123c3de42cf821e168c2cf886b096e1eec247886c853b13bc27c84528537065c036428b88161642139c7e116ca1fda129c31f07d2111a117c59b099106d6193806c8303060426341898b3e07cc27a854081b7041406d416d842615ca04fc09f03d6002a07bc42b085e0b9a06bc399081e0c64223401b803e0b02005c39d017100262cf859d10221d1c004800b0b3e167421f843904da099c1ae8893010603da004c59f0b3a1684459804f04e6110c21f843904ce035c0048893003611dc23c88690f560aac00785a90dbd006e2ce859f0012224c2d088b3001606244e840098012002c4e8859f0b3a09b4133801a801306d406b8009007e002c2cf859d0b4222cc344804f088610fc21c847708f221a43d582ab04fe00340b6887b000e1acc186810100c6170c305863306b60cdc19c88a1115a0f5c5d841e3850e0a2c22b82e681af013c2cf859d0b4222cc06b886908ee1a2449e81b508be001c027859f0b3a1684459886908ee0024344826d04ce097c0f18b7f040625542438175052e114c09280a51751078e49581b512da00242cf859d10c607f44eb8b7f090e2554077c1750299035e151800b0b3e1674139843f087209b413380bd01ae06bc07786de836b0084004401b835e25b40d288268013078c00d80090016167c2ce85a11166013c21f843904e209b413381b5127a209c23c87ab026e0a8c007835d0dbe01f444941e38036167c2ce85a11166178402741d5890611645b9401b8012002c2cf859d0b4222cc344804f04e6110c138826d04ce006c359806f00da078c434847713a2075422f8289006206bc08c41e38016167c2ce85a11166013c151800d03aa1c643d5401b8036013c18a818b02020024147859f0b3a168445980650b86182c30981e310d211dc1c9829a83c7002400582a3131a07562cf859d0b4222cc005843f08720d74449818984da099c27380f7835e209a00dc01b117d017626e8b668037167c2ce818910d209cc136843f017a) (ReplayFast.packedGroup 6 0x16fa240c025029511f6012814c88f7007c16c82c28817279c02e89c0842308445c6438f80ba04d21c5c46113b10b26164831313250da6284858686c7136c1c24335888610c40ba830485cb04b400b42b786be0cc211cc5490a9601642d0859f0d5e067c4ed81a309aa14020eac2b713ad0606096811480b301640c08457176a0b8447341819306016611c80590b4616842cf859d088610e4158848303aa0da40c0838b0b560d8c17284a90896149c5ae833486c70e2c241823905620da40c081d506c60cd619a894686c707542df823900b2110c218827104da04cc09b817505460d8a1c5c48304720ac41b4818104ce18da1b4c5bf00ba10e421883ca86c70c1414a433988aa114a19ac33507160da423e43358b4616842cf833506d2152442d885f08f21e7219ac59f08f60c4423c87a50a961e6a188c5a10b3e22a42a5885484731204437421189b604d20c0c0590b46167c2ce85590422112c20540d981b2278a06dc93f08c224f202cc0db00b2120443241618b42167c18840db830201660b088ed0b46167c2df827900b2120c2298457088610e40b082e5095a167421882670d560d8c09f802101b6156c2d8830504720ce419a4363829a0494221843104ce097c1b18305040609e42cf859d087210c4136825f0ab20f2c02e81d100e6026a1b1c2790b3e167421c843104da099c12f85a7000e029410181d10ab201741e541618906058400e814886af0284079433588c2275a195c00d00dd0ae65e185f8856f11844f542b188c611844f3427384e619cc4e7427388c2119c4ad4135826a0d8a02fc521014d016602c805f037712f425a804e81b311844e8405f8896167c2d1844f095203642df82d700be048409284ab0b4209b412f81bb09aa074413982a304fe23c4281427384f2110c2188295052e0c14052809a8377112c2cf85a3089e12a406c82e10b7e0b5c21f843903760a5c139833506b509ce221843903c506ee06c85bf00be0484138826d0546075409b413588d211844e940d98b7e017c092812100b2168c2cf844b089e12ac25485a1087e10e406c8135131a09cc4c885830376264c40584df06ae06b43f884e90fa909ce4c6859f087e10e402e84db0a4225fc1ab899312ca169c15c82b70d6615243fc832b0fe506ee09a898d0a62260a09ac4d709aa264c2c1899081b316fc02f81210b46167c225844f095616842ce8009101a04d44c6816101b104d627084e5035a1f5a02fc44b0b3e168c22784a90b7e16842ce843f087206ec004880d04e6017c02e84d5071e16fc2ce843908620b5c1e48803177e16842ce880d009e09c4136813480bf16842ce81bb101a013c2df827104da017c4c8813513a5017e2d0859d0376203402785bf04e209b4158805f026b11e423b8797026a1faa1c7c98d06ae13ba158c94b04da097c0e787b512c906ee0dd827389b60164236846912c106ee02c85bf04da097c0dd81cf00ba09cc158846d12950ae64bf8439086225ec1e483b30d650ac6225859f0b46113c25484390862099c12f82d70792080c25f87e50a962002139c46d12c506ee02c85bf0b4616842cf82b104e60dfc1bc81bb0fc21f7c3f184b7071e1f6c14886d10fb109ce2df85a10b3a09cc295829713220a8c46741bb80b2112c2cf85a3089e12a42df843908620dfc1bc82b90376160c1c7899105ae26d41e483b3100106ee4b189f1037625e21c7c0590896167c2d1844f095210e421885830a92264416b83c909661ff2158c0590896167c2d1844f095216fc2d0859d087210c4158805d09aa14ac36e86fd071e12cc40388050a921b7c3fe896505ae0f2237ec975122e06e44af46df8a921abc48481b912a11b762d185a10b3e1f843ef87e3096e1f6c14887d908ee275c4dd89d112da152435742b18b4606fc15846d188ee275a366c1af022d1aae230867388da255231bc25f04050c463f887f309ca1f4215cc9c70b06272211cc5a3061208e418882b88a9b0e1441b439384060532158c4b30fbd016602c89b1030312044c440598b7e01640db812512b606dc2d0859d0a9a0e4c1bf852a80b30abc2df848b0b46168421c843106c6142402e84db09aa27044f583c912e6278c1d986b300b20ac411881810a961abc5b788a308020c54339858a830308c428485a30b3e20e44528521062a225c0c084010c6e196c2c542b18b42167400488ab09ca138c5bb819c80b316fc1b1805d1382136c4f583b308720abc21883c90b46167c225844f095612a42ce844300b21aac366802c80b316fc225859f0b46113c25484ab055e0d8c02e89c109b627ac1d986d112e613544f1843908620f2416485a10a961abc0d086a70bea259c5b4805905d60ac2368c43900ba10c426d83c90b3e110c35488390d9b2f14018852103ae0b92359c5a10b3e167440187ff10021abe2a58b7a814f09b412f81d080b316fc2d1859f0896113c25584a9052a169c3578125024201640068bc480b310c412f8059014e03ca18fc5a30b3a0c7a357cb7f12b519ce0c084b10ce51a960968120897312dc3f6431f89720c7c3d944b98612168c2ce87c109721f0a240c45709010e760f68542868310d421683a3073a0d02350c24301e9003e00781f501791a2611e81d08d0f243448582748d0b15c4341cbc3174919be10f81ae8cdb086c0c682748c97158c2ad83eb0c95)) (q (ReplayFast.packedGroup 6 0x4940918139065600d202ec97708d225ca026c26d04ce06bc21f843900e60d6c0268969129225d419a834b02c206ec4b9404d887201cc21883cb000212f4174844300960cd40758305029202840ad8055128a00c4285810e809710fc21c835b0b3e25444af891f076a0d2c5bd888a805300a42df826d04be2dfc0df89050b4e07040e880ea805b036c2df8279171a135c26d80ff087e10e4218826d04ce0f2c5cf835b035e00b402589c708d22d8a025c26d04ce06bc25e85a1076a248449a834b034a2072016c5a111121cf40418820805316fc13c85a10b3e0214014804b009a00b40be889c805b013402582e9005a00a404285bf04f2168c2d0848d02fa2262026c02d053216fc06d80f280970ba401684ad0096144c2848029010a16842cf826d04be013424681d110810136174802d095a012c2898509005202142d185a104da097c0e8883c80970d7c14c85bf00960d84026805d017627c2026c9c90382271a025c29906be04f42df85a705d200b42568401097a0b3416580290b42167c2c98443086216bc30086750b5a161c126823304620c1401f806300961234405804d0d61012e2d185a10f22012c356413d9176070445c402d81aa04f405d802d06be07044e0836713cd07062d0859d173902ee2df827901fd00b606a80850b7e09e40be813d116e07040428059088610e401682e30bca00a417482990b7e168c2d0859f0b3a164c21f826d052e22643c3889f113a0a8c13f84c3080a08cc05d88870b0a1b541ee83910c0d07064e7813d887203540148085097a0ba42d08431038213040df813d09520f2c4dd81db076a22520edc2e90b7e110c21c8059005a0b8c0e0813d010a10fc13680d5098206fc14b82a30176179401484bd0b4210c41e589bb076a1b5c044878a8383110c21c8059005a0b8c06a80850bca00a42d185a10f2206fc01480850b7e168c2d0843f04da0a5c44c82a3011202ec36d41bf8b7e09e40bec0db087e10c407f83631719035614c81d4805b0a6417480290b46168443a80d5005a275a06ac029010a16fc13c80db0b4210fc218826d04be03fc5c684db03a20e1441785a701d606fa015c1b706be1822014c029053216fc13c80d500ba00ac07fc0db01db137c5c640d58b7e09e406d80ed01aa03ee26d8b8c81ab03b406a80850532272414c84bd12720ed407d82b70b7e16842ce826704be169c292852b089e0cd41c940fb8b7e12f414c80db0c3e185415980f385922342076c08504da097c0e885bf010a10c421f83850b4e03ac2df8085086210fc1c285a705d612f45bf891f12a20e3c4b040eb866a0492074c72f0efa02fc42340d5810a007406a85bf04f2036c221843f08622e3401084df09b6153206ac29911e5029e370874d01861d2a027c3090f62168c18484b8805f0d2c40f402d898227aa015c50b13e100a6042843104be23dc0798059088610e4174810f05ce013c004848f053216742c981c1005600a436286bb0d8e03ec10983e501aa00c42ee81db170e1a342d6866903160c54030857101d203ac12a85330bf100a601581c100b2110c21c82e9021e0b9c171804f0012123c14c859d0b2603fc0f28395005200b407480eb005e029c10983e501aa076c5c38255098a17e2053c70500621a52017c0eb072a03fc221843900b20ba408782e30012013c2ce859303160c540be802f00bf18042d68064805f0f941ee872d04fe1cda016c74f0df200c410983e50d3603540be81db0ef619a413f857109c61e0a014c02b03820164221843905d2043c173804f0012123c2ce80290e9e1be4018821307ca1a6c06a80610b5a1772014c39503ca03fc221843900b20ba408782e7009e00240428593010e02240168029006200bc0c5831500c216f42d68b9900be14e4231853680bf15ac2b485e701da1802017c39503ca013c004859d0d2a084c1f280d5014e176c2848b9908ea03f2014c44308720164174810f05ce013c004848f053216fc13c859d087e1c143e3821307ca03542ee81db0b5a19a403085710d3a138427180290f8a001c19b835a8057110c21c805905d2043c17182e7009e002424780850b7e036c2d0859f0b3a00ac019802f0e9e1b1c34e8087011205f401687c70f72017c148827f09fe1f0c02b87c50086138c48141c18872099c5cf84a9001210e421883cb07920704271838b097a110c21c805905d2043c17185bf0b3a18341da827f11190f2625e80850b7e10fc2188509070a169c175838b071f0d9c30541c1887210c41e58009053212f42ce81c1076a0e2a0e0c7410db207941ca81c087170ba402789bb09822702174c0590715043e256810e829f168c2cf814f0f7a1f2c24687c8829f053c2d1859f16be0ba2158c4c10a690a662df838f097a151c21c843107920ac44dd83b3026a01644e5859f04da099c4b6829913a206bc2b381a510450ac602c846113b2118421c854708620f242ad89c1056214042b389e3053225ca280c5a30b42167c280429981b616842cf82988ab712f41d989c087170e2c4e5452b8b421674136825f039a14aa298c37f039d148642b80bf0e7d140e1bc83468a0322a423a88a485d3168c2cf82e8897b12f44d840db81b6117c4c180db08be11844c444ef80420522274cb990bfd12fe02c8073107512f623089aa896b009416244ad809e123400444a9871e) (q (ReplayFast.packedGroup 6 0x40c08281070d8602fc35c430d8b3207941ca84e901f9066621d82650a8e15f40848103020a111415d84bb09721a8c25e83890306062c186819910a50e260828723087609942a3857d10ae0f9410981030ee21014119859501f2111413783890b9219dc2c58509098613162698852898703e408386cf02121a8c220826b062a17441ca854310a90e260818771080a08cc08386cf02121a8c2ca844104d603e40ec81e503ba20a442a8815097e214c18a854308fa142428e884f0b1621441c48606897f111413784d2897b040c08282bb087609942a3857d097612e4222826f09a612cc42944bb820604142a7854b005d12e608181050a92016602c8776895f10cc2228021004a0c1223dc01d006d013e16c847b058a0dac0278288865b0d9419644ad83fa0ee41f185830b6d12ae0008485078e043c19f83ef09530e14026449388ca11ac575449188da11cc2338b44867b110c19e4481874602f214cc489053111f60f984f70a89111e0cb807088870a5c18c85a6887f086c0d5408f81ba023a21cc4db08fe158a0bbc47f09ae15dc2b0417182ee05c402542c185b20b02218c485043104d618b84df0176137c3198135068910961bb85a6812b09dc04a441384d6040c12e8107015214c4055408b8206041c35f808b0efd102e239895c8793159c27643bd88e6253a02bc10902060bec02b43a1933a11b44a643338206041c0398332873b084c2b8439986f6073a1c9c1ef03ce048a00bc011002e0c9c14d422f83160c54117438f83ca0e5405985fb00c50e2e0f28536870b0e7c1cb829682cb10ac21b830482c7058c0b2804a86d7008c17d82c286cf09e4148805d05120fbc04a4363838e049218dc31b09990d8622f8116869306d4172c1eb024506d600881b505c90cf615682968673091c20c80f4805b04440f3802c866b052c0a6815902ae0b360b9804a81a7056c0a4814b01a60b32195c3a507420252192c24504cd0c862ae856309ae15fa16fc45f004a12241658119022a052c10a82de863f0094244830986120a62188c407009a0e641cb809480bb01742078095072e0132184c45f0c0a0b14144839f08120f9c18c804c85d3122414c85df05cf0a542d38083880e020a171c15d08b212ba166c15b02a20b24166811885c30ae42b842cf8296052408a81190596085416742cd842a0b3216fc48903aa0524167c237059b063c02542cb823207bc08a42c982b605440f78118856304b415842b787de0132158c1150436045a0bec459090605641318119043e05f214cc025058509d60ac8647043a0462139c5270a5a0e6c2a24271882a163a136c2d70b81099e20a8590825f04bc08f41f783ee03ba12fc3c70c65020e1cc808284a707b41ce85450a2e0ce20efc12103be053211cc2d505420132108c025091211f40fbc12103bf052411a81e90381076e0a681c10291075624484808383065410b804a837f0424083812d002106ee0848103036705d402a41b18212040c08386d30d16010c36041938636064c268417d895e0586255832109a1053e19284cc827f104c078413d88920a8c1898ba3052e0a5416f8317026b0e5c207804c821f0f1c162406b80e201ac0c884ee81ff07b42a240f38736150a075c41f084610942a582290d09036e0fb854481b3077c272853681af0dfc2d340d585c20a22069c01d029208dc0a540bb87d20fbc1a240a5807600dc0cb806e812716d42e280470c22024a051c1c502450026004866c812f00241de40838012094a02ec00901ad013e00488dc809b0024223404b801209d2014c1b304c206c2004c00901b600a413d8210801309cc0148025009e113c133825f072600a4012827b0012001a017c5210f19002609a804d009e135400481d50ace0362004c009009e135406c4009809e13540048329009a168c2cf843f087209b413381af06b600bc4b9834b111e13044b6402f834a10fc21c832906b6167c017400982ea01342df804f0012142426a84dd0816270c0ea896904e209b4133825f040619940fe804a80b303043944009809e07542cf826d04ce097c00489c709b206bc4f78977040624dc2b381a503fa205a004c0d303aa167c136825f001224044e0807300b2245426481d11262159c06e87648013075415885830012159c4dd8059809e0754136826704be136419e807312ea245c0e88203037a0daa026c029004a013c0ea827b00b22764003804d137a13744ee8583097d0136133825f040601644b789d900ba020c19786230bee0ca40ea80db00b2167c21c8431125a0f3402681fd0622215c2c1823913b9020e02c896f0652013c0ea859f087210c449683cd009a07f418888570b06138c4ee84d513b501760ea8059106101360ea8059125a07f4026404f805209ec06d8b8a809b016449681d50b3a10e421889bd079a12ea025c5670012168c2cf84b310b500b6096812280530354174802d021e00a42df82790b46167c2ce8443087210c407f800700420f2c2ae813f028a053c5b18305009e0c7c167849309222202016c0290b7e09e402c844308722e5c1734029805200b402c844308720b9c2df827901b610fc0398b8d09ae0d6c1468096805b00042df8279097a036c2cf859d088610e4218827104ce00b4014807307962dfc5cf8b8d090e157426d84d703f2013414a85a7014a028c02e804b0692) (ReplayFast.packedGroup 6 0x13341ca80f90206041406c86e507b6049c11182bb07fa16bc32081090d2e1dcc11284b3045d089608180d900ca038c26684750ee5088e03284c901c61334081810501b21b941ed843301f21114137825d0446134c2c887730a1211d4186422380ca040c06c84c907f20ec41d783fb0ede1dac08181050dca19fc2198265087609742c8858f0a3e0824242856108a615fc27d8212841310cc222830106ee2692071c1270206036403281050412088c07183f907fa1dbc09982ba824f040c06c844504de166c09342238206036408286e500ca132422083910eda11f4109c0790ead082608181090d2e111413781e1862a049a071c0650206041406c86e507b603e42d7866901c5049e269877281c70194081810501b21b941ed84c90332110413580e309c21512071c103020a1b94132843b073a1ddc2bf84f300f61db206cc06509920414132843b0182038c2bf80d9099a039e27984f50e4201f438640d9820a019406084bf0e4a0ffc08180d9057616540848691062a10ec13280e30afe13842be8321090a13240f2839508ea03e44d48539075613a2071c10500ca030425f872501b2066406fc55d13be27a426089d481b3041403280c1088a09bc06c84d30e49036603280c10866041412e85910b1e142426d80df099a038c1ec87290aaa0362071c06509920e540f28109020a030434883150b360ffc07c8265087616bc32a853709c215fc27740df84ba041406084c904d6040c132826f020e06b40998715015e021c487891309821a1a06cc1050cf6099421d83d907aa1ca4390829d0afd0196032844504de131408380650d9e036442a839503ca049c082872302121a8c081877101f2062c18a80df019e018206fc1070d9e042435181030ee2034607180df071d01860308315031603442e840618316039c07282550286018206cc12700ca041c367810502121a8c08187710332110410480d903c207640ee879b1052205425f81ad10a60aec18a840501b6041c36781050e46040c3b880f909c213dc27a884f0a420f7c1c882e0824f0194222826f0b36131206cc065041a082406c81070d9e041439181030ee20664220826b01f22e945e1807b109e049c2a2420d82061dc40828233045a0aec0d6882884130414032872302061dc4132843b041a084c40a851b0a41061e03d884e824f1384279852107ca15c206cc1090d46062c25f885280cb0664084810301f204141c480d9017e082434c8065083a108c20f8391071a0e543c087850f16049c09982bb030e088c2e4818b0a55088e220810303c207743a4875d09ee036a0c3c44104d6040c33b866b0b0e14242a084e109e613f2099c43304ba14642c841278206041411182290ec606b415d40658206036405f81090d3208241c480f9020a04cc3a48187044a0aec25f87890b360c5412582230ec606b43c5847900ca16f42ec8126849707840c3825502860192112c38903c2042408180bf0d32061c10480f9088a09bc2ca822904aa050c03283150a0104ce08180d9017e042434c8389033203e40828265087614c4099824b03b207940ee87630f161d7425f8789062a06b415d82250a1214743c284010b0e19d42d784bd0a3713d42bf4225888209ac2a141ad8866097428d85908267036405f81030d0204140d68225044608a43a98763057604cc247c43304ba123a099c11d04d6099421d826f0afa15fc2aa8132891f16442c784db09dd06b606c80bf0212040c34c844504de06b40c58500835b036405f8531020608240cc844101f21724335848f0eba06b43c580db09c213d425e84fd8ae21e320d6c0d9017e040c247875d071203e42988209097e1e242e4866b04ca10ec0d6857f09fa01ec3c0448f81b201e41c441ad81b2082405f81990206041425e878d02da15c4272848f09c21d740d680a68a63040c2cd852b897e1e22280c4d30f1103661c4810504ca10ec06c873f0afe140428bc4f509e61c4403e87348a0310ec132810501b21cfc2be857f09ae040c37882270cfa0e24222826f0e7a134c39d85010aaa145c102871109f6114a28bc10502121a4c0c5839503ca166427080f90b92195c23a8538826717f40994501820a036439f843b04ca15f42bf84d7090e158a07ec50b0b0d036608181050de2089c1c4820b0a021cf42b281e5072a03642ae8597020a0424349843301f21114137825d09a61cec0c585c90cae145c07e85090b21145e082826f088a134c23a873a81b3165c08281090d26040c3788199086603e4222826f04ba277c06c858d0576101428b84d30e76062c26086588a2f040c08286f1080a165c084869301f212fc39d818b062a17242e886570ad214e206cc5090332277c2cb810502121a4c07c844504de134c4ea873b031611e424785c90df61c0432b853701b213840d687108a03082c2cb856502060414378822702121a4c1c48199088209ac07c844504de14042ae82bb13be134c2a1854513aa1cec28484e10982062c2b786710cee2f0c2e4857103ba0f74388851389ee1cd2280c43304ba16442b28103020a1bc41c48199020e145428d85190e2e02bc043891b09df121c2b04199886609742a3858f0331138e08481030d2e062c3b944cd820604143ba80c10e4d0166081810500b113260818105020e1adc06086bc89871cf405f878a897b02fc1f2878c8713))))) (q (q (q (ReplayFast.packedGroup 6 0x151c2bd84b881c700bc08181050dca0f6c030807d09920e542cc80e30206042434b844504de0394268877281cb03e402fc31500bd038e081867f00fa00bc032843304ba0ec41d783fb07f21dac3b785910b1e082428f847f03121582070c4d109c50186017807d00c2030408180c30eea041c35e80e100f61db427b821281c301f401780610186040c060838d0ee90186017807d088209ac03080e30a89033e1bf829680c3040c08284cd018a1bd2017c061005e01f4082872302121a4c0c5822d0495010606e80e5119a02ca017c103020a018437881070d72042434987230cfa01f4032802f01c200fc06e80430e6606b4074824f040a1c440678223072a02cc032810500c219f401780e1007e040c37881090d26010438380430e6606b439180e9040a1c44067822300fa081c380849f04960aec08080e503c2089c24585c70b9a196c2588187099611e411740e98206041403e806500c219f401780e1007e1bc4084869300861ccc0d682bb0b2a040407280dd0e46089c08386b9088209ac07c81d9044603a42e785070cb616cc2c380b30a120e442a084f30e6907661ca81e50b9506b6219844504ba163c1828189826611fc25782c4830f0414137825d0b0e143c1294101820a018408186f100fa00bc3918227020e1ae407c826508760402070c02f020a0184391807d02061bc411381070d7203e4132843b01c204062a381fb0af6138406c82bb0b2a099c111839503ca141c5cc838b08c614e2070c02f03c20414030872302061bc411381090d260194220826b01f2018c0a180e10202088c2a080e9031205dc38888bd040a0952080c1050212018434981e102061bc408386b904d609741c78085010e074438b40e1820a0424030869303c2018c2dc865b02861c8c08186f1044e041c35c807d0a120404111838f010e022407087170e72161c29182ba820300bc08280610e46040c37882270cfa019407c80e90202095410382050e021c4424c84a5019e14542294101820a0184391867d00fa0194081859b0b2a22f412582bb08fe154c24d845281d3041c08280610d7207640ee87170e2206b4067402f83c20414030872300fa040c378822702121a4c106841b030e123c15d80e900c616e4017865b06d100be0c3810500c21c8c017820b0b2e040c3788227020e1ae4032848b088209ac07c85bb02862f0c12a810103ca13842a0822281d3123c2ae8103020a01f4106818700c200bc1ee873507c203a437881090d2601942208433088a10ec01f80dd0086246c3998307060a0ccc16b835884a72eb438b420d805e08340c3c54708660974081810500fa00bc03081870e45083608280610e46082c2cb81e102061bc411381070d7201f4032848b088209ac07c85730cc619a4335865b0b9207640f281dd0e2e088c38881ad057610142c385af0a120e44289854083c30414030872302061bc411381070d720424349867d00fa0194245844101f2109c210830f062a03a412584a1092a1274017870303c215cc33585c903b2079438b82530445078603e84330206041412e8547030f152c2c782ba80c301f403080770711034626d8560819f019422082650876062427a84390af5018608386cf03c2088c1ca8599030e033c08486a302061dc403e80f9045a214c0c5831501a201820f0c44104d6151403e820d030e0c8406781090d46041c36781030ee2019424580f9020a05dc06c82bb0b2a08b4429818b00c2172420f83910cd6213c2ba84f310ad061e08386cf03ca0774111881503c213dc0c341e1820e1b3c0f2822303b2078422080fe873b137c229438d888209ac2a2432189c2041c367832100f22052190c26b04ca06ba067c0cf00f90ae62ba830f05710c360c5831508050b8624e84b881cf0c5429d85e281c701f407184c900ca05dc270848b0206041406c82bb01ce040c08286e504660ffc220826b00b212e41ec82e10ad9038e032817709c201f4245844104d6040c08280c3018a036415d854f07fa08a407186f704160404170c6630cb6161c284854281c7040c08381050d6a13cc27a80e284cf040c082807d00ca05dc06c82bb0712145c25d424b8206041439d80bf0f1108be08181050df602fc3a4422d888a09bc268422380fa088c42a402f80fa040c082802e844b11041358265087601ec03c81af06b6204a111c103020a130a0f0c07d02060414414875f01821c520ccc01f058904ce23f84a30c39049e2b0855d09b6099a075c75d0d3e01043e940df89ba0ddc1a340d9886609742c7406580ca01f64948461125d0196082806501b2031408180c3097e1bcc0cc8265087601f42bf80df087609942bf848e80fb049c082806501b20314084810301861a3c25f86f3062a062c2cd81070d6a066407c84e100fa1bdc1ec820b0ae219a42d78391071a0e5437686ef0dea13dc09986e305760774075407d820a019406c80c50206030c33c8265087615f426b807d09f62e3203ec43b04ca15f403280d9018a030c03e8487064101f608281030dc610ec132857d0cf2041c35a8555053a01f4376412780ca036406281050206030c33c81070d6a10cc132843b04ba0fe41fe83b1075e0fec37782bb0dd616442c7851f0412121422985610afe13e427d80e38dda01f437140d98212040c222826f01b21a5c0f0844504de134c03284c901c6) (ReplayFast.packedGroup 6 0x17d2112c12503d20482111c45f166908860e28124843b11240fbc17503ee16a210dc175007904de090812503d204da109c46b08ca2cca108cb1508c22c5a01ccad708ae2ba201bc1cb024500ce01c8037044200ca02cc5f70cc1005602c8014841f10ac21b8300816b02d4008420d965a1184597420b964a08262308b26840f118455442058926066656f846115c100ce5cf803307da066205ac0b501720e9c00a4035806a00e41fb8b9e82db012c5d58441070505560b6815483f70de414b416d88e205b20f2c1f30a8907860828109006900ee10e821b0076098c10e821b00de00d20efc3b30791077630782b4807700ec1918034836708d40d941d984ae098c13081d10c5d06d622581b483770a9414b41b586da0e141a141b3846e04920d6c42b085a0d720c9c19308d2118c543419395161184548418b848a163a0c4c3410171061e54784611511060e1da82b282ab0554538417787ce0fbc162416d88ce2a2a0aac46314dd054e2268006826b0f1c0618135058d050e1f3804c826705a40a64127834215440db85810a59043e1e6802e820307f41db8b7881fb0b9c163404f825a06d200fc01f009d03e6096834881d3117c1b340e784ee0c4202ec27700b9039614f823881c7077c0924043862e010a070c173024101ae223806a81b7084409240d982de186206ac45b0c6903460398502818b007c16040c3890a043a059c0210375029e01081b280fb122425a40578046015a03dc3a501b501e613b832a80cb115c06a400f874e003a031c45f0511018613d8b8a80bf048c092812b02520b3202cc1f50171010e21b843d06320a24143845b06b501061e9842b07a100f60e58124805f10cc081810504ba019403e8059057600bc2c7859108fe0342017c103020a01f402c82bb005e010406280c300ca017c02183b1021219e406c847f0aa604cc22984a5007a075446f405f8a8e0362021c103020a01f402c82bb00c200bc02080c3020e031435a839502121a3c2cc8065091610cc07c825d00be092403180430dee15cc33485af061e0c5418586e90de61bac24a81270b1d010e03280610b3201f40178041018603140818107020a1ad41ca805f0492016415d8063008617ac1268679091610cc12e815300f2029a031c103020a19e4132843b07b20f5c1ea86f70dd21bb424b8133053a15ea02fc103020a01f402c82bb00c200bc02080c3020e031435a83950cf21664032843304ba017c03180a7040e010c1ec83d70dee1ba4099858e808719ac245810301f20414214857300861bda031c1050212040c34780f900c610a418783150dd2128437940638206041403d405f80c201f401780410186040c0838105018a1ad40f281090d1e166403280f900c6029c02f807b87b20f5c37b84a70dd1017e03e8105020600bc02080c501f201842cc80c302121a3c08386b503ca018c0538059057619e4032843304ba017c37b80798932129430e858e80c7081c0c185c880bf018403e802f0082030c0818107020a031435a81e5072a0424347859900ca122c07c820b0ae61724334818b030616bc37980a7061e1284374405980c201f401780410186040c0838105018a1ad40f2839502121a3c2cc8065091603e42a783fd0452016437b83d9041615cc334866b0b5e1724187831503061ba437984a1014d01660208229005e0ff42a7806100fa030c0818107020a031435a81e502121a3c2cc80650916110407c844500b20f5c1ea86e90dda127425386f3014e062c103830d0b9211dc33b86e70b0a161c13f84b70a1a0aa437582910ddd0166032807d005e010406180c5008608a41fe854f00c2040c08381050d6a0e542cc80f90bda196c07e4043820a0424081868f061e0c54374849d0de501060178103020a01f4032804302ee010406080d905760ff4084869707b6138403084c9072a166407c805f061e16bc32a805880bf00bc03e80410182040c0828065008611540bb867f01b20aec1fe83db00c213241ca85990ed2017c24a80790eae01ec22984f10ed9017e08181090d2e03e43b984e300bd0166285838a8083040c082807d00ca010c0bb80d9057600bc37283ff02121a442708061099207941ca8599091603e403180b30e4a010412881830dfe128424f871d05720162020c10501f21324084869102061b941ff80b30e4a08cc020830f01c60b8438e40b383160c540204063820a01f4032804302ee00bc1ec83d707560eb402c871d136e129c0ea404380ca01f401780e507b2016407080c1020a0f5c38e83d50e420424348822d0e4a0c540c5867b00c213240f283950916040c031803f01ba010c059871f0b9a06b425882bb0966131a031c109020a1a4418a818b088210ec03181430c82178c23b835d04fe1c6a072c109020a00bc03e80e101821a44116872507fe018426483950b32019424580f908ea039a020c0410852055403140e382120414348848b01f21084187871d0942127438180590b9219ac2b940e1888a09bc070802f0206041437283db02121a5c030807d099207942cc8065091603e407182bb01ca03a4187831506161da43b9876b094212740c980a700b21d44107857304621a0a074c07d005e040c08282bb01ca0ff437283db00c213241ca859900ca122c07c8265087616bc334816d00b215ec23f856309be0892072c2650876)) (q (ReplayFast.packedGroup 6 0x4140c281bf039e029c060827700561104219826b04ca09bc12e81070456004c140807b02da0e1c19d80fb06cd01ee1368433088a0c1403d81070116021c0468088839f06841d08277172d022604486ca8183030447c41cb9186030606081a0837f0424082847a8343239423088ea821f11fc13b8b90818304240828646815305741f6407b805609ac132826f04ba244c2308686805f00bc4ac846112a500be233846d139900ae015896b08c225c2015c02f00560ccc0398103020e01ec05481cb05dd01ee015807304d6040c12e810700f602aa017c02b00e6040c08380ab06f600ba05fc3070bbd01ee1cc80a8805f11ac23789e4805700ac05f802f077a01ec087402b805e02fc0158005045a03ec087402b805600bc06080bf021e102c03dc1e5045a03ea017c0bf051e073c017828f086604240818445014e0c1a017c0bf051e073c0838103088210cc1c080af087603041ad822d036e111403d802f03f206842ef85f516ea0bcc5d182ab037e0bb418189ed126626cc1b2858886070cb44a142ed937211844df407b817e0a3c0838103088210cc1c080af0606043c1168001036e073c060843b07520f2c24282c3065e07e4120814b023a0bb403d893a865f042408281a1066217d40c28b75065e25f2198c26b04ca09bc12e81a10bea2dd4333832f86620cbc1b2834b13d903061d082770181073e220843304d6040c12e81070702073c05742f388de263a05fc0bf05e60014087839d074326042308986860711042198103020e197a179c2f3088210cc0818107015202ac1c081cb07410bce05f8413001e0bcc4c7846313010bce13c80c1873a043a015c103020e02a401580aa817f099413581af087611041ad82f3020a041c05f8933034a0d2c38780770d9102fe1798109020a02fc0d289410c8e23ba05fc26504d606bc21d844106b6042408380bf0696262c4d0822b119502fe08181050e1e1d6c06080bf16f10bce4cb8303001e0bca1cec45b0739043e219810e86070fbc4a741b186ee183a043c433088a0c0c081826d036220cc043877e85e7271423189b885df268c231899884db0bbc4ca826d13390bbe17782f3135d0fbe23389b885db09ac13286cc8117040c045876084db0bb417888fc83cb11042198103020e09e4002827d015202ac0e5838080f70994137826c80f301e403d81e506c1002e0fa800a84870fbc1ad419787e60494121804a8033117c098819700310fce091818f024901c60cd8070872f0e5c1f8804c815b08fc05680f086b30d6431c835a87db116408a43e588be04520c8c19102910f8600e815b028d065e0cb811482030d2c08043df94c229e41dc8a8487bb0094244833485c7120c17143cd8bc20f320a6c167090605321edc3e7072e101c02642b797460a241cb82b687b30b6414442e785ce097a079c01d01e50c5613d8314826b121409a40f984d203e20edc02103b50b3e22c82ce81db09f4076424d88ca0932077c5a90c7603bc0ed82350c4d027613d809c83ef11845a940b3816600840fb43d788c2118c58b43d187a22c52110c4611525076e0ba80b30442076a1e8c4691625018626a8060843b02cc10e40d3803a034a10ec0210439076e31d817507a2076a0c0c27b0f4103ce24380f281c30ac40df812d0302055c07043d58c9a2d2a1d8c46907610f4e08b81190256058a1e8c1c902f20492070c0e100950f260c68a38876311845a443af953a11a454d43ad88d22b3a1d5c19b00dd016602c8550873b135c5c6439588c62bba1c8c2f90b4d0e3e2388467071d024e06e8092871f11b45ab438d88d22ada1c5ca3708d228ca1c4c46d16b10b3e24182ce83070ed43188182870717dc0ee437f807606ba167c00102ba0b3a087c25d08760994101810e82030694080437d85f6169a122c2450a4902961f980a486e31184526436b890a0b1a1b4c46114190d9e101802e831b06fc0c6434988c22bba1a0c15b02310906243814c831b0ac4352812d0302048c08b818d047a0e4c02540098726002211dc5290a4a09042d341f3877207f406e85a483c308ec2c840f381a6056c0f040d783520462029c50509fe07cc079400f801e00f402980d7082e1a82195c177067d0c8626e8060862b12141ce4207840e2a9a029c0d7001e014c01e40cf88c22a82007c1cb06fe033c091800f015d099e2338266862308540d7430f82360aa2186c46115990c2e2308ade85ff0df417f85a6860311b42338b5485cf169c221844b05f212aa170cb0f08c22c4216bcac308c22b12065c0cb034107761da86230c3616241af81dc859b118457842c188ce2d1a15dcab10573118455742a5854a29f2159c46d08ce2d3a152c46114f509261248abc84e30a94233827085530acc23382a885672c8c2368afa80af112400080568553118457e42a5956a11b4560427188c22ada133c46d15d503f607e846108ce2c3207ecb0b08da2d3a02bc05701f9095617d805705d1092e127824b15d5094e2318af484a3283c2368a14849f11842338ac4849b11842338b08849711b4561424988c22afa119c449000208ca122c529048309041384239865208a2119c177095106ee1b881ba81fb0dac17d80fc84630d2c197422f8896112410c422d8426117c24940398072116422f8b308453021403a422794ce117c539422384462bb2065c0cb0bae) (q (ReplayFast.packedGroup 6 0x1234141881a810b0204019800d08be1184231824f1536003c57a4033810200cc042800d08be2b3403a8a1103ae0ddc2318ad081070a841b68296806708b4019800d08be0662040c00d08be08b40cc4033819a118411c80cd018e0214006845b08be088c57281a500522abc0198ae30106030c040822701ba0bc43ac4083843a031a019c00d0892000402b832d0106038c0b9832b02de002c0518032819b003422f8aeb04a6003422f823915ce0ddc0eb8a14818f003422f824a8073003422b845f059a00e2005c00d0892000415181d7052a103c1828185050e0b64044800b0aad030e09f80f1082e169a037c1f505c900ce10e800d08ae117c224800100de0764025816705b200ca040c00d01020a5c2218281050608dc16f40a3801a116c22b800101060cac1e380c3064a0b541174091824a089409b825b03a1023e151860c81030a44040840f0c9d0206006844900020a1c14a8297070a0cdc1ac817702c901de0a7831b0529011e14a840f00860c12006c00d01de0cea006c2c700e60d1c0778abb008e119c0b5823101ba0b1c0ee8047034a112c104810d033e17c42fa85ef0b8a175c30180c7019a020403b862909d60244047852f06be06dc0518529052e003456d864714ad04360fc8133036e0432099c20902d608c40ee8449000218942f8813301250436077844900022c040868ad8858f011c23382c7045203bc1048aa5001e0d121b2c32b08490d5e2f8819c821b048c086814a868f011c2308aa4868b118c59e433b95b2117459d4329967e11a45a0416b82d60874163c04708c22c02161c461165508261168209008d08c6023846114e907b6316823083bb03bc58d41d588d229da0b5c467008d03be2308046814706dc0dc81bd02462e045814047808e07e4000844902962b5c0ad8a54808f011c0e28afe808f011c5968ab901462a8c1168b250896112400080ef01c62ccc539816908d22cdc212837705d60cac22185d3165208dc18283b9067e10b420a81ed1671011e0e28aff008e08745394047838a2bfc59980471652028c55182f102d605a455c83b50ba507162368b3282d7112400080e2808f2ccc1168b250892000402b8a73008e05a40b580e315fd011e0518aa3045a2c9402b8ab901060bac5998329008e2b5a051c22d164a2ccc236846915fe003c59b4047845a00045928b2d044e0374023851108da077457f846916522cdc06c80a303f2174c1db8b3903fe017e0e2805e814711240ea816d021a028a130cad90407118456b4083852a112400085a7058e020c161416784d209840b3820302950ce61dd804c866b08fc1ab414983ae0a8c02181490529010e021855e864f0bb429642e7874a0b9a077c02101dd01c6001807085d3137c17441cf87d2073a015c0730055026629484110a4d002e2268297000e004c04c800a801b0c9c00683aa832306440034333834a2bca153c46516ad078620881e08393119c55c40e788120efc17a804c812b0a9c04a83a30025017608282d105aa039c02e85de838b07240e2804a80b30164322433182920a5a195c025091209ec26e837708a605c4122833107760caa198c37705f209b414b40cf819e2a7a197c0f5015d044e0138112856f0b4402641ed89b62e74296855903da0ada196c2f50abd0ad61a3834501930dcc1a8804c80ff07f41dc82b50c2e17542f980c900fe067a18fc44b0246045c0908009022905e60bc8362861309d401a430784f62322181cabb08c22ae2062c5a70abe0312179c37705df0d1c1a185a7088610241f383850099076e0ed8338839f102418b804c8293103c0e7413d846a046408b81e9027903a613b800680e31144226814b02920464165818f04c5016e14a8297062e03a202ac05500e2016a09ac0250269022e225808b068d0bb62d3844301190ba61e3834485cf10f41cd8297060d0b161518294846f10241824203840608dc0a4420f86a20a341a882df050e0a44224844b068a0004162820e85bf0cfc225828c859f0afc224828c842f085c100c20100950ade279854484df103407a40b1817a01340f5840f0161098e10a8237009506fe090812306c20f94004c23d001103165be81bf018901c618e807082f7098c12b817b028d09b61d28319009909ae31e8b02815b02b407a426595f211b458d424786e2293a013c26304d206ba008c0270021021e05580b10746021a0edc2650832091c0ed859084cb1064123825d890e163a119ca11034a285a0f2c40f05120c5c0e7402b889603441bc808a801300ac00441cf80560ada0e5c02b072d070601583dc837f00ac1ed41978056065a0d0c02b07a5064601582ce81a700ac0694185805608ca0b8c02b05cd04d6015813480bf00ac02f401f8056007a0b1c02b02c505b60158334828700ac0b840838056020a074c02b01d104f601581c081cf00ac0734109805604f202ec02b00b9041e01582de820b00ac18f40e580560392081c02b05d1036e01580da81c700ac07140c180560c2204bc02b012d02360158bb2809b00ac026404b8056012a045c02b0b4e10242218343036a050a044c06d05360642043c1eb017901ee15181fa805f137c19f402b83420e8408481bf0396041c0098281005e0974015826b03a209dc07d83a1020a04240d081850866099421d825d079e0d9a017c1cb021200bc08181a10742) (ReplayFast.packedGroup 6 0xa5c22185a7012e00bc0b280ef148e02041ae832709ee13cc09e855c803f007c01480aa803f004403b8087003e032c014c01100ee021c058401f802201dc00f806f0027021c15782a301760d340098137010e01b4134819b0cba050200fc07700220134014801f00ca28f42368a1e80cb11c402dca1d08c2286a00fc45f027e021c26f80b705460424315831300ca0d3416e80130192007c149862102be02343254029809a09440088077010e01340e980b70052030c15d805b037206f4564405b832603743aa805b08da0cca02dc1a5158d01360088077010e137c058810f00a6020c03f845f037e016c09f812902560a7c04b804d056a0dcc01d82ed04ae06cc2bf855c80ff0aec048816913fe08cc50c81bd01260d5a03bc05914ae118c52a4059802200b626f8279003a015c5c6401180220ddc26e82af005a169c021802b05d601640c680e304ca01e40e48ab280b3137415d8acb00f22b72016c2af002200ac26e83771452288450481b100f100ae26e816e802309e40088073000e0074008802d055e01dc02c808500560634135405983d20042016c011055e01dc13c801100e6001c00e8a46802300b403f8011005a01644fe407f805a297c02cc059019e117c0318059019e117c01680bd027e016c041829f009a0dcc2d382eb02ce280403f80ad152902f601680bd140500460aa801101e1033e01681d481630a8c1578297052a020c1b981330025016601682bb00b2298a016c02d0162044c0938011019d049e0588113005a03c4067c1c5019d044e01680cb940e118c502402d816200b4065811300220aa2089c0cb005a02c415780f11496049c22f80b7054602ec189834d00260c8c036801f0262044a093c4711639032e01680ab9446118c512402d871e02c4016845f00c602ac0568a40815702c4016845f00de04fc02d8083053e01341b985a705d607cc0b3406f817a27ea016c0ab065100460c6812d0d4a015c091823d03a200b40378010815702c406580ab024e060c108412781e22c0a055c1bd0156049c1c6818384f206340058b96824f18fc078c12d01f21a9434481228197289c0de80ab141102c61d781d70162076205ec46913f102c615d80dd03fa0ee405585a5037a0bc457a40ad88c628e2055c0dd03fa0ee4065407b83ca077203bc07b00e60de42218bb700ee020c0b28417016202aa03bc07306f201ec04180ad030601dc05e407987720f8c0fe86170be6139c093400d86ee110c14b8043031a01e4029800d055901e61bb8443052e109426e837704760c1411b807901e107ae2308a3c83d30de403981fb067a10b41d380ac83cb11841a241e388be018a0f0c279008603ea043c07300f6021a0cfc3d707a1057e22f815e81e31374078408186ee0202064c34d0191063e21682e681c3015c07040b788b6067a01cc18f007102c605880b683bb2cdc2348b3280b329b45358a6903fa0ee402c41d9872a2bda0eac1d514e9075e1d68ad0839f008412041c588ce0712068c55903c21582043c4df01a20de41e18343015a021c240825904dd037e23680de838b11c45564135826a002c18a41b588c2284a0d6c00b0661037e2338a3280fb037c073807c8343119c0e2410d88e22cf206fc2f9078a177a063c25f01be0dcc1b680c681e30dd40d6833e81bf0ba412f84df078e121406f8373021a0fc42b080f10ab1067e1aa862a82df014c0418377084a110c07f81650119031631d85a902ea00840f4809103a208fc2e180c482cf0da45054133863a0c12006c4dd086a10b41e7800c81ab014c1bb84dd01060a5c22185a701fe025c0b7820f01dd018e0eb82a303ca0a52029c05301a9016e02d806281ab059c06a8083039e169a029c37706e60db422d835500a604cc026401589ba0bca009c015002506161d1839f002502b605680aa81ff149407f852c830702f405b81eb030503be18c808c80670bdc01940cd81de03320c1c0730c91053e215842d06b5020626e808081df0d3415080f5036a0a12066c183065a053c06682f901dd060e0a98449051a0d341a88297053e0e44026417b88be05420bbcb210ace2c7a0b7c4dd062e037c19f800b04fe0cc2017c097005d01662c1805882d72a042608a7e82cf0d5426c833e82bf1884165831082a7054c1b9836d01ce0bd414880c9050d054e2af837306da039c06480cd059d053e19680cd057d053600d8306826f0c74162405388b6136402983f501a902ee15181370c5603d414381e3089602ea09fc3510c2504ce14f8133050904de14f828702670c5c2af410d8432078432140f580162e8a073c2d5056d01f614c80e700f903c61bb81e081df083c02640e39672119c58240cd87820ce2063c2db05a6013201dc00b0002012c01d81a0818b08f411a825b04ae05340a340a5825204ac02540a3825204ac22e81a10352012a045cba304860a22042c47108da2972040c2ed0a4901de12c80f480af002c0a9404380160ddc045403983de098a018c15f003a05ea00fc0310ca1006e005800105b22df41ec801f00360c4c1c2829f05f60be4052804c803f002c00f82bd018900ce17e804c801b0d3c1b7833e8017003422f80330102021454c8073008600e457180570016284a01cc00d08b60214111845f00662a6456681a500e62b941a5802900722abc22b808100ee0ed40c1860d09da)))) (q (q (ReplayFast.packedGroup 6 0x28ba01cc01f006600b44fc4037806600b401b8a2b006e00cc01684611459008e000807300660204005800501f6121c079805f00d6008c12c812b034e070c0428591063e047c01c864a807700cc0168166803f00cc016800b003e0192010c033005a002c0ba85a902f202840528021068208541f0403788d600fc02c80490066036401e8037043605cc095803b13f101ae06c8487010d017e243800b0002046408b81950256021a017c05900fe003c03d401f803e00ba02ec0d900bd016603a800d00b2081a028c15900bd00fe019802d80160632012c095004a09ec24480931726041402e806f00a50096016810500ba01bc012848900d600fc04980d300a209ec04b842d0556014c0bf808a812f0f3405f402d820a01740378489012609ec0168052812b122404980d3004a01444f94093804a015a048c6a909ca1a9a047c257047e065a038c071022902362488066810700340418066811311340c6803280fb01f40d74077825a045a035c43d085e039c060402f88ba069c051802e80a304b402b80e1022e01f40f38175023d00ae22c815d02c20b8a011c0d9004a09ec083810505a20b54003805100d6008c0158217038100ae13d8025000e017409a82590256069c18f836103ce07c403a80af065e076c03b402381b200ac0118175014e04ac19a811e80a304b402880e106c205d40f3812e810f05b40ff8200809f0364096831f00a20004001801d00fa013c352812302e604ec0a2804b0222087c1458561006e0622028c05701c203cc03e4017816a005c028829a807304e41f280390c4101de21583c50861019e0338b0908ca2c4a033c24d08d62c1a00cc01904cd01861d9808880330e3c033801908ba0182033c4910022037a01ac45d02b600741a081510352194c0cd8034805705640154065803a019a013c15b02f61884013865280630b2c33740198062046c0148491001a019400c80de80cb0194159406786820b241bf406580ca00c608d81a102b6117c0bd862102be0b2401381af04ea00c4033865280cb0194233808700ee28d2043c47305810196032847300da0574046406580ca068413b845f01f60e3a032c30f010e06941a58467011e01dc03281df1461023e2398467168606941a5847308da077c5a6408d87ca18840f7817d035d01b64f9801114a1014621e80b88033117c19682a300a218ac0458095074600640364089876e0922043c083060102160a780f70519020e0068490810305740548071032100be0b181148057085c0174023885a008a010c021005501fe109820a809f013c019407d81f200ca03bc2af002100ce2498199006601dc008814d04c100ce0198a4880f30884546407780662852031c4611469016623584651555008e1e28022809b0134040405588a202ca029c04907620f52024c46b08de0a9a019c203009206d40198011090a0a8c028832d029a009404e807d0112061407a40498092124c006830a80930c3412582b90692014c01981b50022009406d810302d20bac17a804915aa07f41db846914ca174c56d800f152d014e01981b504aa0042028c06300160602024c279054606b4003403389260c2a015c1750055008e011803306d5011e2a28273085a062a021c38b08c607aa015c0550241004601581e300220aea017c143039d00ae1818011802209e4015809b0016018a015c02b0023004459480110585007e0b983628023007c0478010803f0044017801f054600340a48297052a002c07480510092049404f822a80570a8c006802a805f003400882a30057011c14b401180b20044014c1a10051007e0068301001a0b8200ac45902ba0462008c26100221a940968123036e063402b8383033a068c09d811080270bc42564011841a00360088073002a0e3c0088073002a067c008807306f20034059844f05dd0046006801106ee137417f842500860a5c1be801f005e09141d2802b0026014c19e818d01f9004e1d28012805f0784008401f801a00441bb82970086109417f84dd01da09141d28013005600441bb8297084a137402180ed048a0e94029833d031a09c40068011084a0ddc26e804301da09140158297074a014c19e801f05d600bc02ccb1b08c22c62017c07914b100ae006801106ee0a5c17f842509ba010c076824504da0e9413c8453002a000400984dd0a7a0d4c19f83eb0a0a06ac21f8257042a09740a3852d02ea0732009c0ff00261512014cb0108c22bfa00fc02102b6019c1844011871e0044006801f042100461c7800d0022007e05980c5089200840ba863b0b52063411281d1036608fc1f08054802311a41eb8b12801b003403b800d06ca004400f810d1601007e008846908da2c0a008c00d003e004403d401384b2163a008c4dd06ee00a42128297008608ec221818d031e0ab2006c00d0056004402c8080801b0164008801301fa00a4008800d010100a6014807700fe0044014802b16a60044017408183ee2d4203fc02900b201de0a980cd00df0a5c2d382f901c90196233838880b30044026c46908c62d3a017c46116a100b626e8452805300a456c809d001611a41908ada80530044569401f878e121426f82790bd2010c005817105d20dcc068829d0396031c17a82be802700440168a528023004400f8059002603544f9401380b2007c1bb801109be0abc0dd80430026) (ReplayFast.packedGroup 4 0x2c08b8159014a01340b9812b0a7e0184075801b00c2024402281ec803b004c00181a3004e0024003801d0346006c030834b03da077c1788a5a8013008c0198011001201c2013c01b00c2092400d834b020205dc27640138006004401980d9099e0034011801b030e064c02e800b031a046403281a3043e004c1528079148a0d2c0ef401380822a0c5408a8502d60f7c2b388a480070044011801b090e004c00180fb0085000e01180330022000c035812b0726045a006c27d001a001c00e801f13f211ac4fa40258386071c02540158596079c09d811e801f008c008803301b2057400780310029007e011803300220224000801f00ee0ac403e402380ae008c019845f00fd008e019801d08be006c147806c8043015400f401180ce006c008805a800300045cb401f8002026a003c001000d006e000809c8027013c019400f890600aa005c15700a1001612c808e8003003c041800d040a014c00580050002036407d8051022a0464165805d04ae06a410a8147029604742278273008e026412e400f8452003a004c10b02460024090400f8032003c16b800f0026007c010801b002200d401340218032003c123401f801e00a2009c08d001f00bc02c8033005a00ec0118037001e06fc010801f00721184521802500160f2451b8a230026)) (q (ReplayFast.packedGroup 2 0x1451f846114710016019800900460044158800500c628ea004c0230066004400480770025002601180110066036400480070036012c0528014803709640d740138066004402e8042800b004c001800d0066004401180d90036010400e834100ee046408b806902b215e40528005003600cc00880230232) (q (ReplayFast.packedGroup 1 0x4b41588115000e005c09d8025023d002600180230066004402e800b01ad000e002800f0005001601080108007007c0068033004601944fb801f0006) (ReplayFast.packedGroup 0 0x6400480430066004400181a7000a008c06c80890002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19413 : (runProg 6 (evenMask 217) (s19413,get4 s19413 0) p19413).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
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
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  intro h2 h9 h10 h50 h51 h57 h67 h74 h77 h85 h89 h116 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u4 := (R u10 (R u2 (R u1 Z37 1) 2) 10)
  have u6 := (R u10 (R u2 (R u1 Z40 1) 2) 10)
  have u18 := (R u10 (R u2 (R u1 Z43 1) 2) 10)
  have u34 := (R u10 (R u2 (R u1 Z44 1) 2) 10)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u115 := (R u51 Z2575 51)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s19413 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z5579,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u85 Z1507 85),(R (R Z6737 u4 4) u89 89),(R u85 Z1507 85),(R u85 Z1507 85)⟩,(R u48 Z2407 48),Z3615⟩,⟨⟨(R u10 (R u2 Z477 2) 10),Z5833,(R u10 (R u2 Z477 2) 10),(R u10 (R u2 Z477 2) 10)⟩,⟨Z1750,Z7153,Z1750,Z1750⟩,(R u113 Z2713 113),Z4236⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6156 u119 119),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z2024 u119 119),(R (R Z7593 u34 34) u119 119),(R Z2024 u119 119),(R Z2024 u119 119)⟩,Z2994,Z5097⟩,⟨⟨(R u32 Z1210 32),(R (R Z6546 u34 34) u116 116),(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2236,Z3211,Z5293⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z5644,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨(R u96 Z1559 96),(R (R (R Z6829 u4 4) u34 34) u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u48 Z2462 48),Z3704⟩,⟨⟨Z550,Z5862,Z550,Z550⟩,⟨Z1846,(R Z7328 u119 119),Z1846,Z1846⟩,Z2776,Z4848⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R (R Z6308 u77 77) u89 89),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u112 Z2070 112),(R Z7711 u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3041,Z5141⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6590,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R u112 Z2280 112),(R u112 (R u96 Z3309 96) 112),Z5381⟩⟩,⟨⟨⟨Z308,Z5705,Z308,Z308⟩,⟨(R u96 Z1605 96),(R Z6883 u4 4),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2483 112),Z3831⟩,⟨⟨Z622,(R Z5968 u4 4),Z622,Z622⟩,⟨Z1919,(R (R (R Z7475 u77 77) u116 116) u119 119),Z1919,Z1919⟩,Z2841,Z4931⟩,⟨⟨(R u85 Z1077 85),(R Z6390 u18 18),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z2131,(R Z7768 u34 34),Z2131,Z2131⟩,Z3101,Z5186⟩,⟨⟨Z1385,(R Z6640 u119 119),Z1385,Z1385⟩,Z2332,Z3397,Z5484⟩⟩,⟨⟨⟨(R Z377 u6 6),Z5751,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨(R u96 Z1648 96),(R Z7075 u77 77),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u51 (R u49 Z2576 49) 51),Z3872⟩,⟨⟨Z737,(R Z6074 u6 6),Z737,Z737⟩,⟨Z1969,(R (R Z7535 u18 18) u119 119),Z1969,Z1969⟩,Z2946,Z5058⟩,⟨⟨(R u85 Z1131 85),Z6444,(R u85 Z1131 85),(R u85 Z1131 85)⟩,Z2193,Z3156,Z5250⟩,⟨⟨(R u32 Z1430 32),Z6688,(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u48 Z2362 48),Z3462,Z5529⟩⟩⟩,⟨⟨⟨⟨Z184,Z5583,Z184,Z184⟩,⟨(R u32 Z1522 32),(R (R (R Z6783 u4 4) u34 34) u77 77),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2429 112),Z3619⟩,⟨⟨Z519,Z5844,Z519,Z519⟩,⟨(R Z1761 u66 66),(R Z7160 u116 116),(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R u113 (R u85 Z2726 85) 113),Z4732⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6268,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u48 Z2038 48),(R Z7601 u119 119),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z2999,Z5111⟩,⟨⟨(R u32 Z1219 32),(R (R Z6556 u34 34) u119 119),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u48 Z2243 48),Z3235,Z5303⟩⟩,⟨⟨⟨Z277,Z5658,Z277,Z277⟩,⟨(R u32 Z1576 32),(R (R Z6847 u4 4) u34 34),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u48 Z2471 48),Z3759⟩,⟨⟨(R Z559 u67 67),Z5866,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R Z1865 u116 116),(R Z7366 u119 119),(R Z1865 u116 116),(R Z1865 u116 116)⟩,Z2781,Z4896⟩,⟨⟨Z1016,(R (R Z6326 u77 77) u116 116),Z1016,Z1016⟩,⟨Z2083,(R (R Z7742 u34 34) u116 116),Z2083,Z2083⟩,(R Z3049 u115 115),Z5146⟩,⟨⟨Z1351,(R Z6606 u116 116),Z1351,Z1351⟩,Z2295,Z3331,Z5414⟩⟩,⟨⟨⟨Z330,Z5727,Z330,Z330⟩,⟨(R u32 Z1627 32),(R (R (R Z6955 u6 6) u18 18) u119 119),(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u113 Z2507 113),Z3854⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R Z6012 u4 4),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1924,(R Z7499 u18 18),Z1924,Z1924⟩,Z2865,Z4984⟩,⟨⟨(R u85 (R Z1091 u81 81) 85),(R Z6408 u89 89),(R u85 (R Z1091 u81 81) 85),(R u85 (R Z1091 u81 81) 85)⟩,⟨Z2136,(R Z7785 u116 116),Z2136,Z2136⟩,Z3108,Z5203⟩,⟨⟨Z1404,Z6652,Z1404,Z1404⟩,Z2342,Z3433,Z5499⟩⟩,⟨⟨⟨Z400,Z5788,Z400,Z400⟩,⟨(R u96 Z1652 96),(R (R Z7091 u18 18) u119 119),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u51 (R u49 Z2586 49) 51),Z3878⟩,⟨⟨Z741,(R Z6084 u6 6),Z741,Z741⟩,⟨Z1976,(R (R Z7552 u18 18) u116 116),Z1976,Z1976⟩,Z2965,Z5064⟩,⟨⟨Z1148,(R Z6508 u89 89),Z1148,Z1148⟩,Z2208,Z3175,Z5259⟩,⟨⟨(R u96 Z1444 96),(R Z6698 u119 119),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2376 112),Z3528,Z5541⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5597,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1534 32),(R (R (R Z6795 u4 4) u18 18) u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2433 112),Z3658⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5849,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1796,(R Z7168 u119 119),Z1796,Z1796⟩,Z2750,Z4757⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z6276,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u48 Z2047 48),(R Z7614 u119 119),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3009,Z5122⟩,⟨⟨(R u96 Z1235 96),(R Z6564 u34 34),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u48 Z2255 48),(R Z3262 u119 119),Z5307⟩⟩,⟨⟨⟨Z289,Z5679,Z289,Z289⟩,⟨(R u32 Z1581 32),(R (R Z6869 u4 4) u116 116),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u112 Z2475 112),Z3763⟩,⟨⟨(R Z564 u67 67),Z5871,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R (R Z1892 u33 33) u53 53),(R (R (R Z7407 u18 18) u77 77) u119 119),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,Z2786,Z4901⟩,⟨⟨Z1027,(R (R Z6336 u77 77) u119 119),Z1027,Z1027⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7754 u34 34) u116 116),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3054,Z5164⟩,⟨⟨(R (R Z1357 u74 74) u89 89),(R Z6616 u119 119),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,Z2310,Z3339,Z5429⟩⟩,⟨⟨⟨Z342,Z5738,Z342,Z342⟩,⟨(R u32 Z1633 32),(R (R Z6992 u6 6) u34 34),(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u113 Z2516 113),Z3861⟩,⟨⟨(R u10 Z678 10),(R Z6028 u4 4),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1951,(R (R Z7520 u18 18) u89 89),Z1951,Z1951⟩,(R (R Z2891 u116 116) u119 119),Z5028⟩,⟨⟨(R (R (R Z1116 u6 6) u18 18) u21 21),Z6424,(R (R (R Z1116 u6 6) u18 18) u21 21),(R (R (R Z1116 u6 6) u18 18) u21 21)⟩,⟨Z2167,(R Z7806 u116 116),Z2167,Z2167⟩,(R (R Z3131 u53 53) u57 57),Z5224⟩,⟨⟨(R Z1409 u89 89),(R Z6664 u116 116),(R Z1409 u89 89),(R Z1409 u89 89)⟩,(R Z2346 u77 77),Z3439,Z5514⟩⟩,⟨⟨⟨Z405,Z5807,Z405,Z405⟩,⟨(R u96 Z1656 96),Z7105,(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u51 (R u49 Z2590 49) 51),Z3882⟩,⟨⟨(R Z772 u77 77),(R Z6092 u6 6),(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1993,(R (R Z7557 u18 18) u119 119),Z1993,Z1993⟩,Z2982,Z5068⟩,⟨⟨(R u85 Z1177 85),(R (R Z6518 u89 89) u119 119),(R u85 Z1177 85),(R u85 Z1177 85)⟩,Z2223,Z3181,Z5263⟩,⟨⟨(R u96 Z1451 96),Z6712,(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2386 112),Z3555,Z5569⟩⟩⟩,⟨⟨⟨⟨(R Z192 u67 67),Z5624,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1549 96),(R (R Z6804 u4 4) u18 18),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2437 112),Z3668⟩,⟨⟨Z542,Z5857,Z542,Z542⟩,⟨(R (R Z1817 u67 67) u115 115),(R (R Z7314 u18 18) u116 116),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,Z2769,Z4779⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z6288,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u112 Z2061 112),(R (R (R Z7691 u34 34) u89 89) u116 116),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3031,Z5137⟩,⟨⟨(R u96 Z1242 96),(R Z6578 u116 116),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u112 Z2273 112),(R u48 (R u32 Z3283 32) 48),Z5362⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5700,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u96 Z1601 96),(R (R Z6873 u4 4) u116 116),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2479 112),Z3827⟩,⟨⟨(R Z614 u74 74),Z5946,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨Z1901,(R (R (R Z7447 u34 34) u77 77) u116 116),Z1901,Z1901⟩,Z2796,Z4916⟩,⟨⟨(R u85 Z1070 85),(R Z6348 u77 77),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z2116,(R (R Z7758 u34 34) u116 116),Z2116,Z2116⟩,Z3077,Z5178⟩,⟨⟨Z1374,(R Z6630 u116 116),Z1374,Z1374⟩,Z2315,Z3392,Z5472⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5746,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1644 96),(R (R Z7000 u6 6) u34 34),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u113 Z2555 113),Z3866⟩,⟨⟨(R Z721 u77 77),(R (R Z6060 u6 6) u89 89),(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1957,(R (R (R Z7527 u18 18) u34 34) u119 119),Z1957,Z1957⟩,(R u113 Z2927 113),Z5050⟩,⟨⟨(R u85 Z1126 85),(R Z6434 u119 119),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R Z2184 u74 74),(R (R Z7839 u116 116) u119 119),(R Z2184 u74 74),(R Z2184 u74 74)⟩,Z3152,Z5239⟩,⟨⟨(R u32 Z1419 32),(R Z6676 u119 119),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u48 Z2351 48),Z3452,Z5522⟩⟩,⟨⟨⟨(R u10 Z471 10),Z5815,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7145,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2646,Z4124⟩,⟨⟨Z777,(R Z6114 u18 18),Z777,Z777⟩,⟨Z2014,(R (R Z7578 u34 34) u89 89),Z2014,Z2014⟩,Z2989,Z5072⟩,⟨⟨Z1191,(R Z6532 u89 89),Z1191,Z1191⟩,Z2230,Z3206,Z5267⟩,⟨⟨Z1466,(R (R (R Z6727 u4 4) u6 6) u119 119),Z1466,Z1466⟩,(R u48 Z2402 48),Z3572,Z5575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z5580,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1515 u77 77) u89 89),(R Z6746 u4 4),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,(R u48 Z2408 48),Z3616⟩,⟨⟨(R u10 Z478 10),Z5834,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1752,(R Z7154 u119 119),Z1752,Z1752⟩,(R u113 (R u85 Z2714 85) 113),Z4512⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6160,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z2025,(R Z7595 u34 34),Z2025,Z2025⟩,Z2995,Z5100⟩,⟨⟨(R u32 Z1215 32),(R (R Z6548 u34 34) u116 116),(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2237,Z3222,Z5297⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5645,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1573 32),(R (R (R Z6833 u4 4) u89 89) u116 116),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u48 Z2466 48),Z3706⟩,⟨⟨Z551,Z5863,Z551,Z551⟩,⟨Z1848,(R (R Z7356 u34 34) u116 116),Z1848,Z1848⟩,Z2777,Z4854⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z6320 u77 77),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u112 Z2071 112),(R (R (R Z7719 u89 89) u116 116) u119 119),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3044,Z5143⟩,⟨⟨Z1307,Z6594,Z1307,Z1307⟩,(R u112 Z2281 112),(R u112 (R u96 Z3310 96) 112),Z5389⟩⟩,⟨⟨⟨Z309,Z5706,Z309,Z309⟩,⟨(R u96 Z1606 96),(R (R Z6895 u6 6) u116 116),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2484 112),Z3832⟩,⟨⟨Z628,(R (R Z5974 u4 4) u18 18),Z628,Z628⟩,⟨Z1920,(R (R Z7495 u18 18) u116 116),Z1920,Z1920⟩,Z2852,Z4932⟩,⟨⟨(R u85 Z1078 85),(R Z6394 u18 18),(R u85 Z1078 85),(R u85 Z1078 85)⟩,⟨Z2133,(R Z7782 u116 116),Z2133,Z2133⟩,(R Z3103 u116 116),Z5189⟩,⟨⟨Z1394,Z6644,Z1394,Z1394⟩,Z2333,Z3399,Z5487⟩⟩,⟨⟨⟨(R Z378 u4 4),Z5752,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u96 Z1649 96),(R (R Z7084 u18 18) u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u51 (R u49 Z2577 49) 51),Z3873⟩,⟨⟨Z738,(R Z6076 u6 6),Z738,Z738⟩,⟨Z1971,(R (R Z7540 u18 18) u116 116),Z1971,Z1971⟩,Z2958,Z5060⟩,⟨⟨Z1133,Z6448,Z1133,Z1133⟩,Z2202,Z3157,Z5253⟩,⟨⟨(R u32 Z1431 32),(R Z6692 u119 119),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u48 Z2363 48),Z3510,Z5530⟩⟩⟩,⟨⟨⟨⟨Z185,Z5584,Z185,Z185⟩,⟨(R u32 Z1523 32),(R (R (R Z6787 u4 4) u77 77) u116 116),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2430 112),Z3620⟩,⟨⟨Z522,Z5845,Z522,Z522⟩,⟨(R Z1762 u66 66),(R Z7161 u116 116),(R Z1762 u66 66),(R Z1762 u66 66)⟩,Z2734,Z4745⟩,⟨⟨Z920,(R Z6270 u116 116),Z920,Z920⟩,⟨(R u48 Z2039 48),(R Z7606 u116 116),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u51 Z3004 51),Z5114⟩,⟨⟨(R u32 Z1221 32),(R Z6558 u34 34),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u48 Z2248 48),Z3236,Z5304⟩⟩,⟨⟨⟨Z282,Z5661,Z282,Z282⟩,⟨(R u32 Z1577 32),(R (R Z6850 u4 4) u116 116),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u112 Z2472 112),Z3760⟩,⟨⟨(R Z560 u67 67),Z5867,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R Z1869 u116 116),(R (R Z7384 u116 116) u119 119),(R Z1869 u116 116),(R Z1869 u116 116)⟩,Z2782,Z4897⟩,⟨⟨Z1017,(R (R Z6328 u77 77) u116 116),Z1017,Z1017⟩,⟨Z2084,(R (R Z7744 u34 34) u119 119),Z2084,Z2084⟩,(R Z3050 u115 115),Z5147⟩,⟨⟨(R (R Z1354 u74 74) u89 89),(R Z6608 u116 116),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,Z2304,Z3333,Z5417⟩⟩,⟨⟨⟨Z335,Z5730,Z335,Z335⟩,⟨(R u32 Z1628 32),(R (R Z6960 u6 6) u89 89),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u113 Z2508 113),Z3858⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R Z6018 u4 4),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1927,(R (R (R Z7512 u18 18) u34 34) u89 89),Z1927,Z1927⟩,Z2866,Z4994⟩,⟨⟨(R u85 (R Z1093 u81 81) 85),(R Z6412 u34 34),(R u85 (R Z1093 u81 81) 85),(R u85 (R Z1093 u81 81) 85)⟩,⟨(R u10 Z2146 10),(R Z7792 u119 119),(R u10 Z2146 10),(R u10 Z2146 10)⟩,Z3109,Z5211⟩,⟨⟨Z1406,(R Z6656 u116 116),Z1406,Z1406⟩,(R Z2343 u77 77),Z3434,Z5501⟩⟩,⟨⟨⟨Z401,Z5792,Z401,Z401⟩,⟨(R u96 Z1653 96),(R Z7093 u18 18),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u51 (R u49 Z2587 49) 51),Z3879⟩,⟨⟨Z742,(R (R Z6086 u6 6) u119 119),Z742,Z742⟩,⟨Z1977,(R (R (R Z7553 u18 18) u116 116) u119 119),Z1977,Z1977⟩,(R (R Z2970 u50 50) u57 57),Z5065⟩,⟨⟨Z1167,(R (R Z6510 u89 89) u116 116),Z1167,Z1167⟩,Z2209,Z3176,Z5260⟩,⟨⟨(R u96 Z1445 96),(R Z6700 u119 119),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2377 112),Z3534,Z5550⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5601,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1535 32),(R (R (R Z6800 u4 4) u18 18) u116 116),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2434 112),Z3660⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5852,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R Z1812 u115 115),(R Z7169 u119 119),(R Z1812 u115 115),(R Z1812 u115 115)⟩,Z2754,Z4763⟩,⟨⟨(R Z931 u81 81),(R Z6278 u119 119),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u48 Z2048 48),(R (R Z7619 u116 116) u119 119),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3018,Z5126⟩,⟨⟨(R u96 Z1236 96),(R Z6568 u34 34),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u48 Z2259 48),Z3264,Z5309⟩⟩,⟨⟨⟨Z293,Z5681,Z293,Z293⟩,⟨(R u32 Z1582 32),(R (R (R Z6870 u4 4) u116 116) u119 119),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u112 Z2476 112),Z3764⟩,⟨⟨(R Z590 u4 4),Z5872,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R Z7413 u34 34) u77 77),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R u51 Z2792 51),Z4903⟩,⟨⟨(R Z1037 u116 116),(R Z6338 u77 77),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z2110,(R (R (R Z7755 u34 34) u116 116) u119 119),Z2110,Z2110⟩,Z3068,Z5167⟩,⟨⟨(R (R Z1358 u74 74) u89 89),Z6618,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,Z2312,Z3341,Z5430⟩⟩,⟨⟨⟨Z346,Z5743,Z346,Z346⟩,⟨(R u32 Z1636 32),(R (R Z6993 u6 6) u34 34),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R (R u113 (R Z2521 u81 81) 113) u115 115),Z3862⟩,⟨⟨(R u10 Z690 10),(R Z6032 u6 6),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1953,(R (R Z7523 u18 18) u34 34),Z1953,Z1953⟩,(R Z2892 u116 116),Z5030⟩,⟨⟨(R (R Z1119 u6 6) u21 21),(R Z6426 u116 116),(R (R Z1119 u6 6) u21 21),(R (R Z1119 u6 6) u21 21)⟩,⟨Z2168,(R Z7813 u119 119),Z2168,Z2168⟩,Z3132,Z5230⟩,⟨⟨(R Z1410 u89 89),(R Z6668 u116 116),(R Z1410 u89 89),(R Z1410 u89 89)⟩,(R Z2347 u77 77),Z3443,Z5516⟩⟩,⟨⟨⟨(R u65 Z447 65),Z5809,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1657 96),(R (R Z7131 u34 34) u116 116),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u51 (R u49 Z2591 49) 51),Z3884⟩,⟨⟨(R Z773 u77 77),(R Z6100 u6 6),(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1996,(R (R Z7561 u18 18) u119 119),Z1996,Z1996⟩,Z2984,Z5069⟩,⟨⟨(R u85 Z1185 85),(R (R Z6520 u89 89) u119 119),(R u85 Z1185 85),(R u85 Z1185 85)⟩,Z2226,Z3182,Z5264⟩,⟨⟨(R u96 Z1452 96),(R (R (R Z6721 u4 4) u6 6) u34 34),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2387 112),Z3559,Z5570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z221 65),Z5634,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1556 96),(R (R Z6812 u4 4) u116 116),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u48 Z2456 48),Z3670⟩,⟨⟨Z544,Z5859,Z544,Z544⟩,⟨(R Z1843 u4 4),(R (R Z7316 u18 18) u119 119),(R Z1843 u4 4),(R Z1843 u4 4)⟩,Z2771,Z4783⟩,⟨⟨Z936,Z6290,Z936,Z936⟩,⟨(R u112 Z2064 112),(R (R (R Z7693 u34 34) u89 89) u119 119),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3032,Z5138⟩,⟨⟨(R u96 Z1244 96),(R Z6580 u116 116),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u112 Z2274 112),(R u48 (R u32 Z3284 32) 48),Z5368⟩⟩,⟨⟨⟨(R Z298 u66 66),Z5701,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u96 Z1602 96),(R (R Z6878 u4 4) u119 119),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u112 Z2480 112),Z3828⟩,⟨⟨Z616,Z5950,Z616,Z616⟩,⟨Z1906,(R (R (R Z7449 u34 34) u77 77) u119 119),Z1906,Z1906⟩,Z2797,Z4920⟩,⟨⟨(R u85 Z1071 85),(R (R Z6362 u18 18) u34 34),(R u85 Z1071 85),(R u85 Z1071 85)⟩,⟨Z2122,(R (R Z7763 u34 34) u119 119),Z2122,Z2122⟩,Z3078,Z5183⟩,⟨⟨Z1375,(R Z6632 u116 116),Z1375,Z1375⟩,Z2326,Z3393,Z5473⟩⟩,⟨⟨⟨(R Z352 u67 67),Z5748,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1645 96),(R (R Z7027 u6 6) u119 119),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u113 Z2556 113),Z3868⟩,⟨⟨(R Z723 u74 74),(R (R Z6062 u6 6) u34 34),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1958,(R (R Z7529 u18 18) u34 34),Z1958,Z1958⟩,(R u113 Z2930 113),Z5051⟩,⟨⟨(R u85 Z1127 85),(R Z6436 u119 119),(R u85 Z1127 85),(R u85 Z1127 85)⟩,(R Z2185 u74 74),Z3153,Z5240⟩,⟨⟨(R u32 Z1420 32),Z6680,(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u48 Z2352 48),Z3454,Z5524⟩⟩,⟨⟨⟨(R u10 Z472 10),Z5816,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7146 u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2647,Z4148⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6120,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z2016,(R (R Z7582 u89 89) u116 116),Z2016,Z2016⟩,Z2990,Z5083⟩,⟨⟨(R Z1199 u119 119),(R Z6540 u34 34),(R Z1199 u119 119),(R Z1199 u119 119)⟩,Z2231,Z3207,Z5276⟩,⟨⟨Z1476,(R (R Z6729 u4 4) u6 6),Z1476,Z1476⟩,(R u48 Z2403 48),Z3579,Z5576⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z5581,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u32 Z1520 32),(R (R Z6773 u4 4) u116 116),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u48 Z2411 48),Z3617⟩,⟨⟨Z512,Z5837,Z512,Z512⟩,⟨Z1759,Z7157,Z1759,Z1759⟩,(R u113 Z2724 113),Z4620⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6244,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z2027 u119 119),(R Z7596 u34 34),(R Z2027 u119 119),(R Z2027 u119 119)⟩,Z2997,Z5101⟩,⟨⟨(R u32 Z1216 32),(R Z6552 u34 34),(R u32 Z1216 32),(R u32 Z1216 32)⟩,Z2238,Z3233,Z5298⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),Z5649,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨(R u32 Z1574 32),(R (R Z6837 u4 4) u89 89),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u48 Z2467 48),Z3756⟩,⟨⟨Z554,Z5864,Z554,Z554⟩,⟨Z1853,(R (R Z7358 u34 34) u119 119),Z1853,Z1853⟩,Z2778,Z4875⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z6322 u77 77),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u112 Z2073 112),(R (R Z7735 u34 34) u116 116),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R Z3046 u115 115),Z5144⟩,⟨⟨(R u10 Z1317 10),Z6602,(R u10 Z1317 10),(R u10 Z1317 10)⟩,(R u112 Z2285 112),Z3324,Z5410⟩⟩,⟨⟨⟨Z310,Z5707,Z310,Z310⟩,⟨(R u96 Z1607 96),(R Z6896 u6 6),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u112 Z2485 112),Z3842⟩,⟨⟨Z634,(R (R Z5992 u4 4) u34 34),Z634,Z634⟩,⟨Z1922,(R (R Z7497 u18 18) u119 119),Z1922,Z1922⟩,Z2856,Z4936⟩,⟨⟨(R u85 Z1082 85),(R Z6396 u18 18),(R u85 Z1082 85),(R u85 Z1082 85)⟩,⟨Z2134,(R (R Z7783 u116 116) u119 119),Z2134,Z2134⟩,(R Z3104 u116 116),Z5191⟩,⟨⟨Z1395,Z6646,Z1395,Z1395⟩,Z2335,Z3424,Z5493⟩⟩,⟨⟨⟨(R (R Z379 u4 4) u6 6),Z5760,(R (R Z379 u4 4) u6 6),(R (R Z379 u4 4) u6 6)⟩,⟨(R u96 Z1650 96),(R (R Z7085 u18 18) u34 34),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u51 (R u49 Z2578 49) 51),Z3874⟩,⟨⟨Z739,(R (R Z6078 u6 6) u116 116),Z739,Z739⟩,⟨Z1972,(R (R Z7546 u18 18) u116 116),Z1972,Z1972⟩,Z2959,Z5062⟩,⟨⟨Z1138,(R (R Z6496 u34 34) u89 89),Z1138,Z1138⟩,Z2203,Z3158,Z5256⟩,⟨⟨(R u32 Z1432 32),(R Z6694 u119 119),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2364 48),Z3512,Z5537⟩⟩⟩,⟨⟨⟨⟨Z186,Z5585,Z186,Z186⟩,⟨(R u32 Z1531 32),(R (R (R Z6789 u4 4) u77 77) u119 119),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2431 112),Z3654⟩,⟨⟨Z531,Z5846,Z531,Z531⟩,⟨(R Z1763 u66 66),(R Z7162 u116 116),(R Z1763 u66 66),(R Z1763 u66 66)⟩,Z2748,Z4750⟩,⟨⟨Z922,(R Z6272 u116 116),Z922,Z922⟩,⟨(R u48 Z2044 48),(R Z7608 u119 119),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3005,Z5116⟩,⟨⟨(R u96 Z1229 96),(R Z6560 u34 34),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u48 Z2249 48),Z3260,Z5305⟩⟩,⟨⟨⟨Z283,Z5671,Z283,Z283⟩,⟨(R u32 Z1578 32),(R (R Z6852 u4 4) u119 119),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u112 Z2473 112),Z3761⟩,⟨⟨(R Z562 u67 67),Z5868,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R Z1870 u116 116),(R Z7386 u116 116),(R Z1870 u116 116),(R Z1870 u116 116)⟩,Z2784,Z4898⟩,⟨⟨Z1018,(R Z6332 u77 77),Z1018,Z1018⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7748 u34 34) u116 116),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R Z3051 u115 115),Z5156⟩,⟨⟨(R Z1355 u89 89),Z6612,(R Z1355 u89 89),(R Z1355 u89 89)⟩,Z2305,Z3335,Z5423⟩⟩,⟨⟨⟨Z336,Z5731,Z336,Z336⟩,⟨(R u32 Z1629 32),(R (R Z6965 u6 6) u116 116),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u113 Z2509 113),Z3859⟩,⟨⟨Z671,(R Z6020 u4 4),Z671,Z671⟩,⟨Z1932,(R (R (R Z7516 u18 18) u89 89) u116 116),Z1932,Z1932⟩,(R (R Z2887 u116 116) u119 119),Z5001⟩,⟨⟨(R u85 (R Z1094 u81 81) 85),Z6414,(R u85 (R Z1094 u81 81) 85),(R u85 (R Z1094 u81 81) 85)⟩,⟨Z2164,(R Z7793 u119 119),Z2164,Z2164⟩,Z3115,Z5217⟩,⟨⟨(R Z1407 u89 89),(R (R Z6658 u116 116) u119 119),(R Z1407 u89 89),(R Z1407 u89 89)⟩,(R Z2344 u77 77),Z3436,Z5505⟩⟩,⟨⟨⟨Z403,Z5794,Z403,Z403⟩,⟨(R u96 Z1654 96),(R Z7094 u18 18),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u51 (R u49 Z2588 49) 51),Z3880⟩,⟨⟨Z743,(R (R Z6088 u6 6) u119 119),Z743,Z743⟩,⟨Z1989,(R (R Z7554 u18 18) u116 116),Z1989,Z1989⟩,(R (R Z2971 u50 50) u57 57),Z5066⟩,⟨⟨Z1173,(R (R Z6512 u89 89) u116 116),Z1173,Z1173⟩,Z2217,Z3179,Z5261⟩,⟨⟨(R u96 Z1446 96),Z6702,(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2378 112),Z3536,Z5555⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5603,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1546 96),(R (R (R Z6802 u4 4) u18 18) u119 119),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2435 112),Z3665⟩,⟨⟨Z539,Z5854,Z539,Z539⟩,⟨(R (R Z1814 u67 67) u115 115),Z7172,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,Z2763,Z4767⟩,⟨⟨(R (R Z932 u66 66) u81 81),(R Z6280 u119 119),(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u48 Z2050 48),(R Z7621 u116 116),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3026,Z5127⟩,⟨⟨(R u96 Z1238 96),Z6570,(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u48 Z2261 48),(R u48 (R u32 Z3274 32) 48),Z5312⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5692,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u96 Z1599 96),(R (R Z6871 u4 4) u116 116),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u112 Z2477 112),Z3823⟩,⟨⟨(R Z612 u74 74),(R Z5930 u116 116),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R Z7417 u77 77) u116 116),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,(R u51 Z2794 51),Z4904⟩,⟨⟨(R Z1040 u116 116),(R Z6340 u77 77),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z2112,(R (R Z7756 u34 34) u116 116),Z2112,Z2112⟩,Z3074,Z5173⟩,⟨⟨(R Z1359 u74 74),Z6624,(R Z1359 u74 74),(R Z1359 u74 74)⟩,Z2313,Z3384,Z5453⟩⟩,⟨⟨⟨(R Z347 u67 67),Z5744,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1642 32),(R (R (R Z6995 u6 6) u34 34) u116 116),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u113 Z2553 113),Z3863⟩,⟨⟨(R Z695 u6 6),(R Z6040 u6 6),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1955,(R (R Z7524 u18 18) u34 34),Z1955,Z1955⟩,(R u113 Z2921 113),Z5044⟩,⟨⟨(R (R Z1121 u6 6) u18 18),(R Z6428 u116 116),(R (R Z1121 u6 6) u18 18),(R (R Z1121 u6 6) u18 18)⟩,⟨Z2170,(R (R Z7819 u116 116) u119 119),Z2170,Z2170⟩,Z3133,Z5235⟩,⟨⟨Z1411,(R Z6670 u116 116),Z1411,Z1411⟩,(R u48 Z2349 48),Z3446,Z5518⟩⟩,⟨⟨⟨(R (R (R Z455 u74 74) u77 77) u89 89),Z5811,(R (R (R Z455 u74 74) u77 77) u89 89),(R (R (R Z455 u74 74) u77 77) u89 89)⟩,⟨(R u96 Z1658 96),(R (R Z7133 u34 34) u119 119),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u51 Z2633 51),Z3885⟩,⟨⟨(R Z774 u77 77),Z6108,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z2004,(R (R Z7562 u18 18) u119 119),Z2004,Z2004⟩,Z2985,Z5070⟩,⟨⟨(R u85 Z1186 85),(R Z6524 u89 89),(R u85 Z1186 85),(R u85 Z1186 85)⟩,Z2227,Z3184,Z5265⟩,⟨⟨(R u96 Z1456 96),(R (R Z6722 u4 4) u6 6),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2388 112),Z3560,Z5571⟩⟩⟩,⟨⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z5635,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨(R u96 Z1557 96),(R (R Z6814 u4 4) u119 119),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u48 Z2457 48),Z3672⟩,⟨⟨Z545,Z5860,Z545,Z545⟩,⟨(R (R Z1844 u4 4) u34 34),(R Z7318 u18 18),(R (R Z1844 u4 4) u34 34),(R (R Z1844 u4 4) u34 34)⟩,Z2774,Z4812⟩,⟨⟨Z967,Z6292,Z967,Z967⟩,⟨(R u112 Z2065 112),(R (R Z7695 u34 34) u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3035,Z5139⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z6586 u119 119),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R u112 Z2275 112),(R u112 (R u96 Z3300 96) 112),Z5371⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5702,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1603 96),(R (R Z6879 u4 4) u119 119),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2481 112),Z3829⟩,⟨⟨(R Z617 u74 74),Z5951,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1911,(R (R Z7462 u77 77) u116 116),Z1911,Z1911⟩,(R u51 Z2805 51),Z4926⟩,⟨⟨(R u85 Z1072 85),(R (R Z6380 u18 18) u116 116),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z2128,(R (R Z7764 u34 34) u119 119),Z2128,Z2128⟩,Z3082,Z5184⟩,⟨⟨Z1376,Z6636,Z1376,Z1376⟩,Z2327,Z3394,Z5476⟩⟩,⟨⟨⟨Z353,Z5749,Z353,Z353⟩,⟨(R u96 Z1646 96),(R (R Z7032 u6 6) u119 119),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u113 Z2557 113),Z3870⟩,⟨⟨Z735,(R (R Z6064 u6 6) u34 34),Z735,Z735⟩,⟨Z1963,(R (R Z7530 u18 18) u34 34),Z1963,Z1963⟩,(R u113 Z2933 113),Z5053⟩,⟨⟨(R u85 Z1128 85),Z6438,(R u85 Z1128 85),(R u85 Z1128 85)⟩,(R Z2188 u74 74),Z3154,Z5242⟩,⟨⟨(R u32 Z1425 32),Z6684,(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u48 Z2360 48),Z3455,Z5526⟩⟩,⟨⟨⟨(R u10 Z475 10),Z5830,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7148 u119 119),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2648,Z4172⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6134,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z2018,(R (R Z7584 u89 89) u119 119),Z2018,Z2018⟩,Z2991,Z5087⟩,⟨⟨(R u32 Z1203 32),(R Z6542 u34 34),(R u32 Z1203 32),(R u32 Z1203 32)⟩,Z2232,Z3208,Z5280⟩,⟨⟨Z1485,(R Z6732 u4 4),Z1485,Z1485⟩,(R u48 Z2404 48),Z3613,Z5577⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),Z5582,(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81)⟩,⟨(R u32 Z1521 32),(R Z6777 u4 4),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2428 112),Z3618⟩,⟨⟨Z518,Z5840,Z518,Z518⟩,⟨(R Z1760 u66 66),(R (R Z7159 u116 116) u119 119),(R Z1760 u66 66),(R Z1760 u66 66)⟩,(R u113 (R u85 Z2725 85) 113),Z4720⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6252 u89 89),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z2028 u119 119),(R Z7599 u116 116),(R Z2028 u119 119),(R Z2028 u119 119)⟩,Z2998,Z5110⟩,⟨⟨(R u32 Z1218 32),(R (R Z6554 u34 34) u119 119),(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2240,Z3234,Z5300⟩⟩,⟨⟨⟨Z276,Z5652,Z276,Z276⟩,⟨(R u32 Z1575 32),(R (R Z6846 u4 4) u34 34),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u48 Z2468 48),Z3758⟩,⟨⟨Z557,Z5865,Z557,Z557⟩,⟨Z1859,(R Z7364 u116 116),Z1859,Z1859⟩,Z2780,Z4895⟩,⟨⟨(R (R Z1015 u4 4) u18 18),(R Z6324 u77 77),(R (R Z1015 u4 4) u18 18),(R (R Z1015 u4 4) u18 18)⟩,⟨(R u112 Z2074 112),(R (R Z7737 u34 34) u119 119),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R Z3047 u115 115),Z5145⟩,⟨⟨Z1348,Z6604,Z1348,Z1348⟩,(R u112 Z2286 112),Z3326,Z5411⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5720,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1608 96),(R (R (R Z6949 u6 6) u18 18) u34 34),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u112 Z2487 112),Z3848⟩,⟨⟨(R (R Z639 u5 5) u9 9),(R (R Z6008 u4 4) u116 116),(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1923,(R Z7498 u18 18),Z1923,Z1923⟩,Z2864,Z4965⟩,⟨⟨(R u85 (R Z1089 u81 81) 85),(R Z6400 u18 18),(R u85 (R Z1089 u81 81) 85),(R u85 (R Z1089 u81 81) 85)⟩,⟨Z2135,(R Z7784 u116 116),Z2135,Z2135⟩,Z3105,Z5192⟩,⟨⟨Z1403,Z6648,Z1403,Z1403⟩,Z2338,Z3432,Z5498⟩⟩,⟨⟨⟨Z380,Z5785,Z380,Z380⟩,⟨(R u96 Z1651 96),(R (R Z7089 u18 18) u116 116),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u51 (R u49 Z2579 49) 51),Z3875⟩,⟨⟨Z740,(R (R Z6080 u6 6) u116 116),Z740,Z740⟩,⟨Z1974,(R (R Z7548 u18 18) u119 119),Z1974,Z1974⟩,Z2962,Z5063⟩,⟨⟨Z1147,(R Z6504 u89 89),Z1147,Z1147⟩,Z2205,Z3163,Z5257⟩,⟨⟨(R u96 Z1440 96),(R Z6696 u119 119),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2375 112),Z3515,Z5538⟩⟩⟩,⟨⟨⟨⟨Z187,Z5586,Z187,Z187⟩,⟨(R u32 Z1533 32),(R (R Z6793 u4 4) u18 18),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2432 112),Z3656⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5848,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1765,(R Z7167 u119 119),Z1765,Z1765⟩,Z2749,Z4751⟩,⟨⟨Z927,Z6274,Z927,Z927⟩,⟨(R u48 Z2045 48),(R Z7612 u116 116),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3006,Z5120⟩,⟨⟨(R u96 Z1232 96),(R Z6562 u34 34),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u48 Z2254 48),(R Z3261 u119 119),Z5306⟩⟩,⟨⟨⟨Z288,Z5677,Z288,Z288⟩,⟨(R u32 Z1580 32),(R (R Z6857 u4 4) u116 116),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u112 Z2474 112),Z3762⟩,⟨⟨(R Z563 u67 67),Z5870,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1871,(R (R (R Z7405 u18 18) u77 77) u116 116),Z1871,Z1871⟩,Z2785,Z4900⟩,⟨⟨Z1023,(R (R Z6334 u77 77) u119 119),Z1023,Z1023⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z7750 u34 34) u119 119),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3052,Z5160⟩,⟨⟨(R (R Z1356 u74 74) u89 89),(R Z6614 u119 119),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,Z2308,Z3337,Z5427⟩⟩,⟨⟨⟨Z340,Z5733,Z340,Z340⟩,⟨(R u32 Z1632 32),(R (R Z6967 u6 6) u119 119),(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R u113 Z2515 113),Z3860⟩,⟨⟨(R u10 Z677 10),(R Z6024 u4 4),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R (R Z1946 u6 6) u34 34),(R (R (R Z7518 u18 18) u89 89) u119 119),(R (R Z1946 u6 6) u34 34),(R (R Z1946 u6 6) u34 34)⟩,(R (R Z2888 u116 116) u119 119),Z5007⟩,⟨⟨Z1095,Z6422,Z1095,Z1095⟩,⟨Z2165,(R (R Z7804 u116 116) u119 119),Z2165,Z2165⟩,Z3121,Z5221⟩,⟨⟨(R Z1408 u89 89),(R (R Z6660 u116 116) u119 119),(R Z1408 u89 89),(R Z1408 u89 89)⟩,(R Z2345 u77 77),Z3437,Z5508⟩⟩,⟨⟨⟨Z404,Z5801,Z404,Z404⟩,⟨(R u96 Z1655 96),(R Z7101 u116 116),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u51 (R u49 Z2589 49) 51),Z3881⟩,⟨⟨Z749,(R Z6090 u6 6),Z749,Z749⟩,⟨Z1990,(R (R Z7556 u18 18) u116 116),Z1990,Z1990⟩,Z2978,Z5067⟩,⟨⟨(R u85 Z1175 85),(R Z6516 u89 89),(R u85 Z1175 85),(R u85 Z1175 85)⟩,Z2218,Z3180,Z5262⟩,⟨⟨(R u96 Z1450 96),Z6704,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2385 112),Z3553,Z5558⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5606,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1547 96),(R (R Z6803 u4 4) u18 18),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2436 112),Z3666⟩,⟨⟨Z541,Z5855,Z541,Z541⟩,⟨(R (R Z1815 u67 67) u115 115),(R (R Z7310 u18 18) u34 34),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,Z2768,Z4773⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z6284,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u112 Z2058 112),(R Z7628 u119 119),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3029,Z5133⟩,⟨⟨(R u96 Z1241 96),Z6574,(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u112 Z2269 112),(R u48 (R u32 Z3280 32) 48),Z5339⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5697,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u96 Z1600 96),(R (R Z6872 u4 4) u116 116),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2478 112),Z3826⟩,⟨⟨(R Z613 u74 74),(R Z5938 u119 119),(R Z613 u74 74),(R Z613 u74 74)⟩,⟨Z1899,(R (R Z7419 u77 77) u119 119),Z1899,Z1899⟩,Z2795,Z4910⟩,⟨⟨(R Z1041 u116 116),(R Z6344 u77 77),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z2113,(R (R Z7757 u34 34) u116 116),Z2113,Z2113⟩,Z3075,Z5177⟩,⟨⟨Z1360,Z6626,Z1360,Z1360⟩,Z2314,Z3390,Z5459⟩⟩,⟨⟨⟨(R Z348 u67 67),Z5745,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1643 96),(R (R Z6999 u6 6) u34 34),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u113 Z2554 113),Z3864⟩,⟨⟨(R (R Z720 u74 74) u77 77),(R (R Z6044 u6 6) u77 77),(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨Z1956,(R (R (R Z7525 u18 18) u34 34) u116 116),Z1956,Z1956⟩,(R u113 Z2924 113),Z5048⟩,⟨⟨(R u85 Z1122 85),Z6432,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2183,(R (R Z7838 u116 116) u119 119),Z2183,Z2183⟩,Z3151,Z5236⟩,⟨⟨(R Z1412 u89 89),(R Z6672 u116 116),(R Z1412 u89 89),(R Z1412 u89 89)⟩,(R u48 Z2350 48),Z3447,Z5520⟩⟩,⟨⟨⟨(R u10 (R u2 Z470 2) 10),Z5813,(R u10 (R u2 Z470 2) 10),(R u10 (R u2 Z470 2) 10)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7135 u34 34),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2645,Z3886⟩,⟨⟨Z775,(R Z6112 u77 77),Z775,Z775⟩,⟨Z2007,(R Z7566 u18 18),Z2007,Z2007⟩,Z2988,Z5071⟩,⟨⟨(R u85 Z1188 85),(R Z6528 u89 89),(R u85 Z1188 85),(R u85 Z1188 85)⟩,Z2229,Z3189,Z5266⟩,⟨⟨(R u96 Z1457 96),(R (R Z6724 u4 4) u6 6),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2389 112),Z3561,Z5574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z227 65),Z5636,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1558 96),(R Z6816 u4 4),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u48 Z2461 48),Z3701⟩,⟨⟨Z548,Z5861,Z548,Z548⟩,⟨Z1845,(R Z7326 u116 116),Z1845,Z1845⟩,Z2775,Z4833⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R Z6300 u77 77),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u112 Z2067 112),(R Z7707 u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3037,Z5140⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z6588 u119 119),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R u112 Z2279 112),(R u112 (R u96 Z3306 96) 112),Z5372⟩⟩,⟨⟨⟨Z300,Z5704,Z300,Z300⟩,⟨(R u96 Z1604 96),(R (R Z6880 u4 4) u119 119),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2482 112),Z3830⟩,⟨⟨Z621,(R (R Z5956 u4 4) u6 6),Z621,Z621⟩,⟨Z1918,(R (R Z7464 u77 77) u119 119),Z1918,Z1918⟩,Z2807,Z4929⟩,⟨⟨(R u85 Z1076 85),(R (R Z6388 u18 18) u119 119),(R u85 Z1076 85),(R u85 Z1076 85)⟩,⟨Z2130,(R (R Z7765 u34 34) u119 119),Z2130,Z2130⟩,(R Z3100 u116 116),Z5185⟩,⟨⟨Z1380,(R Z6638 u119 119),Z1380,Z1380⟩,Z2329,Z3395,Z5480⟩⟩,⟨⟨⟨(R (R Z374 u4 4) u6 6),Z5750,(R (R Z374 u4 4) u6 6),(R (R Z374 u4 4) u6 6)⟩,⟨(R u96 Z1647 96),(R Z7054 u18 18),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u113 Z2558 113),Z3871⟩,⟨⟨Z736,(R Z6070 u6 6),Z736,Z736⟩,⟨Z1968,(R (R Z7533 u18 18) u116 116),Z1968,Z1968⟩,(R u113 Z2936 113),Z5056⟩,⟨⟨(R u85 Z1129 85),Z6440,(R u85 Z1129 85),(R u85 Z1129 85)⟩,Z2189,Z3155,Z5247⟩,⟨⟨(R u32 Z1426 32),Z6686,(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u48 Z2361 48),Z3456,Z5528⟩⟩,⟨⟨⟨(R u10 (R u2 Z476 2) 10),Z5831,(R u10 (R u2 Z476 2) 10),(R u10 (R u2 Z476 2) 10)⟩,⟨Z1749,(R Z7152 u116 116),Z1749,Z1749⟩,(R u113 Z2712 113),Z4212⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6148 u116 116),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z2021,(R (R Z7591 u34 34) u116 116),Z2021,Z2021⟩,Z2993,Z5091⟩,⟨⟨(R u32 Z1209 32),(R Z6544 u34 34),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2235,Z3210,Z5286⟩,⟨⟨(R u85 Z1501 85),(R (R Z6734 u4 4) u18 18),(R u85 Z1501 85),(R u85 Z1501 85)⟩,(R u48 Z2405 48),Z3614,Z5578⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19413 ok19413)

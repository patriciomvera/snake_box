import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s27823 : Store4 := (node (node (node (node (node (node (lf 2113546) (lf 3424597) (lf 2113546) (lf 2113546)) (node (lf 168229171789875) (lf 7600959373956556062766) (lf 168229171789875) (lf 168229171789875)) (node (lf 14027432137) (lf 891789699281633292) (lf 14027432137) (lf 14027432137)) (lf 132507192074449)) (node (node (lf 26939175854093) (lf 6198817656675055681552) (lf 26939175854093) (lf 26939175854093)) (node (lf 3825541145) (lf 9372026963314640552008) (lf 3825541145) (lf 3825541145)) (node (lf 8120901719) (lf 9224480000436622770190) (lf 8120901719) (lf 8120901719)) (lf 135805189939383)) (node (node (lf 51129237069837) (lf 8043537106642709839900) (lf 51129237069837) (lf 51129237069837)) (node (lf 17114325179) (lf 1157522970835828758) (lf 17114325179) (lf 17114325179)) (node (lf 6376087631) (lf 7305712384087305895972) (lf 6376087631) (lf 6376087631)) (lf 140204578889919)) (node (node (lf 57727112241189) (lf 8043681222930297585694) (lf 57727112241189) (lf 57727112241189)) (node (lf 50033081294923) (lf 16510099574) (lf 50033081294923) (lf 50033081294923)) (node (lf 1621361844068098088) (lf 15972810860) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3490077))) (node (node (node (lf 1006739467) (lf 3342697) (lf 1006739467) (lf 1006739467)) (node (lf 12416622771) (lf 9372080992216517935150) (lf 12416622771) (lf 12416622771)) (node (lf 119861130461395) (lf 738668411462385678) (lf 119861130461395) (lf 119861130461395)) (lf 16309182643)) (node (node (lf 14228553880) (lf 7379517363785671557136) (lf 14228553880) (lf 14228553880)) (node (lf 34638576115739) (lf 9372026969911710318676) (lf 34638576115739) (lf 34638576115739)) (node (lf 1794139) (lf 134150485868566) (lf 1794139) (lf 1794139)) (lf 136905775456473)) (node (node (lf 52231030431771) (lf 7379535384781250838556) (lf 52231030431771) (lf 52231030431771)) (node (lf 1548473) (lf 10335821850) (lf 1548473) (lf 1548473)) (node (lf 17114587343) (lf 130853024677926) (lf 17114587343) (lf 17114587343)) (lf 3162371)) (node (node (lf 1044936280432255140) (lf 9371927861033094037534) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1679437) (lf 108862456561734) (lf 1679437) (lf 1679437)) (node (lf 8855486620552901755048) (lf 8560199086184591867974) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3522861))) (node (node (node (lf 9887797121270329483274) (lf 3342711) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 31339772698647) (lf 9371873831031705026614) (lf 31339772698647) (lf 31339772698647)) (node (lf 16443482325) (lf 9530343438) (lf 16443482325) (lf 16443482325)) (lf 139104933028053)) (node (node (lf 14429659287) (lf 8043483061248158040088) (lf 14429659287) (lf 14429659287)) (node (lf 4094124085) (lf 9395511308) (lf 4094124085) (lf 4094124085)) (node (lf 138003676356819) (lf 1071939182069121046) (lf 138003676356819) (lf 138003676356819)) (lf 140204578857179)) (node (node (lf 1319071) (lf 8855419025868775440412) (lf 1319071) (lf 1319071)) (node (lf 1630279) (lf 141298385125414) (lf 1630279) (lf 1630279)) (node (lf 2105565) (lf 127555295051826) (lf 2105565) (lf 2105565)) (lf 3178761)) (node (node (lf 11142328850567662002214) (lf 7600959370658021179432) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 61028197523471) (lf 1157560359734657128) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727060930637) (lf 9076843030437243453514) (lf 68727060930637) (lf 68727060930637)) (lf 3473723))) (node (node (node (lf 43433863553039) (lf 3383707) (lf 43433863553039) (lf 43433863553039)) (node (lf 135801968418967) (lf 8043735281518988918842) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804250415303) (lf 909805197302775822) (lf 135804250415303) (lf 135804250415303)) (lf 69827109511223)) (node (node (lf 50029725442059) (lf 6346391615862070296604) (lf 50029725442059) (lf 50029725442059)) (node (lf 12684992669) (lf 1044923633766301710) (lf 12684992669) (lf 12684992669)) (node (lf 8389369941) (lf 137449289236506) (lf 8389369941) (lf 8389369941)) (lf 114852675792889672658288700)) (node (node (lf 30239724216359) (lf 8043591150937750011934) (lf 30239724216359) (lf 30239724216359)) (node (lf 5973286983) (lf 13557047370) (lf 5973286983) (lf 5973286983)) (node (lf 16040927463) (lf 13556875338) (lf 16040927463) (lf 16040927463)) (lf 3162391)) (node (node (lf 3288670225) (lf 7895990184446622285868) (lf 3288670225) (lf 3288670225)) (node (lf 8781587041621250719886) (lf 7453124193896525578252) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507191861423) (lf 9224480056511715786868) (lf 132507191861423) (lf 132507191861423)) (lf 3211591)))) (node (node (node (node (lf 1368215) (lf 3490139) (lf 1368215) (lf 1368215)) (node (lf 133603213615283) (lf 7896134300734210031662) (lf 133603213615283) (lf 133603213615283)) (node (lf 14027399313) (lf 82472901722126) (lf 14027399313) (lf 14027399313)) (lf 1153054011731607728)) (node (node (lf 5436219409) (lf 7526983229984559317008) (lf 5436219409) (lf 5436219409)) (node (lf 12416639145) (lf 9371900864724097204300) (lf 12416639145) (lf 12416639145)) (node (lf 8120901705) (lf 7453223278585886048278) (lf 8120901705) (lf 8120901705)) (lf 9150697582724241866934)) (node (node (lf 10478164998020239958028) (lf 9297933718055750565916) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 17114325167) (lf 1157552657650221078) (lf 17114325167) (lf 17114325167)) (node (lf 8523604055) (lf 909817291930681380) (lf 8523604055) (lf 8523604055)) (lf 9445881521099733975230)) (node (node (lf 7046766629) (lf 7896134291938117009438) (lf 7046766629) (lf 7046766629)) (node (lf 50032947060747) (lf 891810591411847218) (lf 50032947060747) (lf 50032947060747)) (node (lf 136904835915945) (lf 134156391448686) (lf 136904835915945) (lf 136904835915945)) (lf 3178789))) (node (node (node (lf 5033287691) (lf 3457393) (lf 5033287691) (lf 5033287691)) (node (lf 12148170917) (lf 7822347327737772490804) (lf 12148170917) (lf 12148170917)) (node (lf 1744981) (lf 7305658328797149446158) (lf 1744981) (lf 1744981)) (lf 68727597867061)) (node (node (lf 30238650343447) (lf 7600959357463881646096) (lf 30238650343447) (lf 30238650343447)) (node (lf 138001394393267) (lf 9298276023513268551766) (lf 138001394393267) (lf 138001394393267)) (node (lf 67626341195803) (lf 7748434234160559046678) (lf 67626341195803) (lf 67626341195803)) (lf 9445854497302812229816)) (node (node (lf 86441664369572614550798358) (lf 8043618171436002656284) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1515697) (lf 1157559254988521498) (lf 1515697) (lf 1515697)) (node (lf 761945) (lf 7453286337776762372134) (lf 761945) (lf 761945)) (lf 3227907)) (node (node (lf 59927477723173) (lf 7895990182247599030312) (lf 59927477723173) (lf 59927477723173)) (node (lf 7315529805) (lf 1126008769299300422) (lf 7315529805) (lf 7315529805)) (node (lf 909421) (lf 9224317901636362715206) (lf 909421) (lf 909421)) (lf 3162419))) (node (node (node (lf 112711552868493) (lf 3449251) (lf 112711552868493) (lf 112711552868493)) (node (lf 65424633258023) (lf 9371909859828724056118) (lf 65424633258023) (lf 65424633258023)) (node (lf 52232641470535) (lf 137448483930126) (lf 52232641470535) (lf 52232641470535)) (lf 136905641074869)) (node (node (lf 14429905047) (lf 7600842268271616311320) (lf 14429905047) (lf 14429905047)) (node (lf 4094074925) (lf 1157559254048997388) (lf 4094074925) (lf 4094074925)) (node (lf 120410684874907) (lf 9076870023447705403414) (lf 120410684874907) (lf 120410684874907)) (lf 1144052860663513274)) (node (node (lf 1351717) (lf 9372026939125384740892) (lf 1351717) (lf 1351717)) (node (lf 179226167279687) (lf 1125991177113255974) (lf 179226167279687) (lf 179226167279687)) (node (lf 1777825) (lf 135251876560946) (lf 1777825) (lf 1777825)) (lf 3326217)) (node (node (lf 131404458746023) (lf 9371846801737359360040) (lf 131404458746023) (lf 131404458746023)) (node (lf 131405666967755) (lf 141303619682412) (lf 131405666967755) (lf 131405666967755)) (node (lf 1957999) (lf 9076897073632771997770) (lf 1957999) (lf 1957999)) (lf 3408193))) (node (node (node (lf 43433863667727) (lf 3506559) (lf 43433863667727) (lf 43433863667727)) (node (lf 7010591510958326464662) (lf 9298140900131284402234) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164807) (lf 945833994321805326) (lf 135804116164807) (lf 135804116164807)) (lf 1684412239320891446)) (node (node (lf 50031738740763) (lf 6862900449926877265948) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341807) (lf 1098966829294845966) (lf 4228341807) (lf 4228341807)) (node (lf 8389369885) (lf 8781397866791225835556) (lf 8389369885) (lf 8389369885)) (lf 1153060609606975708)) (node (node (lf 161631833489447) (lf 9371765731446508404766) (lf 161631833489447) (lf 161631833489447)) (node (lf 7047094345) (lf 14093918290) (lf 7047094345) (lf 7047094345)) (node (lf 16577847527) (lf 137452510462026) (lf 16577847527) (lf 16577847527)) (lf 3326231)) (node (node (lf 11879702697) (lf 9372026947921477763116) (lf 11879702697) (lf 11879702697)) (node (lf 5436465229) (lf 91268860657676) (lf 5436465229) (lf 5436465229)) (lf 140203773255855) (lf 3195211)))) (node (node (node (node (lf 2751668241) (lf 3440993) (lf 2751668241) (lf 2751668241)) (node (lf 133053390700723) (lf 9371873826633658515502) (lf 133053390700723) (lf 133053390700723)) (node (lf 1522266157846528083) (lf 9002686725987477143566) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 16846332147)) (node (node (lf 936845490254913678) (lf 6420223621556246741008) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 12416622745) (lf 8855401038958056620110) (lf 12416622745) (lf 12416622745)) (node (lf 14564384969) (lf 7748380190965030502422) (lf 14564384969) (lf 14564384969)) (lf 66528440393833)) (node (node (lf 14832345229) (lf 7895990175650529263644) (lf 14832345229) (lf 14832345229)) (node (lf 1056831) (lf 1098966829831716886) (lf 1056831) (lf 1056831)) (node (lf 8523603999) (lf 1125990074984267812) (lf 8523603999) (lf 8523603999)) (lf 1056895)) (node (node (lf 128104984289447) (lf 9371873817837565493278) (lf 128104984289447) (lf 128104984289447)) (node (lf 6107521035) (lf 141299190431794) (lf 6107521035) (lf 6107521035)) (node (lf 136904835899561) (lf 137455329034356) (lf 136904835899561) (lf 136904835899561)) (lf 3326245))) (node (node (node (lf 24740152582155) (lf 3178869) (lf 24740152582155) (lf 24740152582155)) (node (lf 134702591025317) (lf 8855274924974350483510) (lf 134702591025317) (lf 134702591025317)) (node (lf 7852466261) (lf 9002758783581515202574) (lf 7852466261) (lf 7852466261)) (lf 1675407239156768820)) (node (node (lf 1252030385236410391) (lf 9371864802941729341456) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 138001528610971) (lf 9372063014101892137072) (lf 138001528610971) (lf 138001528610971)) (node (lf 67626072629275) (lf 891795196839772182) (lf 67626072629275) (lf 67626072629275)) (lf 8523849851)) (node (node (lf 8191210140627843104918) (lf 9371783744745506291740) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 2105521) (lf 891802896977936420) (lf 2105521) (lf 2105521)) (node (lf 106390194915959185433296928) (lf 9002920926362240368678) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3318163)) (node (node (lf 103915460010125) (lf 7896026211044618059816) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793849485) (lf 1157555959674814538) (lf 121509793849485) (lf 121509793849485)) (node (lf 909387) (lf 1107994367904022598) (lf 909387) (lf 909387)) (lf 3309875))) (node (node (node (lf 112161729937549) (lf 3187075) (lf 112161729937549) (lf 112161729937549)) (node (lf 93696104730989123407855638) (lf 9372080996614564446262) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426781003799) (lf 7453376396575170412558) (lf 65426781003799) (lf 65426781003799)) (lf 134705544077493)) (node (node (lf 14563877015) (lf 9371846792941266337816) (lf 14563877015) (lf 14563877015)) (node (lf 8389107757) (lf 9529729038) (lf 8389107757) (lf 8389107757)) (node (lf 8191345281055680184474) (lf 108861986488346) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2072701)) (node (node (lf 99517413531813) (lf 6862963501421172195358) (lf 99517413531813) (lf 99517413531813)) (node (lf 13893181639) (lf 11946434610) (lf 13893181639) (lf 13893181639)) (node (lf 1892581) (lf 127556637229126) (lf 1892581) (lf 1892581)) (lf 3211535)) (node (node (lf 1071961176731410574) (lf 9150512894450206359592) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 131405532717255) (lf 141304022384748) (lf 131405532717255) (lf 131405532717255)) (node (lf 69826572574767) (lf 1099005860212736104) (lf 69826572574767) (lf 69826572574767)) (lf 3522881))) (node (node (node (lf 11745239183) (lf 9371630615761105649680) (lf 11745239183) (lf 11745239183)) (node (lf 9076653869361651826838) (lf 8855365006862502707272) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571270) (lf 9076842997451894620174) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 140204444672215)) (node (node (lf 10404369013426501148682) (lf 7822131141761518780444) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 4228309023) (lf 1125988427059118094) (lf 4228309023) (lf 4228309023)) (node (lf 14832853149) (lf 111061680865316) (lf 14832853149) (lf 14832853149)) (lf 69827243729007)) (node (node (lf 12282306727) (lf 7822257243650597011486) (lf 12282306727) (lf 12282306727)) (node (lf 128107668906183) (lf 1319020) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577781927) (lf 134154512400466) (lf 16577781927) (lf 16577781927)) (lf 3522841)) (node (node (lf 11879686289) (lf 7379517380278345973806) (lf 11879686289) (lf 11879686289)) (node (lf 7583965261) (lf 115458116829196) (lf 7583965261) (lf 7583965261)) (lf 1144046262788145326) (lf 3359055)))) (node (node (node (node (lf 145138219417616) (lf 3539297) (lf 145138219417616) (lf 145138219417616)) (node (lf 64324987412517) (lf 9371909855430677545006) (lf 64324987412517) (lf 64324987412517)) (node (lf 185823505596499) (lf 90169483231246) (lf 185823505596499) (lf 185823505596499)) (lf 16577880275)) (node (node (lf 14295670937) (lf 7600833256674315042832) (lf 14295670937) (lf 14295670937)) (node (lf 16711622809) (lf 9150666037728258162766) (lf 16711622809) (lf 16711622809)) (node (lf 16711885013) (lf 115458787917846) (lf 16711885013) (lf 16711885013)) (lf 113643749955258445950812216)) (node (node (lf 34636696870935) (lf 6863008536317934354460) (lf 34636696870935) (lf 34636696870935)) (node (lf 1564857) (lf 1125988427595989014) (lf 1564857) (lf 1564857)) (node (lf 14967070879) (lf 111061815083046) (lf 14967070879) (lf 14967070879)) (lf 2105599)) (node (node (lf 8560118009301034123428) (lf 9371909846634584522782) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 119860593524939) (lf 945864784204152902) (lf 119860593524939) (lf 119860593524939)) (node (lf 132506789159081) (lf 8781695112063214223410) (lf 132506789159081) (lf 132506789159081)) (lf 3309863))) (node (node (node (lf 42333143965709) (lf 3211639) (lf 42333143965709) (lf 42333143965709)) (node (lf 9002857885867424759972) (lf 9371846809433940754486) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134705007206611) (lf 108861181181966) (lf 134705007206611) (lf 134705007206611)) (lf 139104664576213)) (node (node (lf 10671562903) (lf 9372080975723843518480) (lf 10671562903) (lf 10671562903)) (node (lf 9224227824150620029082) (lf 1157503178955145228) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 121510733439131) (lf 9076743922658138800150) (lf 121510733439131) (lf 121510733439131)) (lf 68727731871803)) (node (node (lf 270367) (lf 9371864809538799108124) (lf 270367) (lf 270367)) (node (lf 178126521466952) (lf 17248337958) (lf 178126521466952) (lf 178126521466952)) (node (lf 2105567) (lf 9224471006431507546150) (lf 2105567) (lf 2105567)) (lf 3449251)) (node (node (lf 846773498580074636) (lf 7379535391378320605224) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1695823) (lf 1157560358258262098) (lf 1695823) (lf 1695823)) (node (lf 7584194605) (lf 9002956974950468698186) (lf 7584194605) (lf 7584194605)) (lf 3359031))) (node (node (node (lf 17043571204107) (lf 3473789) (lf 17043571204107) (lf 17043571204107)) (node (lf 135802102669479) (lf 8043699252721969889338) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215052822) (lf 9076689875064563744782) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 9150688575524852891828)) (node (node (lf 17044376608779) (lf 9372026936926361485336) (lf 17044376608779) (lf 17044376608779)) (node (lf 16980091067) (lf 891801246435426318) (lf 16980091067) (lf 16980091067)) (node (lf 6241869901) (lf 10335649818) (lf 6241869901) (lf 6241869901)) (lf 68727732019261)) (node (node (lf 125355869667493) (lf 7379481342685233922078) (lf 125355869667493) (lf 125355869667493)) (node (lf 127008023109831) (lf 13288611910) (lf 127008023109831) (lf 127008023109831)) (node (lf 16443580645) (lf 135253218738246) (lf 16443580645) (lf 16443580645)) (lf 3440913)) (node (node (lf 7583703087) (lf 9372026945722454507560) (lf 7583703087) (lf 7583703087)) (node (lf 131405532717199) (lf 1157560360539963508) (lf 131405532717199) (lf 131405532717199)) (node (lf 69826438094895) (lf 1108016358136594540) (lf 69826438094895) (lf 69826438094895)) (lf 3260741))) (node (node (node (lf 13892968591) (lf 6862891436130552741904) (lf 13892968591) (lf 13892968591)) (node (lf 3825655833) (lf 9150548940839411433544) (lf 3825655833) (lf 3825655833)) (node (lf 9076798002144061472918) (lf 1125977980356362254) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 135805995245751)) (node (node (lf 981886983952629915) (lf 9150296715071022415900) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8523341855) (lf 1157516373765963798) (lf 8523341855) (lf 8523341855)) (node (lf 16980353229) (lf 130852890460196) (lf 16980353229) (lf 16980353229)) (lf 115457138711704186634747966)) (node (node (lf 1035927981531660455) (lf 9150422816960100646942) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 127557845983430) (lf 16375513121) (lf 127557845983430) (lf 127557845983430)) (node (lf 66528037642313) (lf 130857453863016) (lf 66528037642313) (lf 66528037642313)) (lf 3375389)) (node (node (lf 1466419) (lf 7600896323561772761134) (lf 1466419) (lf 1466419)) (node (lf 14027448525) (lf 134149814779916) (lf 14027448525) (lf 14027448525)) (lf 62129856913457) (lf 3277139))))) (node (node (node (node (node (lf 1237135) (lf 3359063) (lf 1237135) (lf 1237135)) (node (lf 168229171806259) (lf 8855337970971087274030) (lf 168229171806259) (lf 168229171806259)) (node (lf 16174948557) (lf 8560199054298754662412) (lf 16174948557) (lf 16174948557)) (lf 132507192074417)) (node (node (lf 3288473615) (lf 6346391609265000529936) (lf 3288473615) (lf 3288473615)) (node (lf 8120639529) (lf 9298276015816687157320) (lf 8120639529) (lf 8120639529)) (node (lf 5973401625) (lf 84672461881366) (lf 5973401625) (lf 5973401625)) (lf 9372063017957968363734)) (node (node (lf 10478020867438799962124) (lf 9371702679952213475356) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12819292335) (lf 891801246972297238) (lf 12819292335) (lf 12819292335)) (node (lf 8523604059) (lf 7453376408669798318116) (lf 8523604059) (lf 8523604059)) (lf 140204578824415)) (node (node (lf 57727649128487) (lf 9150485867354883948574) (lf 57727649128487) (lf 57727649128487)) (node (lf 5302231115) (lf 17248993398) (lf 5302231115) (lf 5302231115)) (node (lf 1621357445551554600) (lf 16375513196) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3359007))) (node (node (node (lf 1812045835) (lf 3285391) (lf 1812045835) (lf 1812045835)) (node (lf 134702591025331) (lf 9371765743541136310324) (lf 134702591025331) (lf 134702591025331)) (node (lf 133055269994707) (lf 8781388847497343172622) (lf 133055269994707) (lf 133055269994707)) (lf 9224480056519836713138)) (node (node (lf 14228553884) (lf 7896026197850478526480) (lf 14228553884) (lf 14228553884)) (node (lf 67624193450011) (lf 9372062998708729348180) (lf 67624193450011) (lf 67624193450011)) (node (lf 67626206978075) (lf 135249997512726) (lf 67626206978075) (lf 67626206978075)) (lf 136905775456441)) (node (node (lf 34636696838159) (lf 7600896313666168111132) (lf 34636696838159) (lf 34636696838159)) (node (lf 1548465) (lf 17248239642) (lf 1548465) (lf 1548465)) (node (lf 14966972575) (lf 134151559610406) (lf 14966972575) (lf 14966972575)) (lf 3187075)) (node (node (lf 1417261) (lf 9372026940224896368670) (lf 1417261) (lf 1417261)) (node (lf 7315497035) (lf 1071965573770756166) (lf 7315497035) (lf 7315497035)) (node (lf 9150634525732254580904) (lf 8781560015069509140550) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3359023))) (node (node (node (lf 9887797121271134789642) (lf 3375481) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 34638307680295) (lf 9371900852629469298742) (lf 34638307680295) (lf 34638307680295)) (node (lf 1098999269854716114) (lf 130851414065166) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 139104933028021)) (node (node (lf 118209782161559) (lf 6862900447727854010392) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094124077) (lf 10805673996) (lf 4094124077) (lf 4094124077)) (node (lf 138003676356811) (lf 1098960780235997206) (lf 138003676356811) (lf 138003676356811)) (lf 140204578857147)) (node (node (lf 1319069) (lf 9150566931048665137180) (lf 1319069) (lf 1319069)) (node (lf 47834058006599) (lf 1071947981584711718) (lf 47834058006599) (lf 47834058006599)) (node (lf 1810593) (lf 11946262578) (lf 1810593) (lf 1810593)) (lf 3211529)) (node (node (lf 11142328850567662002190) (lf 7896107275837910876200) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 100949364644900102929465414) (lf 1126027460996972648) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727060930605) (lf 1071967769371443274) (lf 68727060930605) (lf 68727060930605)) (lf 3506491))) (node (node (node (lf 25840603750411) (lf 3408255) (lf 25840603750411) (lf 25840603750411)) (node (lf 135802505322663) (lf 8043744288718243676218) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804250415255) (lf 8781559984283183562766) (lf 135804250415255) (lf 135804250415255)) (lf 66528440148023)) (node (node (lf 50031738724379) (lf 6420178592157042720796) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091053) (lf 88520216379406) (lf 16980091053) (lf 16980091053)) (node (lf 6241820701) (lf 8560181047596826542106) (lf 6241820701) (lf 6241820701)) (lf 114852675792889672121417788)) (node (node (lf 1324087980348211239) (lf 6863008537417445982238) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 7047028807) (lf 17248632906) (lf 7047028807) (lf 7047028807)) (node (lf 16577798375) (lf 130855440597066) (lf 16577798375) (lf 16577798375)) (lf 3211543)) (node (node (lf 7583703081) (lf 9371765739143089799212) (lf 7583703081) (lf 7583703081)) (node (lf 8781650092566125297806) (lf 82472767504396) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 140203773452495) (lf 3260743)))) (node (node (node (node (lf 1630359) (lf 3318163) (lf 1630359) (lf 1630359)) (node (lf 1089973376620331187) (lf 8855364992568851546158) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 16174948497) (lf 7453160223793056235534) (lf 16174948497) (lf 16174948497)) (lf 9445818464106941382832)) (node (node (lf 82209907429036952849072140) (lf 7895918111459421437968) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416639129) (lf 9372026965513663807564) (lf 12416639129) (lf 12416639129)) (node (lf 5973286937) (lf 738672809508896790) (lf 5973286937) (lf 5973286937)) (lf 9372063017957162926262)) (node (node (lf 10537361549) (lf 6715398554930970476572) (lf 10537361549) (lf 10537361549)) (node (lf 516157) (lf 88520753250326) (lf 516157) (lf 516157)) (node (lf 6376054815) (lf 8560235096289913225252) (lf 6376054815) (lf 6376054815)) (lf 9445881521099197104318)) (node (node (lf 97318121824421) (lf 8043708244528061857822) (lf 97318121824421) (lf 97318121824421)) (node (lf 5167996939) (lf 1157533967831318578) (lf 5167996939) (lf 5167996939)) (node (lf 128108608430249) (lf 135255903092846) (lf 128108608430249) (lf 128108608430249)) (lf 3195173))) (node (node (node (lf 5033385995) (lf 3482023) (lf 5033385995) (lf 5033385995)) (node (lf 134702322573477) (lf 9372026952319524274228) (lf 134702322573477) (lf 134702322573477)) (node (lf 5973385299) (lf 7453232281387094294542) (lf 5973385299) (lf 5973385299)) (lf 66528305913909)) (node (node (lf 47830836387863) (lf 7896107262643771342864) (lf 47830836387863) (lf 47830836387863)) (node (lf 138001394393243) (lf 9372081014206750490710) (lf 138001394393243) (lf 138001394393243)) (node (lf 67626072694859) (lf 801723204292198422) (lf 67626072694859) (lf 67626072694859)) (lf 9445854497302006923448)) (node (node (lf 86441664369572614550798350) (lf 8855274910680699322396) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1515681) (lf 11006148641) (lf 1515681) (lf 1515681)) (node (lf 761937) (lf 7453376409769309945894) (lf 761937) (lf 761937)) (lf 3260675)) (node (node (lf 59926403915789) (lf 8855220874082240544808) (lf 59926403915789) (lf 59926403915789)) (node (lf 7315496973) (lf 1157562556476244038) (lf 7315496973) (lf 7315496973)) (node (lf 1007725) (lf 8781695123058330501190) (lf 1007725) (lf 1007725)) (lf 3195187))) (node (node (node (lf 112711552966797) (lf 3473785) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424633258007) (lf 9150666024534118629430) (lf 65424633258007) (lf 65424633258007)) (node (lf 52232641470487) (lf 7453286324582622838798) (lf 52232641470487) (lf 52232641470487)) (lf 139104664461525)) (node (node (lf 963870386419859607) (lf 9371765728147973521432) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 4094074909) (lf 1157507577135939598) (lf 4094074909) (lf 4094074909)) (node (lf 138003407855771) (lf 90170288537626) (lf 138003407855771) (lf 138003407855771)) (lf 1144052860663316666)) (node (node (lf 160531650773029) (lf 6862945487022662680606) (lf 160531650773029) (lf 160531650773029)) (node (lf 179226167328839) (lf 1157562554328760358) (lf 179226167328839) (lf 179226167328839)) (node (lf 2105553) (lf 137450899849266) (lf 2105553) (lf 2105553)) (lf 3178765)) (node (node (lf 131404458745999) (lf 9371864816135868874792) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912858300559) (lf 135250735710316) (lf 114912858300559) (lf 114912858300559)) (node (lf 8523751535) (lf 9224471026222716846154) (lf 8523751535) (lf 8523751535)) (lf 3440961))) (node (node (node (lf 9961593097067841052682) (lf 3539327) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 9076653869361651925158) (lf 9371927876426256826426) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 118211661586583) (lf 9002956941965119864846) (lf 118211661586583) (lf 118211661586583)) (lf 1684415537855774774)) (node (node (lf 50031738707979) (lf 7379409283991684235292) (lf 50031738707979) (lf 50031738707979)) (node (lf 4228341791) (lf 1157559254183215118) (lf 4228341791) (lf 4228341791)) (node (lf 14832853205) (lf 9224119724561060380708) (lf 14832853205) (lf 14832853205)) (lf 1153060609606779068)) (node (node (lf 161631833538599) (lf 7379535385880762466334) (lf 161631833538599) (lf 161631833538599)) (node (lf 663625) (lf 17248698450) (lf 663625) (lf 663625)) (node (lf 16040911047) (lf 127557442535506) (lf 16040911047) (lf 16040911047)) (lf 3408153)) (node (node (lf 11879702673) (lf 9372080991117006307372) (lf 11879702673) (lf 11879702673)) (node (lf 5436465225) (lf 97865930522636) (lf 5436465225) (lf 5436465225)) (lf 1144046262788341966) (lf 3342667)))) (node (node (node (node (lf 4899151889) (lf 3473761) (lf 4899151889) (lf 4899151889)) (node (lf 1482805) (lf 8855401021365870575662) (lf 1482805) (lf 1482805)) (node (lf 1522266157846528083) (lf 9224047654872394416142) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 16443662547)) (node (node (lf 936845490254913676) (lf 8043537100045640073232) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 16711622837) (lf 9150548944137946316878) (lf 16711622837) (lf 16711622837)) (node (lf 16711885015) (lf 97866601611286) (lf 16711885015) (lf 16711885015)) (lf 66528440393817)) (node (node (lf 8117414157133615939724) (lf 8043564128240474112028) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 466993) (lf 1157559254720086038) (lf 466993) (lf 466993)) (node (lf 14967070935) (lf 9224480012531250675748) (lf 14967070935) (lf 14967070935)) (lf 1056893)) (node (node (lf 128104984289445) (lf 8043735266125826129950) (lf 128104984289445) (lf 128104984289445)) (node (lf 12175256455500821782538) (lf 1157560356110778418) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 128108474212521) (lf 137455463252086) (lf 128108474212521) (lf 128108474212521)) (lf 3162407))) (node (node (node (lf 42332338626571) (lf 3277173) (lf 42332338626571) (lf 42332338626571)) (node (lf 12685058213) (lf 9150422830154240180278) (lf 12685058213) (lf 12685058213)) (node (lf 12544308438262711230546) (lf 9076545759876487626766) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 1675405039931916340)) (node (node (lf 1252047977422454807) (lf 7896134284241535614992) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 138001260109979) (lf 9372081028500401651824) (lf 138001260109979) (lf 138001260109979)) (node (lf 104576584825608357357895706) (lf 8781541974282720559126) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 69827377979483)) (node (node (lf 8191210140627843104910) (lf 8043681221830785957916) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 2105505) (lf 1157552658589745188) (lf 2105505) (lf 2105505)) (node (lf 1827037) (lf 9076707902657212792870) (lf 1827037) (lf 1827037)) (lf 3326211)) (node (node (lf 846773498580074636) (lf 8855256902879259574312) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 120960239378634) (lf 1157560357721391178) (lf 120960239378634) (lf 120960239378634)) (node (lf 1007691) (lf 9003083073541012045894) (lf 1007691) (lf 1007691)) (lf 3326259))) (node (node (node (lf 112161730035853) (lf 3219847) (lf 112161730035853) (lf 112161730035853)) (node (lf 93696104730989123407757334) (lf 8043681238323460374586) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65427317907527) (lf 7748524301755060109326) (lf 65427317907527) (lf 65427317907527)) (lf 9298276040563618513108)) (node (node (lf 14564139161) (lf 9371864807339775852568) (lf 14564139161) (lf 14564139161)) (node (lf 8389107741) (lf 10805690382) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956933029675162) (lf 111061009776666) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 68727732084845)) (node (node (lf 125905692598437) (lf 7527046288075924013086) (lf 125905692598437) (lf 125905692598437)) (node (lf 127008023060679) (lf 17248436274) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990885) (lf 13288439878) (lf 1990885) (lf 1990885)) (lf 3244303)) (node (node (lf 8781505959783715618958) (lf 8855401018067335692328) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 113813078204559) (lf 1157559260625666158) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856700463) (lf 9003083092232709718120) (lf 62129856700463) (lf 62129856700463)) (lf 3547567))) (node (node (node (lf 13892722831) (lf 5829873768000938803216) (lf 13892722831) (lf 13892722831)) (node (lf 9076653868811560468630) (lf 9150512912042392404040) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191327264458147414166) (lf 1071934784022609934) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 140204444672183)) (node (node (lf 120409073885339) (lf 7895918118056491204636) (lf 120409073885339) (lf 120409073885339)) (node (lf 8523341879) (lf 1157509776696098838) (lf 8523341879) (lf 8523341879)) (node (lf 14832804045) (lf 115459727441956) (lf 14832804045) (lf 14832804045)) (lf 69827243663423)) (node (node (lf 127005875314855) (lf 7896044219945569435678) (lf 127005875314855) (lf 127005875314855)) (node (lf 1044953874766045382) (lf 2105452) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 15503777959) (lf 135254024044626) (lf 15503777959) (lf 15503777959)) (lf 3195163)) (node (node (lf 16174686381) (lf 7600878309163263246382) (lf 16174686381) (lf 16174686381)) (node (lf 7583965257) (lf 127552744914956) (lf 7583965257) (lf 7583965257)) (lf 1144045712428351662) (lf 3162451)))) (node (node (node (node (lf 145140366901264) (lf 3178857) (lf 145140366901264) (lf 145140366901264)) (node (lf 11363716799950966136882) (lf 9150666020136072118318) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 120410953392339) (lf 7305649321597894688782) (lf 120410953392339) (lf 120410953392339)) (lf 16577880243)) (node (node (lf 14295670941) (lf 7895981161854204739600) (lf 14295670941) (lf 14295670941)) (node (lf 1531963) (lf 9372026966613175435342) (lf 1531963) (lf 1531963)) (node (lf 14564368537) (lf 127553416003606) (lf 14564368537) (lf 14564368537)) (lf 113643749955258445145505848)) (node (node (lf 52228882915351) (lf 7896026204447548293148) (lf 52228882915351) (lf 52228882915351)) (node (lf 1564849) (lf 1157562553255018518) (lf 1564849) (lf 1564849)) (node (lf 14967038159) (lf 115459861659686) (lf 14967038159) (lf 14967038159)) (lf 2105597)) (node (node (lf 1044931881915957412) (lf 8855419026968287068190) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 13826097355) (lf 1157540566243360838) (lf 13826097355) (lf 13826097355)) (node (lf 136904835670185) (lf 1071954575231909938) (lf 136904835670185) (lf 136904835670185)) (lf 3326247))) (node (node (node (lf 42334217707533) (lf 3252619) (lf 42334217707533) (lf 42334217707533)) (node (lf 1499191) (lf 9371864823832450269238) (lf 1499191) (lf 1499191)) (node (lf 14832804051) (lf 111060204470286) (lf 14832804051) (lf 14832804051)) (lf 139104664576181)) (node (node (lf 100615985504407) (lf 5829873772398985314328) (lf 100615985504407) (lf 100615985504407)) (node (lf 1126004373065261210) (lf 1157507577001721868) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 138003542139083) (lf 1044917584170647574) (lf 138003542139083) (lf 138003542139083)) (lf 8523833435)) (node (node (lf 270365) (lf 8043708243428550230044) (lf 270365) (lf 270365)) (node (lf 21743894600) (lf 1157522971909570598) (lf 21743894600) (lf 21743894600)) (node (lf 1826977) (lf 108863597101106) (lf 1826977) (lf 1826977)) (lf 3482023)) (node (node (lf 1433647) (lf 8043618178033072422952) (lf 1433647) (lf 1433647)) (node (lf 61028197556295) (lf 141302814310504) (lf 61028197556295) (lf 61028197556295)) (node (lf 8389501005) (lf 9076743951245441122378) (lf 8389501005) (lf 8389501005)) (lf 3522871))) (node (node (node (lf 43431850270731) (lf 3506557) (lf 43431850270731) (lf 43431850270731)) (node (lf 105015642841255) (lf 8043708259921224646714) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311441748167) (lf 9224263827654508593166) (lf 119311441748167) (lf 119311441748167)) (lf 9298276040562678857908)) (node (node (lf 32437673631771) (lf 9372062965723380514840) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685058221) (lf 891790800202547214) (lf 12685058221) (lf 12685058221)) (node (lf 8389369947) (lf 130852219371546) (lf 8389369947) (lf 8389369947)) (lf 68727329366109)) (node (node (lf 125356406538405) (lf 7600842271570151194654) (lf 125356406538405) (lf 125356406538405)) (node (lf 14430101703) (lf 17248600134) (lf 14430101703) (lf 14430101703)) (node (lf 15638241445) (lf 137452242026566) (lf 15638241445) (lf 15638241445)) (lf 3457297)) (node (node (lf 3288703017) (lf 9372062974519473537064) (lf 3288703017) (lf 3288703017)) (node (lf 131406606491847) (lf 1126035157578367094) (lf 131406606491847) (lf 131406606491847)) (node (lf 140203907735783) (lf 1126030756914511980) (lf 140203907735783) (lf 140203907735783)) (lf 3293509))) (node (node (node (lf 927837191354318991) (lf 7600761199080276983824) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8120639543) (lf 9371909869724328706120) (lf 8120639543) (lf 8120639543)) (node (lf 9076798001593970114710) (lf 9224443971639603740686) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 140204310323415)) (node (node (lf 119859250954395) (lf 9297870667660967264284) (lf 119859250954395) (lf 119859250954395)) (node (lf 12819325111) (lf 10066599958) (lf 12819325111) (lf 12819325111)) (node (lf 14832738461) (lf 134151425392676) (lf 14832738461) (lf 14832738461)) (lf 115457138711704186634616894)) (node (node (lf 1384489) (lf 9297996769550045495326) (lf 1384489) (lf 1384489)) (node (lf 1044953874766045382) (lf 16375881844) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 66528037642281) (lf 134155988795496) (lf 66528037642281) (lf 66528037642281)) (lf 3391773)) (node (node (lf 32439284441139) (lf 8043618181331607306286) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027448521) (lf 135249326424076) (lf 14027448521) (lf 14027448521)) (lf 111225898279995991998988336) (lf 3293523))))) (node (node (node (node (node (lf 1368207) (lf 3424599) (lf 1368207) (lf 1368207)) (node (lf 102816619602099) (lf 9150485876150976970798) (lf 102816619602099) (lf 102816619602099)) (node (lf 14027432081) (lf 6051207674188580175886) (lf 14027432081) (lf 14027432081)) (lf 132507191877809)) (node (node (lf 5435957263) (lf 6862900443329807499280) (lf 5435957263) (lf 5435957263)) (node (lf 8120639513) (lf 9372062992111659581512) (lf 8120639513) (lf 8120639513)) (node (lf 8120901717) (lf 90170020102166) (lf 8120901717) (lf 8120901717)) (lf 9372063017957968363702)) (node (node (lf 10478164998020239958042) (lf 6862963500321660567580) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12819292319) (lf 1157536164975558678) (lf 12819292319) (lf 12819292319)) (node (lf 6376087583) (lf 9076689887159191650340) (lf 6376087583) (lf 6376087583)) (lf 140204578824383)) (node (node (lf 57728185999399) (lf 8043699237328807100446) (lf 57728185999399) (lf 57728185999399)) (node (lf 43435877294091) (lf 16778535034) (lf 43435877294091) (lf 43435877294091)) (node (lf 1621361843598065704) (lf 16509747308) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3408159))) (node (node (node (lf 5033271307) (lf 3408241) (lf 5033271307) (lf 5033271307)) (node (lf 103915996995749) (lf 8043618184630142189620) (lf 103915996995749) (lf 103915996995749)) (node (lf 133055538430163) (lf 9224110705267177717774) (lf 133055538430163) (lf 133055538430163)) (lf 2007157)) (node (node (lf 116560313417880) (lf 9371765723749927010320) (lf 116560313417880) (lf 116560313417880)) (node (lf 67623924949019) (lf 9150666042126304673878) (lf 67623924949019) (lf 67623924949019)) (node (lf 52232909905947) (lf 137449020801046) (lf 52232909905947) (lf 52232909905947)) (lf 136905641238745)) (node (node (lf 52231030431767) (lf 7822257242551085383708) (lf 52231030431767) (lf 52231030431767)) (node (lf 1548449) (lf 1157522971104264218) (lf 1548449) (lf 1548449)) (node (lf 778329) (lf 135251071254566) (lf 778329) (lf 778329)) (lf 3195139)) (node (node (lf 26941055082509) (lf 9372080983420424912926) (lf 26941055082509) (lf 26941055082509)) (node (lf 5167996941) (lf 1157555959406379078) (lf 5167996941) (lf 5167996941)) (node (lf 9150666052579047833768) (lf 9002920943954426413126) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3457327))) (node (node (node (lf 95118293082253) (lf 3408249) (lf 95118293082253) (lf 95118293082253)) (node (lf 34638307680279) (lf 8855401025763917086774) (lf 34638307680279) (lf 34638307680279)) (node (lf 1761367) (lf 134149948997646) (lf 1761367) (lf 1761367)) (lf 136905641205973)) (node (node (lf 12282224791) (lf 8043492068447412797464) (lf 12282224791) (lf 12282224791)) (node (lf 4094124061) (lf 891801246301208588) (lf 4094124061) (lf 4094124061)) (node (lf 122610245001371) (lf 1107967979624955926) (lf 122610245001371) (lf 122610245001371)) (lf 140204578660539)) (node (node (lf 1319065) (lf 9298140883638609985564) (lf 1319065) (lf 1319065)) (node (lf 1468220762757857351) (lf 1157555957258895398) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1777873) (lf 130853829984306) (lf 1777873) (lf 1777873)) (lf 3260681)) (node (node (lf 91277957943850287122137102) (lf 8855337967672552390696) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100949364644900102929432590) (lf 1157562558757945448) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129722466349) (lf 1098989367538319434) (lf 62129722466349) (lf 62129722466349)) (lf 3350935))) (node (node (node (lf 43432789794827) (lf 3441023) (lf 43432789794827) (lf 43432789794827)) (node (lf 135802505322647) (lf 8855419042361449857082) (lf 135802505322647) (lf 135802505322647)) (node (lf 122609976631495) (lf 9002920913168100835342) (lf 122609976631495) (lf 122609976631495)) (lf 69826975031351)) (node (node (lf 32437673615371) (lf 6641539521041959993372) (lf 32437673615371) (lf 32437673615371)) (node (lf 16980091037) (lf 141296774512654) (lf 16980091037) (lf 16980091037)) (node (lf 8389369933) (lf 8560235090792355086362) (lf 8389369933) (lf 8389369933)) (lf 114852675792886373586534460)) (node (node (lf 1324087980348211239) (lf 7379517371482252951582) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 598087) (lf 14093533217) (lf 598087) (lf 598087)) (node (lf 15638257863) (lf 134153975529546) (lf 15638257863) (lf 15638257863)) (lf 3277079)) (node (node (lf 7583703057) (lf 8043618180232095678508) (lf 7583703057) (lf 7583703057)) (node (lf 8781650092566125265038) (lf 84671790792716) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 140203773452463) (lf 3293511)))) (node (node (node (node (lf 1630375) (lf 3375457) (lf 1630375) (lf 1630375)) (node (lf 133053122248883) (lf 9150512897748741242926) (lf 133053122248883) (lf 133053122248883)) (node (lf 1728595) (lf 7748308128972945932302) (lf 1728595) (lf 1728595)) (lf 1153054011328954544)) (node (node (lf 114908697059469) (lf 8043492064049366286352) (lf 114908697059469) (lf 114908697059469)) (node (lf 16711622839) (lf 9372062994310682837068) (lf 16711622839) (lf 16711622839)) (node (lf 8120901657) (lf 9224110709665224228886) (lf 8120901657) (lf 8120901657)) (lf 9372058511608756486326)) (node (node (lf 121506572230797) (lf 6862972507520915324956) (lf 121506572230797) (lf 121506572230797)) (node (lf 516153) (lf 141297311383574) (lf 516153) (lf 516153)) (node (lf 8523604047) (lf 9224317882944665042980) (lf 8523604047) (lf 8523604047)) (lf 9445881518900173848766)) (node (node (lf 101716168335525) (lf 8855364983772758523934) (lf 101716168335525) (lf 101716168335525)) (node (lf 6107553867) (lf 1157540564901183538) (lf 6107553867) (lf 6107553867)) (node (lf 132506789388489) (lf 137454926381166) (lf 132506789388489) (lf 132506789388489)) (lf 3260709))) (node (node (node (lf 1155085) (lf 3506545) (lf 1155085) (lf 1155085)) (node (lf 16443154611) (lf 7896044233139708969014) (lf 16443154611) (lf 16443154611)) (node (lf 6241820755) (lf 7748380186566983991310) (lf 6241820755) (lf 6241820755)) (lf 68727329169461)) (node (node (lf 47832447000599) (lf 9150485859658302554128) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015911276699) (lf 9372026973210245202010) (lf 105015911276699) (lf 105015911276699)) (node (lf 50033349713947) (lf 7453376400973216923670) (lf 50033349713947) (lf 50033349713947)) (lf 9445854496202495295672)) (node (node (lf 86441664369572614550765582) (lf 9150422815860589019164) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 2105529) (lf 11007172644) (lf 2105529) (lf 2105529)) (node (lf 1056857) (lf 891803992932794406) (lf 1056857) (lf 1056857)) (lf 3285391)) (node (node (lf 11068532865974057410572) (lf 9150368779262130241576) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 100344827939109294114947084) (lf 1044946175029739594) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 893003) (lf 9003056051943247773766) (lf 893003) (lf 893003)) (lf 3227955))) (node (node (node (lf 94568470151309) (lf 3506553) (lf 94568470151309) (lf 94568470151309)) (node (lf 34638307581975) (lf 9372026953419035902006) (lf 34638307581975) (lf 34638307581975)) (node (lf 65426781003847) (lf 801718806245687310) (lf 65426781003847) (lf 65426781003847)) (lf 139104664461493)) (node (node (lf 1253401) (lf 8043618169236979400728) (lf 1253401) (lf 1253401)) (node (lf 8389107765) (lf 738678859104550926) (lf 8389107765) (lf 8389107765)) (node (lf 138003407790235) (lf 91269800181786) (lf 138003407790235) (lf 138003407790235)) (lf 1135045111048782010)) (node (node (lf 160532187643941) (lf 8043537107742221467678) (lf 160532187643941) (lf 160532187643941)) (node (lf 118211393167559) (lf 11945787425) (lf 118211393167559) (lf 118211393167559)) (node (lf 1712289) (lf 111063962566726) (lf 1712289) (lf 1712289)) (lf 3244301)) (node (node (lf 855780697969049742) (lf 7896134297435675148328) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 131405666967751) (lf 141303753916524) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584211023) (lf 9224480037820018114642) (lf 7584211023) (lf 7584211023)) (lf 3473729))) (node (node (node (lf 9961593105863934074890) (lf 7600743184681767469072) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 9076653869361651925142) (lf 9150666026733141884986) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116164759) (lf 9076743918260092289038) (lf 135804116164759) (lf 135804116164759)) (lf 136905775538391)) (node (node (lf 10404224882845128286218) (lf 7526983236581629083676) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 8523341883) (lf 1107974028549603342) (lf 8523341883) (lf 8523341883)) (node (lf 14832853197) (lf 97867541135396) (lf 14832853197) (lf 14832853197)) (lf 1153060609204125884)) (node (node (lf 100617059377319) (lf 7527109338470707314718) (lf 100617059377319) (lf 100617059377319)) (node (lf 860233) (lf 15570575464) (lf 860233) (lf 860233)) (node (lf 16040911015) (lf 14093746258) (lf 16040911015) (lf 16040911015)) (lf 3424537)) (node (node (lf 16174686383) (lf 7600869301964008489006) (lf 16174686383) (lf 16174686383)) (node (lf 5436465169) (lf 108861046964236) (lf 5436465169) (lf 5436465169)) (lf 1144046262788341934) (lf 3457357)))) (node (node (node (node (lf 4899282961) (lf 3490145) (lf 4899282961) (lf 4899282961)) (node (lf 31339638579237) (lf 9150548926545760272430) (lf 31339638579237) (lf 31339638579237)) (node (lf 185823237144659) (lf 84671925010446) (lf 185823237144659) (lf 185823237144659)) (lf 16443662515)) (node (node (lf 12147990681) (lf 9150341744470226436112) (lf 12147990681) (lf 12147990681)) (node (lf 12416524441) (lf 9371909873022863589454) (lf 12416524441) (lf 12416524441)) (node (lf 14564384921) (lf 108861718052886) (lf 14564384921) (lf 14564384921)) (lf 66528440393785)) (node (node (lf 1302559) (lf 6862999529118679597084) (lf 1302559) (lf 1302559)) (node (lf 96718788214909369626001440) (lf 1107974029086474262) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070927) (lf 97867675353126) (lf 14967070927) (lf 14967070927)) (lf 1056889)) (node (node (lf 128105521160357) (lf 8043744273325080887326) (lf 128105521160357) (lf 128105521160357)) (node (lf 120410416455883) (lf 1157562555134066738) (lf 120410416455883) (lf 120410416455883)) (node (lf 136905372803273) (lf 7748542335944778924082) (lf 136905372803273) (lf 136905372803273)) (lf 3211559))) (node (node (node (lf 42334217674763) (lf 3309941) (lf 42334217674763) (lf 42334217674763)) (node (lf 134702859460773) (lf 8855337975369133785142) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704738771155) (lf 9224119712466432475150) (lf 134704738771155) (lf 134704738771155)) (lf 1675407238955171892)) (node (node (lf 1252047979033067543) (lf 9372026932528314974224) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 855787295844221082) (lf 9372081032898448162936) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 121510733439179) (lf 9002920917566147346454) (lf 121510733439179) (lf 121510733439179)) (lf 69827377979451)) (node (node (lf 8191210140627843072142) (lf 9371846795140289593372) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9445588753034933305504) (lf 11140382753) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1827033) (lf 9224281855247157641254) (lf 1827033) (lf 1827033)) (lf 3350935)) (node (node (lf 103365905588388) (lf 9150404808059149271080) (lf 103365905588388) (lf 103365905588388)) (node (lf 990906280989769868) (lf 1157552661676752978) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8389533805) (lf 9076870049835984470086) (lf 8389533805) (lf 8389533805)) (lf 3391797))) (node (node (node (lf 918828892453732493) (lf 3391869) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 101717107957927) (lf 8855337977568157040698) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426780905495) (lf 891790798793261070) (lf 65426780905495) (lf 65426780905495)) (lf 9298276040563618513076)) (node (node (lf 972878685320454294) (lf 8855401009271242670104) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12685107381) (lf 17248141326) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956933029609626) (lf 115459056353306) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 68727732084797)) (node (node (lf 125906229502117) (lf 8043555122140730982430) (lf 125906229502117) (lf 125906229502117)) (node (lf 14430052551) (lf 13288128545) (lf 14430052551) (lf 14430052551)) (node (lf 1990887) (lf 130855172161606) (lf 1990887) (lf 1990887)) (lf 3375377)) (node (node (lf 3288719405) (lf 9150548923247225389096) (lf 3288719405) (lf 3288719405)) (node (lf 131406606491851) (lf 1157560360137310318) (lf 131406606491851) (lf 131406606491851)) (node (lf 8523735087) (lf 9076870068527682142312) (lf 8523735087) (lf 8523735087)) (lf 3178821))) (node (node (node (lf 113811198713999) (lf 6198808649475800924176) (lf 113811198713999) (lf 113811198713999)) (node (lf 3825655861) (lf 9371873840927309676616) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061571222) (lf 1098956382189486094) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 136905775308983)) (node (node (lf 102265185861787) (lf 8043492070646436053020) (lf 102265185861787) (lf 102265185861787)) (node (lf 4228243487) (lf 738678859641421846) (lf 4228243487) (lf 4228243487)) (node (lf 16980353237) (lf 127554355527716) (lf 16980353237) (lf 16980353237)) (lf 69826975227999)) (node (node (lf 15503532199) (lf 8043618172535514284062) (lf 15503532199) (lf 15503532199)) (node (lf 118761216090310) (lf 15973228654) (lf 118761216090310) (lf 118761216090310)) (node (lf 9076870068535266164902) (lf 137453047332946) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3244315)) (node (node (lf 16174686377) (lf 7896026214343152943150) (lf 16174686377) (lf 16174686377)) (node (lf 5436416017) (lf 9396125708) (lf 5436416017) (lf 5436416017)) (lf 1974385) (lf 3195219)))) (node (node (node (node (lf 145140367032336) (lf 3211625) (lf 145140367032336) (lf 145140367032336)) (node (lf 11363716799950966136868) (lf 9372026949020989390894) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 133605361361107) (lf 7453223274187839537166) (lf 133605361361107) (lf 133605361361107)) (lf 16846315731)) (node (node (lf 12080873624) (lf 7379481334988652527632) (lf 12080873624) (lf 12080873624)) (node (lf 33539064487963) (lf 9372081009808703979598) (lf 33539064487963) (lf 33539064487963)) (node (lf 14564270233) (lf 10067214358) (lf 14564270233) (lf 14564270233)) (lf 113643749955257345633878072)) (node (node (lf 34636696870927) (lf 8043600157037493141532) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564833) (lf 10335035418) (lf 1564833) (lf 1564833)) (node (lf 17114587351) (lf 127554489745446) (lf 17114587351) (lf 17114587351)) (lf 2105593)) (node (node (lf 1044936279962468516) (lf 9150566932148176764958) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14631403723) (lf 1044943976006484038) (lf 14631403723) (lf 14631403723)) (node (lf 9150666052579048063176) (lf 1098976173398786098) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3391789))) (node (node (node (lf 42334217805837) (lf 3277175) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339772796967) (lf 7896134305132256542774) (lf 31339772796967) (lf 31339772796967)) (node (lf 16443416787) (lf 115458251046926) (lf 16443416787) (lf 16443416787)) (lf 134706483601589)) (node (node (lf 118208171548823) (lf 6862891440528599253016) (lf 118208171548823) (lf 118208171548823)) (node (lf 1126003273486450842) (lf 1157509776025010188) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 121510733373595) (lf 8781695096670051434518) (lf 121510733373595) (lf 121510733373595)) (lf 69827243499579)) (node (node (lf 270361) (lf 8043735265026314502172) (lf 270361) (lf 270361)) (node (lf 21743960136) (lf 891803996489564198) (lf 21743960136) (lf 21743960136)) (node (lf 1810649) (lf 111062620389426) (lf 1810649) (lf 1810649)) (lf 3514795)) (node (node (lf 34637770711055) (lf 8855274917277769089064) (lf 34637770711055) (lf 34637770711055)) (node (lf 43435743043599) (lf 1157555961688080488) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389500973) (lf 1044946171472969802) (lf 8389500973) (lf 8389500973)) (lf 3391803))) (node (node (node (lf 25840603766799) (lf 3539325) (lf 25840603766799) (lf 25840603766799)) (node (lf 135802505322675) (lf 8855364999165921312826) (lf 135802505322675) (lf 135802505322675)) (node (lf 135804250415315) (lf 7748542316153569624078) (lf 135804250415315) (lf 135804250415315)) (lf 2023543)) (node (node (lf 50029859676187) (lf 9372080980121890029592) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685058205) (lf 1157536164438687758) (lf 12685058205) (lf 12685058205)) (node (lf 6241869853) (lf 134150754304026) (lf 6241869853) (lf 6241869853)) (lf 68727329366077)) (node (node (lf 125356406571173) (lf 8043564129339985739806) (lf 125356406571173) (lf 125356406571173)) (node (lf 1035945575865450695) (lf 13556596769) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16443547813) (lf 115462277578826) (lf 16443547813) (lf 16443547813)) (lf 3490065)) (node (node (lf 3288702993) (lf 9372080988917983051816) (lf 3288702993) (lf 3288702993)) (node (lf 8781650092566125297862) (lf 1157562559697469558) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203907735759) (lf 1126035154961088620) (lf 140203907735759) (lf 140203907735759)) (lf 3342661))) (node (node (node (lf 1187857) (lf 7895909104260166680592) (lf 1187857) (lf 1187857)) (node (lf 3825639449) (lf 9150566955237920948296) (lf 3825639449) (lf 3825639449)) (node (lf 5973401685) (lf 9076897040647423164430) (lf 5973401685) (lf 5973401685)) (lf 140204310323383)) (node (node (lf 119859250970779) (lf 9371657643955939688476) (lf 119859250970779) (lf 119859250970779)) (node (lf 12819325103) (lf 10805755926) (lf 12819325103) (lf 12819325103)) (node (lf 16980353181) (lf 135250937036836) (lf 16980353181) (lf 16980353181)) (lf 115457138711704186097745982)) (node (node (lf 26940786663461) (lf 9371783745845017919518) (lf 26940786663461) (lf 26940786663461)) (node (lf 127557846040777) (lf 17248977012) (lf 127557846040777) (lf 127557846040777)) (node (lf 62129453998121) (lf 135255500439656) (lf 62129453998121) (lf 62129453998121)) (lf 3440925)) (node (node (lf 1378133375436881971) (lf 8855274920576303972398) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 16174948559) (lf 137448349712396) (lf 16174948559) (lf 16174948559)) (lf 111225898279995991730552880) (lf 3342675))))) (node (node (node (node (node (lf 1630351) (lf 3391835) (lf 1630351) (lf 1630351)) (node (lf 133602945179827) (lf 9371864819434403758126) (lf 133602945179827) (lf 133602945179827)) (node (lf 16174948553) (lf 6124994650483552600078) (lf 16174948553) (lf 16174948553)) (lf 1153054011731804368)) (node (node (lf 5435957261) (lf 7379409277394614468624) (lf 5435957261) (lf 5435957261)) (node (lf 12416639157) (lf 9372081006510169096264) (lf 12416639157) (lf 12416639157)) (node (lf 5973385241) (lf 7305649325995941199894) (lf 5973385241) (lf 5973385241)) (lf 9372063017957968232630)) (node (node (lf 85837127663781805736280076) (lf 8043555121041219354652) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 17114325175) (lf 1044923634303172630) (lf 17114325175) (lf 17114325175)) (node (lf 6376054863) (lf 7748542328248197529636) (lf 6376054863) (lf 6376054863)) (lf 140204310388927)) (node (node (lf 7046766631) (lf 9371864810638310735902) (lf 7046766631) (lf 7046766631)) (node (lf 6107537483) (lf 17249026170) (lf 6107537483) (lf 6107537483)) (node (lf 132506789404873) (lf 16778215532) (lf 132506789404873) (lf 132506789404873)) (lf 3490079))) (node (node (node (lf 1812062219) (lf 3441009) (lf 1812062219) (lf 1812062219)) (node (lf 134702859460787) (lf 9371864822732938641460) (lf 134702859460787) (lf 134702859460787)) (node (lf 133055538446547) (lf 91268994875406) (lf 133055538446547) (lf 133055538446547)) (lf 68727597867093)) (node (node (lf 1237015) (lf 8043618164838932889616) (lf 1237015) (lf 1237015)) (node (lf 11585104751533025091610) (lf 9372026971011221946454) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 52232909840411) (lf 7453286328980669349910) (lf 52232909840411) (lf 52232909840411)) (lf 136905641238713)) (node (node (lf 86441664234464075638292494) (lf 7896044218846057807900) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 2105533) (lf 1157552657918656538) (lf 2105533) (lf 2105533)) (node (lf 778321) (lf 137450094542886) (lf 778321) (lf 778321)) (lf 3219847)) (node (node (lf 59926672416805) (lf 7379481348182792060968) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928551710733) (lf 1107994370789785670) (lf 59928551710733) (lf 59928551710733)) (node (lf 9150666052578913616040) (lf 9076707920249398837318) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3506479))) (node (node (node (lf 112710479126669) (lf 3424633) (lf 112710479126669) (lf 112710479126669)) (node (lf 30239992635415) (lf 9150548930943806783542) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106587207) (lf 135249460641806) (lf 48934106587207) (lf 48934106587207)) (lf 136905641205941)) (node (node (lf 14429708439) (lf 9371702677753190219800) (lf 14429708439) (lf 14429708439)) (node (lf 8389107771) (lf 141296640294924) (lf 8389107771) (lf 8389107771)) (node (lf 138003407855819) (lf 9003083047152732979222) (lf 138003407855819) (lf 138003407855819)) (lf 1144052860663513306)) (node (node (lf 1319057) (lf 9371927859933582409756) (lf 1319057) (lf 1319057)) (node (lf 179225630408775) (lf 1157560355305472038) (lf 179225630408775) (lf 179225630408775)) (node (lf 2105561) (lf 134152364916786) (lf 2105561) (lf 2105561)) (lf 3293449)) (node (node (lf 131403519221927) (lf 9298059825442386935848) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912858300615) (lf 130852689133676) (lf 114912858300615) (lf 114912858300615)) (node (lf 68726792233005) (lf 1126010965705195594) (lf 68726792233005) (lf 68726792233005)) (lf 3375425))) (node (node (node (lf 43433863536651) (lf 3473791) (lf 43433863536651) (lf 43433863536651)) (node (lf 135801968320663) (lf 9150566947541339553850) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804653068499) (lf 9076707889463073259534) (lf 135804653068499) (lf 135804653068499)) (lf 1684415537923153974)) (node (node (lf 50029859659787) (lf 6715326497336932417564) (lf 50029859659787) (lf 50029859659787)) (node (lf 4228341815) (lf 1071945231530573838) (lf 4228341815) (lf 4228341815)) (node (lf 6241755165) (lf 91270471270436) (lf 6241755165) (lf 6241755165)) (lf 139105067245757)) (node (node (lf 161631296618535) (lf 8043600158137004769310) (lf 161631296618535) (lf 161631296618535)) (node (lf 7047028807) (lf 14094180434) (lf 7047028807) (lf 7047028807)) (node (lf 15638257831) (lf 135253487173706) (lf 15638257831) (lf 15638257831)) (lf 3293463)) (node (node (lf 11879702701) (lf 9371864818334892130348) (lf 11879702701) (lf 11879702701)) (node (lf 8781650092016033906830) (lf 90169349013516) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 131407143362735) (lf 3342663)))) (node (node (node (node (lf 108862792450190) (lf 3408225) (lf 108862792450190) (lf 108862792450190)) (node (lf 133053390684339) (lf 9298086850338686091310) (lf 133053390684339) (lf 133053390684339)) (node (lf 50033618231379) (lf 675618016679084046) (lf 50033618231379) (lf 50033618231379)) (lf 16577896691)) (node (node (lf 7674638256168252850316) (lf 6346436645261274316816) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416622761) (lf 9372081008709192351820) (lf 12416622761) (lf 12416622761)) (node (lf 14564384981) (lf 91269531746326) (lf 14564384981) (lf 14564384981)) (lf 2039929)) (node (node (lf 12684861581) (lf 7600842270470639566876) (lf 12684861581) (lf 12684861581)) (node (lf 516145) (lf 1071945232067444758) (lf 516145) (lf 516145)) (node (lf 6375989279) (lf 9003056033251550101540) (lf 6375989279) (lf 6375989279)) (lf 2105473)) (node (node (lf 128104447402149) (lf 9150512888952648220702) (lf 128104447402149) (lf 128104447402149)) (node (lf 5302214667) (lf 1157552659529269298) (lf 5302214667) (lf 5302214667)) (node (lf 136904835899593) (lf 135256305746036) (lf 136904835899593) (lf 136904835899593)) (lf 3309861))) (node (node (node (lf 15944059559947) (lf 3539313) (lf 15944059559947) (lf 15944059559947)) (node (lf 12416622757) (lf 8043618185729653817398) (lf 12416622757) (lf 12416622757)) (node (lf 7852433491) (lf 747675610717143054) (lf 7852433491) (lf 7852433491)) (lf 1675407239156768852)) (node (node (lf 47832447049751) (lf 7896125277042280857616) (lf 47832447049751) (lf 47832447049751)) (node (lf 138001528610995) (lf 9298276037806919712880) (lf 138001528610995) (lf 138001528610995)) (node (lf 67626072694811) (lf 8560181045397803286550) (lf 67626072694811) (lf 67626072694811)) (lf 2056315)) (node (node (lf 8191075032088930599054) (lf 9297996768450533867548) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1450145) (lf 11006910500) (lf 1450145) (lf 1450145)) (node (lf 729121) (lf 9002902911963730853926) (lf 729121) (lf 729121)) (lf 3293443)) (node (node (lf 97318390243469) (lf 7379517376979811090472) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082829) (lf 141300801044554) (lf 114912724082829) (lf 114912724082829)) (node (lf 1007727) (lf 9076843028238220197958) (lf 1007727) (lf 1007727)) (lf 3277107))) (node (node (node (lf 112160656195725) (lf 3539321) (lf 112160656195725) (lf 112160656195725)) (node (lf 65424633159703) (lf 9372062982216054931510) (lf 65424633159703) (lf 65424633159703)) (node (lf 47834326425623) (lf 9076599803072016171022) (lf 47834326425623) (lf 47834326425623)) (lf 139104664330421)) (node (node (lf 10330573028833030774806) (lf 7896107267041817853976) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 4094009373) (lf 747686058359308302) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956933029675210) (lf 97866870046746) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1144052310303523002)) (node (node (lf 160532187676709) (lf 9150341752166807830558) (lf 160532187676709) (lf 160532187676709)) (node (lf 127007486189767) (lf 11946696754) (lf 127007486189767) (lf 127007486189767)) (node (lf 9445732885817342951584) (lf 115462009143366) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3293453)) (node (node (lf 1071961176731410598) (lf 8855364989270316662824) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 122609439695047) (lf 137449758998636) (lf 122609439695047) (lf 122609439695047)) (node (lf 69826572574799) (lf 1071984262045859944) (lf 69826572574799) (lf 69826572574799)) (lf 3506497))) (node (node (node (lf 9961593105864873598986) (lf 7895891089861657165840) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 9076626847213796245654) (lf 9372026955618059157562) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116066455) (lf 1044913186124136462) (lf 135804116066455) (lf 135804116066455)) (lf 136905775538359)) (node (node (lf 10404368998033204142090) (lf 7600770212876601507868) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 4228309039) (lf 1107963582316724238) (lf 4228309039) (lf 4228309039)) (node (lf 16980353243) (lf 108862657576996) (lf 16980353243) (lf 16980353243)) (lf 2089087)) (node (node (lf 11745435815) (lf 7600896314765679738910) (lf 11745435815) (lf 11745435815)) (node (lf 128107132035271) (lf 17248878696) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577781959) (lf 130855977467986) (lf 16577781959) (lf 16577781959)) (lf 3490073)) (node (node (lf 11879686313) (lf 6863008546213539004462) (lf 11879686313) (lf 11879686313)) (node (lf 5436448841) (lf 111060070252556) (lf 5436448841) (lf 5436448841)) (lf 1080995317645164718) (lf 3539277)))) (node (node (node (node (lf 4899282969) (lf 3514795) (lf 4899282969) (lf 4899282969)) (node (lf 33538661834789) (lf 9298122879135705120814) (lf 33538661834789) (lf 33538661834789)) (node (lf 185823505580115) (lf 6125057700878335901710) (lf 185823505580115) (lf 185823505580115)) (lf 16846348531)) (node (node (lf 14295474329) (lf 6420241635954756255760) (lf 14295474329) (lf 14295474329)) (node (lf 16711622825) (lf 9371927887421373104206) (lf 16711622825) (lf 16711622825)) (node (lf 14564368585) (lf 111060741341206) (lf 14564368585) (lf 14564368585)) (lf 66528306077753)) (node (node (lf 17044242358287) (lf 8043591149838238384156) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564861) (lf 1157560354231730198) (lf 1564861) (lf 1564861)) (node (lf 17114587355) (lf 108862791794726) (lf 17114587355) (lf 17114587355)) (lf 1056881)) (node (node (lf 828759099802173604) (lf 8855401012569777553438) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 119860593524939) (lf 1157536168196784198) (lf 119860593524939) (lf 119860593524939)) (node (lf 136905372803241) (lf 1044932977333436466) (lf 136905372803241) (lf 136905372803241)) (lf 3260711))) (node (node (node (lf 24740957921293) (lf 3342709) (lf 24740957921293) (lf 24740957921293)) (node (lf 16443154597) (lf 9150485880549023481910) (lf 16443154597) (lf 16443154597)) (node (lf 14564368595) (lf 97866064740366) (lf 14564368595) (lf 14564368595)) (lf 136905641320629)) (node (node (lf 1252047979033116695) (lf 9372062961325334003728) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1126004373065261234) (lf 137449759055994) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 138003542139091) (lf 9076707893861119770646) (lf 138003542139091) (lf 138003542139091)) (lf 8389615675)) (node (node (lf 1318945) (lf 8043699236229295472668) (lf 1318945) (lf 1318945)) (node (lf 5704884297) (lf 11141390374) (lf 5704884297) (lf 5704884297)) (node (lf 1827025) (lf 9076743931454231822374) (lf 1827025) (lf 1827025)) (lf 3416479)) (node (node (lf 103365905588364) (lf 9371765736944066543656) (lf 103365905588364) (lf 103365905588364)) (node (lf 120960239378572) (lf 1157555960211685458) (lf 120960239378572) (lf 120960239378572)) (node (lf 7584194637) (lf 8560235117180634153034) (lf 7584194637) (lf 7584194637)) (lf 3424565))) (node (node (node (lf 1171471) (lf 3416479) (lf 1171471) (lf 1171471)) (node (lf 135802102669491) (lf 9150485882748046737466) (lf 135802102669491) (lf 135802102669491)) (node (lf 103367511432038939215151126) (lf 9002902898769591320590) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 9298276040563618382004)) (node (node (lf 1269787) (lf 9371909843336049639448) (lf 1269787) (lf 1269787)) (node (lf 12685107373) (lf 1157522970298957838) (lf 12685107373) (lf 12685107373)) (node (lf 6241869909) (lf 127553684439066) (lf 6241869909) (lf 6241869909)) (lf 68727732019293)) (node (node (lf 98967590600869) (lf 6862972508620426952734) (lf 98967590600869) (lf 98967590600869)) (node (lf 15503794375) (lf 13288874054) (lf 15503794375) (lf 15503794375)) (node (lf 16242229476) (lf 134153707094086) (lf 16242229476) (lf 16242229476)) (lf 3408145)) (node (node (lf 3288719377) (lf 9298239969427482083368) (lf 3288719377) (lf 3288719377)) (node (lf 122609439694991) (lf 1126030759531855982) (lf 122609439694991) (lf 122609439694991)) (node (lf 7449731119) (lf 9224471042715391262824) (lf 7449731119) (lf 7449731119)) (lf 3195205))) (node (node (node (lf 13892837519) (lf 6420169578360718196752) (lf 13892837519) (lf 13892837519)) (node (lf 3825655849) (lf 8855401035659521736776) (lf 3825655849) (lf 3825655849)) (node (lf 9076770979996205891734) (lf 1107963581578444814) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 140204310421719)) (node (node (lf 119857371906203) (lf 8855148809891132719132) (lf 119857371906203) (lf 119857371906203)) (node (lf 8523341871) (lf 747686058896179222) (lf 8523341871) (lf 8523341871)) (node (lf 14832803997) (lf 11006738468) (lf 14832803997) (lf 14832803997)) (lf 115457138711704186634747998)) (node (node (lf 12282355879) (lf 8855274911780210950174) (lf 12282355879) (lf 12282355879)) (node (lf 127557309112518) (lf 17248927854) (lf 127557309112518) (lf 127557309112518)) (node (lf 1908841) (lf 15570141288) (lf 1908841) (lf 1908841)) (lf 3277083)) (node (node (lf 16174686353) (lf 9150404811357684154414) (lf 16174686353) (lf 16174686353)) (node (lf 7583965201) (lf 130851279847436) (lf 7583965201) (lf 7583965201)) (lf 62129856946281) (lf 3227987)))) (node (node (node (node (lf 145140367032344) (lf 3309929) (lf 145140367032344) (lf 145140367032344)) (node (lf 101716973740197) (lf 9372062977818008420398) (lf 101716973740197) (lf 101716973740197)) (node (lf 1089990970954121427) (lf 7748371179367729233934) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 16846315699)) (node (node (lf 14228357272) (lf 7895990169053459496976) (lf 14228357272) (lf 14228357272)) (node (lf 67624059232283) (lf 9298122900026426048596) (lf 67624059232283) (lf 67624059232283)) (node (lf 16711884953) (lf 130851950936086) (lf 16711884953) (lf 16711884953)) (lf 136905775554793)) (node (node (lf 52228882915343) (lf 9371765730346996776988) (lf 52228882915343) (lf 52228882915343)) (node (lf 2105535) (lf 10805788698) (lf 2105535) (lf 2105535)) (node (lf 14967038111) (lf 11140956198) (lf 14967038111) (lf 14967038111)) (lf 2105585)) (node (node (lf 1044936280432255142) (lf 9298140884738121613342) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 14631420107) (lf 1157552660871446598) (lf 14631420107) (lf 14631420107)) (node (lf 9150666052579048063144) (lf 9224471013028577312818) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3457325))) (node (node (node (lf 9887797112474236461066) (lf 3309943) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 31339772796951) (lf 8855364996966898057270) (lf 31339772796951) (lf 31339772796951)) (node (lf 16443449557) (lf 127552879132686) (lf 16443449557) (lf 16443449557)) (lf 139104933028069)) (node (node (lf 12282175639) (lf 7895909108658213191704) (lf 12282175639) (lf 12282175639)) (node (lf 1126004372998078618) (lf 747686058225090572) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 122610245066955) (lf 9076843001849941131286) (lf 122610245066955) (lf 122610245066955)) (lf 8255135803)) (node (node (lf 270353) (lf 8043744272225569259548) (lf 270353) (lf 270353)) (node (lf 21743960140) (lf 1157552658723962918) (lf 21743960140) (lf 21743960140)) (node (lf 1810641) (lf 115460666966066) (lf 1810641) (lf 1810641)) (lf 3547567)) (node (node (lf 61026049777679) (lf 9150422822457658785832) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028197556239) (lf 1157559260223012968) (lf 61028197556239) (lf 61028197556239)) (node (lf 7315497005) (lf 9003056054142271029322) (lf 7315497005) (lf 7315497005)) (lf 3440955))) (node (node (node (lf 43432789811215) (lf 3359103) (lf 43432789811215) (lf 43432789811215)) (node (lf 135801968418983) (lf 9371873833230728282170) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311441748119) (lf 8560199055398266290190) (lf 119311441748119) (lf 119311441748119)) (lf 69827109511255)) (node (node (lf 32437539397643) (lf 6198817663272125448220) (lf 32437539397643) (lf 32437539397643)) (node (lf 16980091061) (lf 945844441963970574) (lf 16980091061) (lf 16980091061)) (node (lf 6241820749) (lf 135250265948186) (lf 6241820749) (lf 6241820749)) (lf 114852675792889672658419772)) (node (node (lf 1368103) (lf 6862999530218191224862) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 13557309514) (lf 1646665) (lf 1646665)) (node (lf 134155989721252) (lf 127556905664586) (lf 134155989721252) (lf 134155989721252)) (lf 3522833)) (node (node (lf 7583703085) (lf 7600842279266732589100) (lf 7583703085) (lf 7583703085)) (node (lf 8191291231262545068174) (lf 78074720927756) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203907735727) (lf 9224480053213180903534) (lf 140203907735727) (lf 140203907735727)) (lf 3162439))) (node (node (node (lf 1140973581) (lf 8043483056850111528976) (lf 1140973581) (lf 1140973581)) (node (lf 8120639541) (lf 9298239987019668127816) (lf 8120639541) (lf 8120639541)) (node (lf 5973401673) (lf 9224470993237368012814) (lf 5973401673) (lf 5973401673)) (lf 140204310192311)) (node (node (lf 1286173) (lf 6862945485923151052828) (lf 1286173) (lf 1286173)) (node (lf 12819325087) (lf 17248206870) (lf 12819325087) (lf 12819325087)) (node (lf 6376087639) (lf 137449960325156) (lf 6376087639) (lf 6376087639)) (lf 140204578889967)) (node (node (lf 2751782949) (lf 7600959365160463040542) (lf 2751782949) (lf 2751782949)) (node (lf 1663051) (lf 16509747233) (lf 1663051) (lf 1663051)) (node (lf 66527500509225) (lf 137454523727976) (lf 66527500509225) (lf 66527500509225)) (lf 3473693)) (node (node (lf 168228903354419) (lf 9371783754641110941742) (lf 168228903354419) (lf 168228903354419)) (node (lf 14027448465) (lf 7453376395475658784780) (lf 14027448465) (lf 14027448465)) (lf 111225898279994892218925104) (lf 3391829))))))
set_option maxRecDepth 524288 in
private def p27823 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18a45218a231d36026c1db8007001a0244484804c9d831c6438e8a4f0e3e293438d8a510a96151c2a0832d0b863b044f18eb3114a0edc1be8375005a012c2bb891f1d8e041c3148a23001a2422763c7190e3a293c24083551491041e38d871914a20b4c274871f149a0fdc0f2813f0e3a293c3878333020d3b1638d871914a20b4c274871f149a0fdc0f2813f0e3a293c38783330c4e1214083c69d108a211c39b87390ef61d644088107011614c406b811f00ae04cc4b44ec38a96151c198832d1ce50496053871b0e322944387853906660c7c27482d30a62041c18a812501ae04c44b44ec18e321c7c526871b14a2170c4f1871d149e151c1968ebf85060a1413f89b71196288c48480091c9d3af66f787de9d77024c4524eb985a613a434e86e51d6f211475ac85710a93ace2a5833306623aca701ce030b3d3ace02480929d63189c24284e10d3a1ffe21987ff10893abe3ee8791029d3ab63c787db90161f6a755c4a1088a109a3b8c73f0ee13aa62748108971b18745c64ea78c3e0acc1084ea58aa608426f9c55d0c2a37ca751c4190ff300043fc88230e553a862b485ea9d3f0acc07a474190a21d025c6c71b0e321b1c26587948f371e6c5c683489d3b0cc418f800d000e0732484c1ef02a2065a482c905058e0b0c4844905920a0b444974e9b88020dd2741ce83021139ee0cf819d03de39ea726c5390e323932099c31f0a7204ca74cc5310df6217c4064e978f6a087274ac30303d205b40e64e938ab6056a748c61f04193a3e0f381b68c1b1c7c3064e8d872a0f7a745c7c9062925fe21084230c3a13524acc97f00c2017c4ac497f92fe01745004e799cf20c52744c151034139362f683e48d17393434146878d0e15543454e878c36083a705c73f10311d8e70587629d0b1ce44234e838a621dec42b880e9d03215c3ce47ff90ae1ffa40ac73d102a14c273fc53507bd39f61a8800e9cf715740ae4e798f8e217e430885e9cef214c3b14e7590ae1ed2739c19f001a0dea3fbc0f10fee1dd641d87749ce300341ba425b855e096c30f82109cdf166c3564e6d83de0b6c0a881b29cd705147278547066939a6084821d0efa21243db4e678c2e155a732c15105b608e2731c5670aad39865a98b4f0669397e38285ec9cbb2cdc59c83349cb70bec15a4e55813a39540514e2d9c5a1d8a72cc5ad19ed395e114820e9cab126c7274e5384520272728c61f0aad03560a2849d01a9393e0a280d49c9b15c42b7800e9c970a5406a4e4985a63902723c5690aad391637f85690d19390e23484269c831c4c274831502121f2471fc8570ef538f638b85fd062a20a441587cc9c77215c4124e398aba155a71bc61b0aad200e43088028fe321843f84e2b846e05724dfc7970ecb208c3b249bd8e3e1c744df89b90af226f23cac15f0e3e1c64198831f143e1e542f585ed00f207323f2c80b0fc91ca639480008e6b1e6c20c87350ff938a63c487929c3f379c3ba47958f2a2e2e5c58b629c0f0d8c1a34b8b8b5a2dca3cace07143e15842b5856917161c6c38c861f0d8e12842a38539098e11c470f8e291706113420c87f50e4e1e543f0816706922dbc552c71f0e3a2a92714c71f0e3206ec2f883b91c6a2e0a70fc71b0e322e2c30f86c7098e2daa703ca1f0ad62d6a398c0010e5f1cc43974bb98e6a1e6a5cdc79b06962e3639a87e69717287c0af871f0e3a1c6c38c85410a722ee430b85690d8e1b2470385eb0d061a14250829b09a20ee4222823b07a22e2c1018e130f562e6c39387e106952e2e5c68e3317152ee638d8719064e0c7c5dc85531c291dce08b80f100de1dcc3a8c8530ea12ee618f8a1f0e3e1c6c38c83271772387a702ce0502d52ee618f871b0e320c9c71483b91c56057c18f832d04d6287c38f871d094238dc26383d116b638e45dc8e3b0e4e1f841a3835f06c62f042b0859c9c771c7438d87f5082e10a42178bd90c22194a71cc71f0e3a1c6c38c82491c721c9c3d5820305361b242aa85ed037605ac3cc87310fca0d2c1a3844d06be16741b18bb49c731c7c38e87950fc205a41a5834702f611341af8a4b0b4e2ed271bc31f0e361c642a08539064e38dc2684a4b8e3e1c742be857f14952a962be857f154938ae38d8719064e0c7c7158b8d1c6f187470a4e2b9726287c71c8e2b081a150429c84a11c6e134271cc71f0e361c64193831f1c3f387c2f54e3787720f445c58e35889a38ce1a58e31883238be3f08e2d90a61fd2715c71b0e320c9c18f8e29856a1b2a713c0231c4b0cfc711c7d50e461c8639080008f231cd43c84e219bde1fca6f6c0011bda053a70fc5551c2928fe2ec85d1147d38762268e129c37202c3fd4e1980762b1a70bc8230ff1385615a86c89c2710641018e118ff6202c3d84e0f888a1a0a706c1bf02d5382e42987aa9c1306040b44e078e3a1c64196831f0d061a1423682689c0b1e5439387ab0405380e2a8871f0e3a152c2a3856506ea169a700cde90f5537fe0ff8dfd8f5637ee393879502d12c5e1238b169bf30924101478990a21e226fbc21904011d2e428874a9beb208c3d74de790761ca250fcde716ed19963328a1e9be71c7438d822b0ca937c66f587e89bdf21443ea4ded8f1221443904deb90a61f824f6c71d0e3627b45068629141d37a642987949bcf16a45b94de58ae21a126f1c34d06e5) (q (ReplayFast.packedGroup 6 0xdd438f871d0e321c3c1f988a50b82122413d88cb139224d432b88d0919715e4458c365173d122638e85470a960dd438c848885071c7c38e854b0a8e0cc419681970506380c1be4283865a0cc40cb871d0e3222942e0828309132a1446d801713b50a0e1968331032e229438f871d07e61c643878489139224d446882830caf15ec32b4489865a0cc40cb87190e1e12242bc8b33167e05fc48188c7050a3ae2452c71f0e3223644ec8017150120a65c98b17168d209e2e085c713d11ede2ac871f0e3a1c6c19c859d01361eda3dac71f0e3a152c2a38331065a065c1ba85670b39196e2a5833306620cb432d8196843718a4166821b0d3a1ed442b88448ebf0cfc3abcead0299167e39f875e83c70cc40f187190e362a3c38f8a8b064e06e42cf45a583c6169c38c871b151e1c7c545859f93ce170c5b941e38e321c74546871b151e1c7c5458757139615ec0f189e702b2170c2ad8bba83c7078c11b882683c71c7438c8a8d0e3e2a2c3ab89cb0af62dbc38c871d151a1c6c5478b7d0c4e2a2441381550b4a1c7c54587571396078c141802d06620cb418f88290b3e15842b181cf140e2dcc36e8229013609ac49c804902760bbc72048278e3a1c64546871f15161d5c4e5857b0e362a3c513815b0c5215742ad8bbe8fab16743dbc5550ca91e7671d879c8eaf169438c871d151a1c6c54787570c52189c5138a8902a2026c02947578b4a00b40a4871d0e322a3438d8a8f0eae22c43db893900a613a41698151144e09fc09d8e688f6f169438c871b151e1c7c54580450fa91d5e38c871b151e1c7c545875702a2279c2e1823717911d5e38f871915160fdc0f2813f0b4a00b40a4871d151a1c6c547870f144e0b3413f882711a608743da87b70e6e1ce43ab87c90efa022c18a88a51d5224e2452c0570e3a1c6c38c83330216025c0998163130e047459448278e3a1c64546848d04fe1c6c54782cd0e3e2a2c1fb81e5027e169401681490e1e14e4199831f043a1ed439b87570ed61f2404580cf062a015c0538123026a261a2d2c331064e06dc2d287190e3e2a2c38d8a8f0fab279c2e18bc90e4f157471545a58e321c74546871f15161f542bd89cb104e22c438d8a8f0c52189c5138a8902a2279c2d28726904f152c199833101251f5638e8719151a1c6c547871f15161f5451388cb104e054445289e71272170c5e4809b0c4e2a22413c8270ab60cc419381b702b1232e38c87d5046e289a452c7190faa289c38d8a8f0e3e2a2c2a58333066205444f380930b4a22c2414c55b0e3e1c742b3818f0b3d1f56413855b0e3a1c64546871b151e1c7c196831f042618a43ea8bc91be619545c885550c1e167c5e6818f10522d023eac7190e362a3c38f8a8b06620c9c3ea482984d609240244827864e0cc438c871f15161c6c5478bbb0fab170c0db89e68e4f026c49c47238e7620a232dc0050121195e2468eb88b4f0cc419381b48b4b03fc0d185c3006e015456343f38b4e15442d241638cb6154c32b41258662041e196819e8093041c01687190092232c0b18a390a960ccc19880131d75041e38c871f149a058c51c83f30e3a293c2bc871b14a21c9c4f185c30e1e077c2ff88290e76204c3e688270e721db441287370ef6041c5e48629144601244658285027a1c8c244809b019e049448f47278e321c7c526871d149e058c51c85790e36294419883270faa18a45118727147617045dd81b50e3e1c740aa81510b4d1f5638c81070e3e293438d8a511792170451d87278e32012446581631472004c75988a480931c8c38c871f149a1c745278163147215e4244871b14a21c3c19883270faa1c9c04c80971446247c166827f0d3a012442281b90e6e052474b47278e461c6438e8a4f0e361c9c52847d5820e1c8c38c871f149a1c74527871b14a2278c2e18bc90e4f18a439341078e461c6438f8a4d0e3a293c0b18a390af20fcc38d8a510e1e18943ea85590b3a155432a810713c6077c2e182d10bfe209439b88550dca13a404d891e820f1f542ac871d0e361c7c0b1859d0aaa19542b385a7065a2422024c02d0e321c7c526871d149e058c51c857909121c6c528870f1d72041c2e088a5009228ea3eac6250e461c6438f8a4d0e3a293c0b18a390af2122438d8a510a9615045dd85c30b82278c51d83b7005a012402588a5123e041c142827f11961c9e04c8a228e471c6c38c8a510e3a293c52186270e3e29340b18a390af2152c2a38541065a0cdc51d83b7005a1c8c19c8bc90b86278c024804b114a247c75f8ec48e4715042a587190e36294438f8a4d02c628e419b8a3b076e00b438e8a4f0af20cc41968bbb0b86278c024804b114a247c762828304fe26dc7448a2286731c7c38e871b0ab2194c2aa859c82c7151c2a583750e321c7c526871b14a2058c51d85c10a720ccc198832d064e0c7c003800b06aa04d47358b0d149225a405588ca82c71c642a5854706660cc41968327063e058c4db8e9b000e002c0488e6b114a004446541638a96151c0b1857706f9058e7608ec717920e845dd859302c60d7c38e871b0cb6194c1098615172207fc3d487230faa0cea0b1cec102f60e841af854708523a6c19c87d50fae1c8c39387930e860d7c38c8007001a0d4400e8ae51682290403081629d8f1c6438e8a4f0e3629442a585470a820ccc198832d0c4e) (ReplayFast.packedGroup 6 0x1242398269081a07e4758821b1542026c51546818a96151c198832d033e0dec45243818e3e1c642a38539065a0c7c23c8271023f2a9c0568048823b179c38c871d0e3e2ac43dc88d9091a04f4016870f0a96151c2a0853906660c7c09a89a3023e047434080ab154e0d541ef847315361eec42a841b155a0ecc2d283810d162ebc56e8e830372017c4a48045116921563dc871b0e321c7c559871d15622a8404f862702162ca408b8aea8f77152c2a083b300e11a0638c871d0e3e2ac43dc88d9050a123409e802d0e362acc38785410a722c14067891f0ed6189439b877b10aa232c37089490d5e042c26a8af309622ab208ec7190e3e14e42f3831f066604d44d1871d15621ee446c8285091a04f438d8ab30e1e24e43408aa701562b2c067876b0eda1cdc39c89030f962524085804b008e2bcc4f488b5023a077418a46818e321c7c29c871d15621ee446c8285091a1c3c2a3835508e611e4206865d0d02189421e86990ffe2a82340c5390a8e1c6438f87b911b20c7c199813513460d5423c854b123e02a402487bb0d020e7c7268177001d0d5638f87190a960ccc1988355012225a65408013116924e638c871f0a720c7c199813513461ee446c8071123e02ac553839b06b61eec1ce491f8e321c7438f8ab10f722364142848d027a00b438d8ab31626033c31386290ed62a84515873701361dec46589488f771c6438f8539063e0ccc09a89a30e362acc38e8ab10a8e11cc20d84c91542189c5948aeb022e2c4a08fc7190e3e14e418f8333026a268c38d8ab30e3a2ac42a585470a0a143c2858aad15362a9c1ad847307be106c2648395154201c43138b29023e2baa2f3c7190e3a1c7c55887b911b20a14246813d005a1c6c559870f0a96151c29c833306620cb405380090006002c06780910ed61db445a87370e721dec3e5881111962524085813313461eec298850f0a162a6c55383e501920124178831506ea075c54088a5143a18f40cb85e70ab616723ddc7190e3e152c1988333012222d42a383f506ea2a023dcc02d0e361c6438f8ab30e3a2ac4387854b06660cc449a8839017e03040018095134601245538091129204e413d82f10902142c45a84e905a639240448e828e7f1c6c38c871f15661c7455886270c522a8404c8a2a84a7213c129873f0f75025e43087b8812b1c6c38c871f15661c745588097012a2a84313891e926b0cc41968327063e39aa48fc7190e3a1c7c55880bf018201243438aa70cc62f62481c54b0a821dec46588dd805a0eda46dc84d11a7205c3b748d1800a073a465c2d302111a2e38f871907e20fa454d42838e3e1c64345857905051a2e38f87190d162a02463c331065a3a2245cc871101922de2a58333066201cc04748b18eda2124408473b8e761d6a41cc547065a20e2438c8610f0520e605c8e4e904f19ac3d587d590a620e23dbc4151c2207fa32dc72b0001195e12580488c7b0db445841b98e3e1c6c38c87d503722aca244c09311690a0e2bf89d8834315740ad40718b4a1c642a5854706620cb4038863d05060df404a81a1001a067c45285c117762d040c3836d139106860388095050618f42d28331065a195c24482370341195e1418071012a196c31e85a50e3e1c7438d854b0a8e14e41998331065a0c7c0b1843d091206840cf817502de05c42ae8009000a155c726804908e604d4307839b0cae2f341d18bb28913152c2a3837d0e32229424485c111962eec345c57b1391196e2a5854706fa196c34540958e3a1c6c04b809502c51a2e2a5854706fa1c7c38e871911b2236c46588d08cb71c642a5854706660cc41968007001a002c048819f1c9e21c4463801511a10a0e038863d0b4a1c7438c854b0a8e14e4199832d063e15643db828306ea0d543078615000e00340058271026a393c02488290cae236c33188d68caf1c7c38c865b13322a9c05486568cb71c7c38e87190cc602b455886578b822c3231ec71b0e32152c2a3853906660cc4196831f0c7a001c006800b012204d472788b9134a237432b87b71cfa0d5454e8aab00be02ac56546578e361c642a5854706fa004c543463d8e361c6438e8ab50e3e2acc2a5854706ea1edc4658a86867311cc34142838e3a1c6c32a809b0ca506e62e289ea80e30a0c38f871d0e36152c2a38331065a01c411b855d1caa19540ad800b001215540cf83750b3901c62d28071009e06e2038c71b0e321c7455a871f1566152c2a383330662196c04889dd000e01c4039857b06ea28842f88a9d07e6174c5de41b98e361c6438f8ab30a960ccc1988327012606e445c89eb0076171456342838c4a169438e87190a96151c1998331065a0c9c18f8283013e028c31e82371cd6065c0058003018202fc1ba809100920ce432b8a85066e2a8a141c5a505061a2c04e47d58e3e1c64413468b8c7a1c7c38e871b0a96151c1998331065a0c9c18f8e6b0016000c06080bf06ea0244024868b0ab21f52345c5470a960dd4312871d0e320cb473d8657150a276c00a88b68caf151c2a583750e3e1c6413d86571196276400a88b48caf1c7c38c870f1502272449a8a7b0b8215ec2408eb88c7b0cc41968327063e00247354283887a18942d2871d0e32151c29c8331065a0c7c11b8651045a026431e8283001a002400284730d1609b402486570f6a068232bc5470a96))) (q (q (ReplayFast.packedGroup 6 0x2c8c5c382a516a5020607180db134101c62b585ea808f2cfc5e08249171d01160228541008e152c1db40478e321c7c2a583310666011404988b5008e25242a3832d00e2276400888d9012a393a038c7190e3e152c1988333008a024c45a80810e362acc38e8ab11cda28ac314804500e22b242d283ab179102062d280450e3e1c644f481b91c31011e022871b0e321c7c559871d1562152c1998331065a0c9c18f8081014e024c73588b511b2011c2d28039002227640388ac90c5228ac73681b9158d011e2a58045008e15041da4047810202f438f8719010a035c023871d15620cc418f8327065a02040538e6b11b20a14246854b0666011404988b501322ab426484cd0e362acc16984e902761c3c2a38539002204144ec877b0e6e211476185770d3a1a6c31286290cba28ac3118475040e047a023c7190e3e0cc418f8327065a02040538e6b11b2152c1998045012622d40428099155a13242a38539017a00444ec8ec3008e162c23980bb154e02ac4d140bd8e321c7c198831f064e0cb40538e6b11b2152c1998045012625a204cc4a1013102ee29c80a7063e0ccc09a871f0e3a1c642a38839000e001446c84730d060e0204cc5390102029c18f8333010a03fc07b813500ee0e7a043c32d063e09a42b8826c810b020405380450e3e1c6429c8333063e04c44d18085155a03742828abd0132236438c871d0e3e2ac4246871b15660b4c274813b008a1c3c2a58333066204143bd8737101e14c4043848881331c6438f831f0a72020405383330262268c06e80450a96150405d40858e321c7c022854b0a82021404c88d901771cfc2958b288133021438c871f063e14e404080a7066604c44d1871b15661c7455885470a8202ac0548aa7009202ec04c8aa10836134c23a86790d910266142848d05a613a409d871d0e361c3c196831f0852189c594810502c608b43bd809904d902ee04087190e3e0c7c29c80a7066604c44d180a901561c74558848d010a128438d8ab305a613a409d829b01762a843138b29020a058c116877d164a1ce47098801086502ee38c871f063e14e404080a7066604c44d1871b15661c74558870f0a8e1504246828501562a9c20d847509a6197435780bb0c4a110a05dc2d309d21b8475b869881331cdc32e88450d31021638c871f063e14e404080a7066604c44d18117008a0cc41968327017602642d2839b116e22d401c8ab9000a39ac0cb8084817702040538547065a02ec727871f0e32020406c811700021cac39687af01b603fc46c809d0152084c11481fd15ad02ee053871f0e320cc41968327063e001c0028e6b11b21a0405580a90702156c55380490ac619e42ab4085810a236204cc0450a9615041db408f88da0984343408580222762041c4e90105020638c871f0a960cc41998045012622d404087370ef61c6c55982d309d215040418039076e078a041c13b0211020638c871f02761c74558876b010223642468285019d0206198832d064e0c7c73580450e321c7c2a583330662122438c871d0e3e2ac40478aa70902203c3c2871b156613a409d870f01020c3413d80490176268c2858531010a04b2040c8450e321c7c0408a2b0e3a2ac40478aa70902020c40787c90f0a1c6c55982d309d204ec3878327063e0c5439f86990cc6012405d89a30a160bac2988a6f040a0ad406b8085024d020e38f8719062607840ee89d913d21c6438e871f15621c3c39f80830d39023e38c871f010228ac42287c90e362acc169813b008a1c74558870f0a960ccc19880bd0186268c024827b05e20c5439f809901262a8445a848503c2077434e89d913d2020e2bb88c681031f243c2876b0e361c6438f8ab305a604ec022871d15621c3c2a58333066209fc1aa88d909ca14942408aa7126a02f406189a300920bc418a812d00ae023c45a80830e3e1c642a3832d061e020409689a3017a393a041c7190e3e1c7455884e509022a9c292876b06aa236413f87c90f0a1c6c55982d3027601143878abb017a030c4d1804905e20c54041812c89cb1c6438e871f156209fc38d8ab30c521c3c422869d0e361c6438f8ab30e3a2ac431480450a9615042728b130a570edc03844e58aee1c6438e871f15620cc419684e5050600240cf44e58a96151c1be435584fe04ec24680ce86a304f427488ca85a31c7438c857104be186c342421b90921db2091c7cb0629047638f87190a9639342f840478e3e1c6438e853906660cc4196831f0016001c0068135033e065c4d185650ab60d542ce8aa706a202ac54d805f1595011638c871f0f72236438d8ab3065a011c16982cd05a2252451589e9008a22d4009801115022764761890902a2164c00687b4808f1c6438e871f15621ee446c8285091a00b438d8ab30e1e0ccc08e852b09d21384272894915421694085809b0096011c51589e9116a18a40ee821b0266268c091869d0aee004c0088a811d862762091c13d108e213439c873d0eb21f2c3b7808b062a048c067421b8e321c7c46c8547000e3a6c0098a80823b1c6438e871f15621ee446c8285091a1c3c2f3811d000e0014340857704361a6c34e865d0c4a0e0448f421b8e321c7438f8ab10f722364142848d027a00b438d8ab30e1e151c29c8333065a0c7c422884d0e6e1cf43bd876f1196033c4a4810b0262268c05580a9154e) (ReplayFast.packedGroup 6 0xd3e5c68b388667011c14183bf0e5614e42a5805707ca0cc418f81cd011e158c5bb84b117050a0e04381338ac22dba043c0870a560cc418f804700ae073404381330e56195c2bb8592826715a45c140878cba15dc198831f008e015c0e6808709ca1cac2ba83570cad021e198831f008e015c0e683e3010e15ac1a7872b0cad021e2e680450cba151c29c80870ea611e45c380c9008a15dc2c9828309921cb4330863d0e3a1c6c54186b314f9021e2bb8331063e011c02b81cd0666152c19381330576164c5c380910cae1c742fe86390af215f404346398bfa0a0c38e871b0c721dba3acc5730ace164a31cc6390af61ad44e3473f8d2219a233cc71f0cf21cfc2bf857b14e11cfe38f871d153215f453945a58b962ef2047c5390a96011c02b83e5066604cc022871d0e3215d42c98657177a1dec59385a5022e023c584472f89920e7a378c9f30c471c7438c8a110cc228322e6c0450aaa102e38d8719098e1b1a1a9c6690fc605ce411883c810f253c02e8894808b011404385730aca0492022c0870ade2e0c2058353008e021c2b9856b0e5605cc02b831f0662074c20886230b9a0112311c71f0e3a197c2e78a1a88231c7438c8a110cbe2832205c047010e15cc2b5872b00ae0c7c19881d30aca0d3c3ac4353810e15ac5bb4173810e15cc1988565065a067c02380870ae615ac3958057063e0cc40e9856502e60d4c3ac4173808e015c2b9831f066215ac0e9856f0aca155438d8719065a286439f8b3f177a2f04378840b178a1cbc1354087882215c43328047082215b429c80570a8e15c42388331063e07440ba85390a96011c02b856d07ca021c2b3877b0a8e0dec31140878ae215b42b3871f0e3a1c645488a951526021c5ea8bbd0cc215ec51e817313991dee5cf83c117791db60308069111517462e88bd48823011c20885690e56015c18f833103a6158c2c981250eb32dbc32bc71d0cad19e638f871d0cf119963328b828c731c7431c89bc877f0efc3b68ba4882310445c1472f8d920acc3ca46578e5e1d644d68579134d10462a3853908e2011c02b8331063e073432b872b0cca1042329c71f0e36282c2e18a0e8823102c11d85390a96011c02b83e50aaa154438f871d0e361c645048a131432285c50a85cf168a2e945db816b077a1e645d8880b073e1fec25084110852189c3298bd28e572ce40df8b768caf151c29c84710ac21cac09286570ccb2dac2268b5a8caf2dbc311c71d0c46195a1dfc3bf07822e5a311c71d0cca2a94311476f9306281402e88ac8edb0ef45d846578cca29e42bd89c287bb15bc18f832d04d615942b5835308d61cdc1ee872d0cad1dae5cd816a8eab37a43eb472f8e3e1c743aa43dd96962f141ee872c8d1705ac340c0010e5e1e6231cc57b14ad0f765ca82471635021e38f87190c722822023c68115aa001400387190aaa1c6c3638331063e0cb41938e5d0f2a13345b186c90566152c29c8b5b008e15a40e78b7707ba0eec0018086808f1c642aa871b0d920cc418f832d064e39743ca82b30d8e1334023868a8ccb1c7c332475d88162f02023c56b0ac21c642aa871b0d8e1284364829b065a0c9c18f826b056a132c2c98125008e1cb400187378e6e2be4414824b1675011e5c78b9f1782011c70e8bb48d031a043adcb870b5e2dda2fec2830e3e1c742fe86b5137a29b42bf8a548bfb1c7c38e871b0bf919964e98aa514ed0a0e38e8719008a0a0c332857d15091cfe38f871d0e7d1d662bd857d14091d5650d89ab0afe280a3a9c5550992109a32bc65717811cfe50a89a90af6284a2f3c5e70e3e1c6452e85d114bd1cf61a5873980021f8442987248d031a0456a472d8e3e1c743968a4b146a15ec51b4737905209241278b008e5b1c7c38e89b3136a15e44d7472b8ad615842c9408795fe1c7c198832d064e0c7c7308087048e012451f89f28d172e0c198831f065a0c9c72e8b7716c6152c2a3853916b60f741dd800315fe11e4138824f08aa28f2340c56d0ad615a42b08b6f024a000c5ad8b8306620c7c19683271cba1c7c38e85470a722bfc23c8271049e115452289b10af6291a33cc9cf13a215e44e046658e3a1c6414189da88171c7438c840a8caf2ef45848b8f0de2195a31cca950ba22a42205c40b0c72198432f89f48c731c6438e840b0092198c50c46238af227522fecaaf13ae15fc53f45938a96151c1bd43e38a9614e42c983e28bcf17642e980448b4b1c7c38c8991131a17444ad44b196462d8c38c85410a722e1c26a84b10de22a5a2c9c54b0a7213942b583de8b17280453a85d114e114ae2b78b8289cf2564454406f822e01bc0008de70ea5139638f871906620c7c2f885eb0ada0732248c6390c96155a244c5170e19102e4fb866514290de620581f701210dde1bb854506f112061fc8e8c88671004276854e876b1c5c2fe43818e360a4c32186a886ab186c213431385a61b8a0fec4910a360fec2a741e38a6222e40964109827e00e4273810881db000470f80ec8373184c21e842482c70a1424685311162033a093c79b02d1047e40b875c820707941fb808a817b183c2ac80bb8ac6155a055c13f00be143c04587550eb6218441587830efe04ac1858102813304f4142848d019e236c34e4095902e1e02049c60f0aad02060408947126203a447e4081810225f406e8a6a810b)) (q (ReplayFast.packedGroup 6 0x26362e789fc930f384420b49839bf61e2a4b4c68102d1256e38687e68de70d8c372c33b0d2f3af41a345ff83ca0fdc16984e90276216c41686e30dca17ec2ff86970de60c524a7c5e909c9252608982dd0141251e27584d49273187c72b493585c206da498c497091e0d7248fc61d09961092484c739068d19a63478668920711341a548fd96122c1c19a48db8dc23ad474548d9849205a2465c24f02d1232622288c78852108a396c72d0f8522e62b08556916f132c40b48b58496080a458c2db03ce0cd2456c6cf0d9213bc41448a98392397a452c6910b092256217863490c309240ff47b388061832112c61f044a1eca42bc1f30af92156109815a90a70924408c16902f62042428c15b0cb205ec34781690cd205cc3cb48119022056a424c5f50b05211e11d8168908b1b7426d83be900b1144402483d889a0d2241dce790df908c60ca8231034120e6222834a90670e8c19f48319bea196a415c6cf0d8e0b642b9482985be15ca411c28d082109ce19d8ead029509be139831904dd1e6e127816b0cd606ec3cd481d830e05a240dc43b0849130625b84c10a9d20663668573062e139240bc61d084d204e711833a9023084c0ff480f87fa15f2406c5f70b05043607b8143021a153a405c611101315642ab480784961f3a402c24f016d20060bf814a8ff7093c0b547ed9cee02da395c72b06291f8639587c28fa7124c20847d189421062354c6a91d151f3e10c81fe8f9b19a42bf81688f970d9c1a447c9849607fa3e3c3490f8b38bc20a47bd8e621ec40ff47b38552083a155c2ab0f651eee30886cf0d9a1c1437383348f7308c40c681a08f6b101404847b385620cd23d7c49f01411e961098156860b0c1409a47a387460cea020c07f00811e8610982008f3f0d941a4479b8dde17ca3cac18902951e1e17185728f0b06ec2fa85ee8f0701fc394865700811e062b587628eff0b5c0db477d885e10523bdc81510d11dde08580528edf187c159820e8ed310543b3ce21067d1d8e3088e388ebb07fc3b180b48eb312b420c4753877a0d2a3a7c10b01451d3633584190dde128436740ab87da02aa0b1c13d02c51d2609d8e408e8f011472643138e260c4a3a1c71d1cdd1a7638a869c8d371c5434d41058276041237dc7110df51bf638886fc8def1c4437b46f98e221be234cc7150d311b7e38986de811704fc04545ff8e2e17fa067c13d019d1b8638986e08dcb1c4c37246e38e261b8a2fdc7170bf51cce3e987a08e5b205c404472b902e1e1a000c7c500011c963e287b28e1f1f143b4470d8f8a1d22385c80b0ecd1c26405874e8de3202c3a346ed90561fb2375c82b0f491ba6415879e8d5b212440246ab90ae201a354c8570f7919e641188328cbf208c3bb465790761d32329c853103918f642987428c732144418462d90a2206a298c8190a61188e40985308c1720442984609901e14c2303c80d0a610c563e783148bfb1f3418a40018e6600022e6c7250001169e38f80450e3217aa094c139025104ae09c812a825b04e409642678b5e099a240c5150901122638c8488820704fc081411d808a04722d2c28f1cc902460a380908227050c0894135828204d2098c1410261164e38f860a8afb1c7c30445758e3e181a2b9c71b0dd914ae38e86ac89cb1c6438644b18e3a1aaa208c71d0d5104be0a0812e87cf1c6438543e38e321c221f0c71b0dd50f7638d86e886f3051c1bc43bf862a14c470587d086af042c07d434f8f8e0c5219cc3150fa61f42199c5b3050716ac6b042678b52361a0bac3e70a6e0f82037c02700dd04ce2d885a9175d049643087a2820f37ac3c540c38d0a099c19c40999bd61eaa047c62d1551021e22a834a808b0cc41968087008a15942b9819e808b021c0ba80450266030c2bb8106808f0c7c196826b0e3a151c29c873708f20124516865f146501160438175010e0cc419680450aca067a022c08f0962011c04785390a96015c1f28331008a021c19681250e5e0a0c04c8577033d0a0e2aa871b0e320acc3644125808e023c39585390a96015c1f2871b063e0cc40e98a0f0e3228441938125057627e414186b513be194c5e842838aaa0c9c18f81250576083c04381510b4d04961a78044820f0cc40838086811f021c2b0856d0249021e043856716de021c3ac85730a72152c02380570ada0f941f18678810f0114023805706620cb418f81cd010e023c09980c30ad615942b783dd0e5609ac3ae4133808a155438d8719064e0c7c36486c709960ad2061c04702661cac29c854b00ae0f94198831f039a011438f871b0e320cb419382b701861cbc1df8a11141e282c4fc85a50d6a158c5ee826b0de1030e193831f056e011c099872b0a72152c02b83e50662073404284b113f1023e043808f0aca2dba047c087008a011c02b85550e361c642a5853905060f94047872f0132132c36340998a72152c023805707ca1c64198831f039a1cac1df8a110e3e282c2d28563170614e42a5804700ae0f9438e8a0d0e1e0cb418f865d0de2188c208827106ae28240538205018627b404c88c8811f011c141872b0a72152c02b83e506620c7c0e685550e361c6419383330b9a023c15d8563042208ec2588a11141e27e41ab86b517b912c602383e396b60f045bb43578e361c645088a0f13f2104435a8b4b0ed62eaa199c0450666) (ReplayFast.packedGroup 6 0x292549c14302820c9418e89e691170084569402f828e05040a18145005d1d6e22782471c2500be3ad802f11152a462a68543076d2a3e451802f12352a2621186450d0529f653e8a8916cd2a360da8a8b828e050c0264a89898e2e142d58b70950f2d7c0148ad2950b051c0a1804e94fb1de40a38143009e29f2541c17f15e929fe2b486190aad29f65618a7b804a2d7a3bcc54d0a860eca094c36516ad0416082812910e21de210dc0cf0436048a53cc2d30dc129de30a820c94eb20c41014a7388520292538c61f05521b22521c36d0d220cf4521858494df08a47494a6d86ca152a535c4af0831222e44580a910dd297e1de873c94bb0ca41908287036e055a52cc3c11c0d11ee0f283f7076911de23d853508ed295e02e82f50259295614481e902da067a528c2850d31293e2578416949b1a3434284610a5506be0d781b10109292e20a8a479c420cf2521c7db103d29061e9839a8b43159c2d04a3f87b20e6a51dc741003928e62278414946f10a404f44098812024251ac3fd0ae928ce21480a094630c1c1f34a2d8aba024a515c36306751a8e35183f2944f10bc4f54a238a2e1b141f14a218d96287e36786110ae528762f58a1b8be607b43064a19874a0cea4d4c9a90dc1285e31e87d7067928561b6833a9427123c23c4a1180fe0072503ca070039283e0ac82db02b5283637487c094171a1434684930a55282629083e6940f1c343ee4a0586ca0cea4a7c521129d280634888db91b616124ffc467084d27f61b1833c93f3131c40b49f7851227d60f782d7010927ce0c785670b4527be0a181451ca527ae4f5833e93db1ff420a49eb9c42105a4f4c44f1c65279e15b80f493a7050c0a2809e931b1884211495586c6160c1a388db8fca207a458c51f025d1eee05b834b0e1e1f9a3a1c48f0e3b146c047471b8ad21bfc34147198c3e083a331cde91bd60d2433181688ccb091c4b4463b892612c2314c561101514be294852d0a5e1ad417688da8b4f11b430c84228b0f0a5c3a1454f9d0206b213fc27f0c521a622a3c1870b0a274c0b445398c1a0f842c384c1901615ca219c63b0aad102e263839c866b185c72343318a7e14f42998005001a11e42398619065a07c427884f708490cb627684f3084907c6029804f03e20242193c3b10735011602288b0863f01143dd410d808a043215fc04509810aae02282aa857b011421941fd808a07f2047c0450a9d02160228334808f0af418b82be808b01140238b5a808b2e2c04285a709420114193831f0e361c64365839f07720a6c4c6861116fa0cb41988e6108162dac4f38b830a8e14e41a0844d08e2023c3f1834a811f1c7438d8df51c2e080420a862b011d169e5b980851716102c5b589e7008e19945ad85a916ee169c1dc8e32808f255450f4045810a011c0228e5093cf021402380451ccd278e1d083b90735277e03c899e9397037449749bd80421cc24dac635082e386c41a498d808e26d24c2c757067925564de8b8a92a305ec0ad49378c42109a45fc51105f23a623b9c42f0ed11d6e47980a9117d1d1e49b898501b6296239bc4cb01ed1c7e470895501c625422f3c18702cd152e22a824f024d030e12381fe80f329a406d894480db1d4403640478e3e1c6402280c30bda17ac023854b0a723a7403c4541895a105a0bbce850c1504ce217833c826337d40ff40c396ee011c0994085810a2dca023c5530e361c645b9804709421b1c042c5ab170d011e50f89bd16b61c64022871f0bd60ee402385530bda272c06186651c66021208ec789029d030e022871d0e32151c29c80c2810b011c5b5404984261d3a023c40b0092179c2a084a102620b441dc804708160c9c18f898d00ae0aec5bb83d1023a06ec4e58737010a05dc752473795fe2c8c01387728a8304c41ce42d189920e72098c5e7072a04c416880770a9615041adc3b7021603da168c54b0aa6179c1ca8427008e011438f871d0e32151c29c835b08f21d1c3428177139504c62f38395008e102c38d87190a720c9c18f813105761d6c168898d170e2c8c57f81170e6d0b46022871f0e32021416889cb0bda2dda4c6cb770bce0f6456a475b8eb6011c29c85e7072a154c2a38479084d25f64b98963015a230a3adc9bd16ed1cde4ba897b0d6625f22f3c5a708161d6a024c5af170d011e2058331064e0c7c02385a70e5e0aec0248085000607445bb85e71319012602380030091011e39b846d008d1cde2a980450e3a1c6434180468ba310f421140478e3e152c00580470012272c3a3404988160c7c193872f05763a942a9820f0a96150419880c90736024421183b7013608a40da804c808f102c2a980450e3e1c642a38539065a0c9c18f80050006272c13884790bda109c26482bb1d4a1cdc0428047009228c42e889ee93bb1b741df49db8c360ada4ecc15103691dae124876a93af06040b34987930e08024eace2902cd274e5dc882093a308ec109820c90ab05ec42a49cf87420cea03cc07907bd27363e2834a9397011438f871906620c7c0e781cd07b217aa205c61d0815271e757833a937b011438f871907a217aa4dbc78f029526d60228556936706fc0b349af804e1cc24d6c42f082526ae3c4814a93533ad430449a59c9e02824d1c395099d26364fc871f0e3226344ff49a18f321f6c19d4041804201023c1c0210f05)))) (q (q (ReplayFast.packedGroup 6 0x51435786b107c6025c33986710196022412886b50546036c49f891d015e2bf2151c141028a032c4b38995015a2bf2128c141028a032c2a183250d5e0f840a38137028615341978975114e29a449488cd14c628bc38984e905a602bc241850b04f20bc458586d316221a7c3068a6503ca0fdc1df40898d5e14ec18e83e30cba0f9c2a1832507c2050409b8145094612bc2548251053e0b7c389808901ba0a8c4be89730906182c356845681131c4c0a081450196051c09b814311d221e448c8927015209e4178848308ae2c2c40186d9069e022430342518282050c35940978d62150c19286af07c205040a1809704a21ace07480e30d7223ea128c6af0a760c741f1865d07ce051c0a1831104a21acc15180dd10f20fdc1f6892b0bba248a359c29f091a0a142a183250d5e0f8416f87130952128c0a38137028615341978177102a15dc426860d0d321b541df830f01ba21e40f2892a861f051c0a0888503ca25da128c543064a1abc1f082df053e14ec18e83e70b920f8c32e830f04a10c460a0814312f2037449642df8282050c16f430f828e050c15180dd05ea21e448683f70bbe24aa151c147028222141fb83ed12ee17744b7429f8282050c0a288bd01ba230a128c30f061a0c4425484a3028204dc0a1854d065e12340bb88150aee2134416860d0d321b4c2fd897701ba24aa04bc6af0a760c7435883e70b920f8c32e8543064a0f840a38141026e15341978145012e183436b829f12ea229c53488cd14ce299438982d3050a12340f283f704a21dc419c8119019d0a7e0a38141026e0a7c15186b501b626744cf888d0d66266a36bc147026e050c0a28929128a250c43f88c112820a7c15186b38e260a1424681e507ee0ce4128c84f105e1a6436985fa812f1abc29d831d0d620f8c32e83e70a860c941f08141028615dc35982a5053e0a8c36b80971286036c4ce40978d6a19740a3813702861c54142848d0d36210c425884f012e1c8c19c88c502ee272c06d850f0a16046c43f893b127e09440eb85e90cfe242a4e5c5c9028e0504446847b03ae266c2ef895c918b17240a381411052036c446847b07da266c2ee898a905317240a3814310fe11ec1f689410bba24ea36bc543064a1abc1f0814102861cec4a286d716e11cee06d84e9133d1ad60a08143028a231406d88c082ef1c54142848d02ee1a6a359c5c9028e050409b8143028a25d44538a6912522334533871309d20a14246869b10962134391847b14ca177452d850f07da2052358c543064a1abc1f081410286020435a86b30a860c9435783e10d6229a22cbc54d065e165c306472b802226ea2fec73b0bf91af605482790e5604b235ac14102861af435a89de8d6705040a186b305bf272c4bd420b84be186c106861b04be1bfc105856d0d0a3914149882905be1b1c1578a7d14e2191c2ab4a7d8a260a4c249856d02f2003400481c708e6021420d89d2905315b437f825f0c360b7c157820b0d0a190c5388179038e02142a1882894e315b412f861b0dfe1a1472284930a5616442ab42df84be186c108420b855229c416f820a94d70a1c1384a49865e0c945464a45861217940e9857109c928f628984728c4f1dd40774485890a189c34c44f189e2044a4fbc3e30c5213924ccc47f0a0e14c24cbc2930c9214aa24dc0a3013a068424d84429237009c00048d78b7a18d246aca6b095e1fda468c39d07f20e7a467c6530f15228e21480a28fc30bec0ae89f703411d0e1fc861d065a187440b874308491d6e19d8383068d04ae21b845f0841036617582a70fc204aa017c4a10a8614ec53e840d005e134426780d90286050474f8b4f0286000c57e814101ea0a6c0028007166e1d6c5ab47358a9a150c1d98a8481b32a1c017c147028600bc1ca804f01b21cd20ecc1ab0295036600180d9005e0ee453e84a11c66113c57e40d996ae00bc1ca8a41150a1cd2017c1d90a9229f406c800700060cbc017832b000a067c2a6837b114522ae37f8ea091471524206853b08e62bf45ab844f06ce051c0a288ab119e00444e141d9805e2db206ccad3004e2c7c5b884cd0b562e12055c14702820cbc18e88d100f500be53e840d0a9214ec18e84a115362a64017802d17022a3c23a8a9d152e159c2b2856109ca2a8422884190fea37ac73b8de911ae02ac0438a3d049e2cf2055c54d065e15f422888d5028e050c2e78b430ff6093c40281d91146246c06c80aa91ab05040a28a45132e02a446a48d78282051452489990152235a550cb0b0b522c3a54bca990ab2202c2ab86150a8614ec53e840d152d2a762ac832b063a09b413886151cc52a3e54d8a7d081a152429d8141028a21bc54d8a99151e000c5694a8f8012009c2ac832b063a09ac30a85570ac22c7c266888b970a16bc5ba486f8196002c238402f94fa051c0a084a10e6a001c03d81bb000a00ba39ac88b158500be0018735153a10342a4853b08e200bc20c87f51bd6051c0a28349002a005c4374735863a0cac138840d0a9214ec238814702862b145d38b03167a11441278a8e805f10342a4853b08e200bc5d38b03167a114439a8166805f0c741958271028e2a7420c87f51bd639dc6f48167157e2bdc01783491146004c05a4a9d889a113c58a4a9987360e8454c4a9b87360e8405e8a9994fa12845138b7a952f2a4c2694a958472) (q (ReplayFast.packedGroup 6 0x143c1f683be82030c942a183e10c5215ca067c145012e233406d8a67091a0a1406f81431252051c453814112ea04dc1928543065e046403c85730202033c16582cf144a279400889d9137504060a288cd028e229c0a0897502860be417a82f1010227ec5178251002229544dd40cf82360fdc0f283bf062a040408f88d30206045c067411b83ca046a08cc1e5091a0a1416981190237048408d821a82c7234c067411985a613a41fb81e5091a0a141df811902c5036e06f8097028a23340a18929028e229c0a08975011215241958137064a150c0e180db050209e413e89bb145e28942cb850d14ca02041fb851103c215cc208858700f2197452984e9091622fa0f0c145119a050c494814112ea04dc31286490c86298403c84e3090e26a206fc097028225d40448143064a15342a1832f0e2e1c443898ab714ca020403c857d0c1a176c26040db812e05144668147114e1cac04b81e10386036c0a388a70112165c06f83f714c907860a0897502860be417880810a1a28ba0e1c143012e24a40a08975064a150c16582d3144a177c03c40df828a23340a18929028e229c0a089750a9204dc18a8e8b11a63ad40098a530b0e037c53084e3090e0d541df40df8c4a190403c84e90dc1036e0a388a703c207944dd859714c9025e0448147028204dc0a186b5012e036c162888d01be14942968529090e120c245848d132626544c0899d03860e0404084a30a120ce40f081e5129a0a8c4cd45098a920504140827d129a2584324858689471524195814110d6217437d865d0822189432084a28703152429d832b063a19c4186c4b113ee10420e1c14102860b9c17689670a1a020206fc141012e036c0a3888d0d6a037c008894c81bf050404b80db028e223435a8089026e050c19285430386037c1868279050a09f44b3899d12c2165c4cd83f70a1a02041c0865d0cea265428486fb10d2205439d85df8c8615ca1c0c1410286036c2868081028e22341fb82c50a920cac09b83810962208c39d899f0d9615dc3128bdb0dc2216442d8723102a1bd423d450d8a9214ec195831d0ce612c44fb882281bf025c06d81410112050c06f82e905ce0bb44ae8967010205b425481cf0a1a166629d832b063a0f8c135861f0d99143637f8b84839f0cbc18e81ce895305b429d832b064a150c197831d07c215cc12884a90332139433e876289c3153419785df0af9037e04b80db0386051c0a0888d011204dc0a183250a9a150c19780df03ae07944ae899b0afa0a8c2e485e10bbe26044c5808114420fd428683e10dfa1cec3bd44a38dc2267a06fc09701b6050435a8147111a04dc0e182c5062a004c04a80df0213042440942a38a9a0cbc2cc860c8387050438b87151336165c4ce412582860514539409782860c942a18145012e25142b981250c86190405241258a860c940a18097128a0f842b9814111ea0bac0a3887f0d6a15341978943054618344a084a3024a0b0c1608907122e070c008890083870c9419789d8824b050c0a3887f03ca123414287150c4a050447a853b026e0c7419c834f109e049434e8a510af215ec32e89331202139427081c300ba017c489894f1275070e2e48141028623d409b86bd03862474254891289c3050c0a088f50a921534287850b1276378c49f44a986560cbc2f2816d0ec60662251c143012e25142a18325090b287c1f0445796ea2db42fb8b708547150c19283e10ae6184436782518a760c7405e89f6812f05040a188f505d6051c43f86b50a9a1b44163809712860a1424682510d960a8c2bb845703ba075c0f28907122625042ef885688af1b44365848d050a1c4c0a1814710fe050447a853b026e0c7419c834f109e20bc092869b0cba13942e488291c7a25042ee85df1276244c02f81c285471b44142848d04a21b2c3898143028e21fc29d81370a9a0cbc18e860d128207941fb8339062a213c46982a30d3638f432e85c909c90a8e42e86d10d96022415186df0d222f2c30b86cc8547050c197854d0c1a25042bc8933109e051c43f83f7091a0a14389814111ea04dc2e08747054614c41aac11b019d0a8e24685490a7615342a1831d0db6294432e84e507660dcc1e8839e84a31c4c0a1814710fe050447a80890a7604dc2a6832f063a2f3c12883e30102144415185770c1a25040f285f710750a8e0a0814311ea1444389814710fe04dc151894103ca0fdc19c83bf109e1b6c34e42a38282050c47a85110e26051c43f81370a9a0cbc2be85c90dfa2194434886b1d0a0ce434e81d70db6244c40a85e107da24ea128c7130286051c43f8089028204dc2a6865d04a215dc34d8843109e217c19c81dd03ae079448389131282215c2ef85c90df20202128c65d01122f3c3898143028e21fc2a48141026e15342a1832f0c1a2f0c4a085f703ca15ec2e183391202241c435884f0df21a64242827f0102189449e89170b4a110c30d82110cfe0d5204bc2c70e261b440a0814311ea0bac0a3887f0d6a02242a4832b026e153419780970d9602045e782510c1a12c42958bc31282197431285f703ca1be4431886b1d6a0ce4370827d09c2245c324893c84a3050c0a3887f00260044499859b1201025e36885490a760cac18e809707c6104430886cc812f05040a188f50d6a05143398671123a032c0548afc811314ec0a08143063a) (ReplayFast.packedGroup 6 0xa7c0a188e901520c4424680db09ba04dc04180810a0625dc40a8089064a150c24281410286020416f86cb0bfe17dc5eb408380f20a7c0548311091a0a1406d81410286025c47484dd011214ec09b83250a9a150c197831d012a2054426885b010615f427289770cba1a64312857305be16d4189408381b601e414f80a9062212340a08143012e23a426e8137012a14c42cf8147110a03844b7808309c2255c0eb80610212022a041c141012e03844b785c901b601e414f80a9062212340a188e909ba04dc04a86070fe220544168147110a15242a68977061e020c2fd801312d60dec1a085ad078503862e480db00f20a7c0548311091a05040a1809711d2137409b8095102a20b40a388850a920cac2a6832f019e25dc1878083076a004c2bd896b1ce6252a04ac07901520c440a08143012e23a426e829f011214ec1928543065e0c7427f84a7094a14044b9896f019e25dc04a80e10bc6046c08083e1179e0f8c5e182df0b8619dc2bd871f0aae252c0a981b482031bfc080411b82820d341e8896b0af22eb2080c5490a760c942a184710c3a1b3406f842481c312340a0853b064a150c18e84e507ce197433d86770d9a155c2b986250c9629443ff8970812b025c0a080790a0225bc06784ff12e614ec1928543063a020c27283e70cee02f42b986cc810715dc04b814112ee01e40a188e909ba051c44280890b92040423d82df105a209404a8eb506261704041896c819f153419785dd0af902a606d8141012e01e40a180e1019e02a427f850312e60e0404040db8282025c0a183250a9a150c19787170e221c4c4bb808112f618341288572819f050404b814311d201e414f85490656121c241848b12e225cc4b583810102036c1878109019e12c429589970cea19044af896305be0b3413e82f30e91033e0a08147110a166c06741098282051c442814311d215342a1802d00720edc4b640db8a9a0cbc06d40e18282051c442854d065e0fdc1fa897712d6036e2ca860c815301e40a08143012e23a426e8147110a0a7c09b854d065e2054304885b1c7e02a44bb860d0b2a004c4b540a980f205040a1809711d2038426e829f01120c942a68543015218942b982df062617044b688dd06a1020e0a0814311d20b4c548802d0105033e008894a815305040a38885028623a4192854314f225ec2b9864312be0b2c0098108812f02a42a18325090a036c0a3814300f2037443c80cf12560fdc0f281410152020438880970a0a0a7c044813705be1b2c26d8bcf17ae17dc5e1811b06220a1424683bf102a1b74426869c8237051c0a1887900260044490859b11fd036e0a3814300f2037443c80cf12560fdc0f281410152020438880970a0a0a7c0448549065604dc19285430b921bf443388690e460ed42bb811907c20b7c26d8815091a0c4406d852a82330c942a18a2081b718944318eb510d204dc0a184db0dc220541668487122a192449240cf8282050c05480810e22025c0a3807901ba21e4282829f01121534197857d0c1a17242bb81010dfa0b7c365886510d221ac26d8bcf1d0a033c1888597002223fa067c147028621e409b8285091a1a7440a86dd07da0ce449181d70bc22432054c097028e050c03c80dd10f2141404485490656050409b854d065e02a4495857d0c1a13842ed85dd02022434491807b02320b7c0eb805d07da2b8c57887130dfe18a4576841115d20c44349869513b902a604b814300f2037414f80890a9214ec1958141063a051406d811b019e0c4428683811232032c0548b190dfe0c32067c5c9028e050c06e8879121a01741fb81e50e2e039c282829f026e123406788150c0e1e9c4168871038a0ed452b857b015225a2067c1430a92051c0a0854d09b624bc08081190ad6178c03d8ae10af2033a08dc07901ba050c06d890d012e051c43c8505053e14ec1928543063a139408d865d0622123409084db125e15cc312811914a219ec33e8843124e246443880af14ad036e04b80790a0a037414f853b02860c942a1832f063a036c272865d02360c44246812109b624bc2b986250232294433d8a450cfa210c4938057123221c4057812c824301e414f848d050a051c0a180dd10f20fdc0f28717012e141409b83250a860cbc0bb83bf102a15ec42688ff0d3218942b982df120a0b344ec8914823714ec18e84e5028e050c06e887907ee079438b8505053e0cac0a08137064a150c19781450a1a0e0448c80cb124e02a413c8b0b09062c3c2fb88fd0d3e15cc588884505bd036e0a3814301ba21e41fb87170a0a0a7c09b85c90bca17a4491805f0232036c188850d0702246449380a90906078a06dc48d01b504660a183250a86136c26b892f124a037e248857281b7051c0a1887907ee079438b8549026e153440a8607105a1fc41da83c50aee15e41a080cf86f6248204bc147028601e406e887901ce0a7c044814105f20bd41788081121a2464008873111fe1e64254816d02ca073c5a486ff0b3101e60a08143012e25d40678a6500f20be417a808109c227ea03cc143012e24a40a089750a9a0cbc0678a650afa1834080807905a613a42e48145119a036c533848d050a037c0a388a7011204dc08c80810a221bf4434886b102a0ce41f681d714b617844fd41198a9a0cbc2be8147114e05044ba813709c217744fd8a5b03ae))) (q (q (ReplayFast.packedGroup 6 0x2612186c23b0d110c2e222823b0d1e1a2212ec25d058a1bfc16384a1053e105c3f98def067e0e841cd83d11871097612e82c5053e1bfc16384a1183230dc1288417088a1ff40cc8725047607fc10c8c44858f154c163839c85f30d940bf898485ef0a942578e1285eb0ec404742f389a60042178c21905bd0bb6227825085bf0a94257898685a707ac026425d84ba0b362a982c50dfe30f4165c4c708160b1e1d8882a8553393c06a82a3892a0d7212ec2a30aa60834743825704ba0aa4162cc490b563102154c2a915a630e404283d11156180c2af42a381b60a0414fc42f18890a06128844f181109fe1cd839f07421284513427d89420e841ce4279885e094620a87f50fe637ac6f7833f13c60d2a10dc7f9082d079e2b78a4c83cb00a452f409783ba025a0f1c3eb133107862ae87e083af004418f41cf851229720e2c0210b990676004833080f70fdc03d419b833a0ca40cd41c38ab627ca0ccc6171c8905de30b871a82db15b445441658c42395a0a9c1451c9502a618080a882a30c0451141378c420842090c621041d046e331858482330e841cd4109885e040641e844d0f8903e61b6833c81c70c6c194826881c3137c1d640df88aa0d2206dc61b04c20832067c1e7039902a6362851707cd025e01d81ac812b15c42ab40898c32390a041c3d9073d0206197831d039a15b40e8407b83ca17ea03cc615045a083a008c141028603e40088b1e802711343b540118a920cac0a38141026e050c1928543028a022403c808301d2038c45d8873002623dc38b81e507ee025400885c900f6020408c82ed07c21bf447d886310ce217c26d82c71d6a1c8c30386e1076a123431285770a5623e203dc0110b9202540a18079010603a40a3814101c621cc00988f707ee1c5c0758137064a150c067807b012e11ec416881509b6135c47d80df11e1025e03c808301d2038c0678011012a050c0a3814110e6004c47b83f703ca1c5c0a288bb011215241958137064a150c1978577012e197437f83e1179e23ec26d82c70b86182430588150e3e3ad474286e10c4a14ac47c82850af609fc18a88df11ca0b9c0a885a511ce097c0cc40978aee050c0a08549065612c447c857911d615242a6837c80f7050c0a3814110e6152419585610ad615b42b485e50bc612c4471807b11de23e40308aed15b22b8456785790af6198c2e640118282050c03c808301d2038c00988f7028a22ec29d831d012e004405484e50cf602f433e80cb11e6239c0568b0f161617dc58340a98022189404b8095028601e404180e9028e05040718873002623dc1fb81e50e2e051445d8089026e0c942a1808114420bb41f08bcf17ae23ec2fb84db058e1b845e1885b10ba159c2b2881506722d245d4848309160a0413c81268023025c2aa8095028601e404180e9028e05040718873002623dc1fb81e50e2e051445d80890a920cac19285430ae6004447d86cd0102136c1638bcf17ae0bb42fb80a9178612342b1841111f1025e04a814300f2020c07481470282038c439801311ee0fdc0f28717028a22ec044854906560c942a180970ae623ec26d82c70022020436582ed179e2f5c2fb8bc30152120c245848d11e623ac47c84110b1e19b42ab40a9828205140a188bb0a9204dc30383bf10be09e414286fb11ce23e432e88228023050c03c808301d2050407180a911ca150c192857311f60b1c26d8095028e21cc00988f707ee1c5c0a288bb011204dc19780cf0c123ad437185c30e3e06d40a880108153020c0a0807901d2038c0a18543064a15cc47d82c709b602540a38873002623dc1fb81e50e2e051445d853b026e0c7413e80a909ca1974067860b077e3a14173827f11ce143447c40cf828605040a288bb09061234479838111f102a603c808301d205040a180e30a860c942b988fb002623dc04486cb0b6a2f3a04bc095028601e404180e9028e05040718873002623dc1fb81e50e2e051445d8089026e189404b88fb09b60b1c370885b102a121c241848d11e223cc47c864907022394040827d0a5d025e3128095028601e404180e9028e05040718873002623dc1fb8717028a22ec09b80970c86193c47c88f1050a123426b860b1d0a1a742bb8456812f050c0a284910149025603c808301d2050c0a080e3028a14ec1928543063a13fc28188f30102025427283e70cee19ec2ab86cd0ae6192c32680a4812b050c03c808301c603a40a0850111de140c04083250a86178c04a82c7058223ec47285730c9a10ca04ac08300f203a407181410286140c040850111de17a447182e90b92051445d84ff11e60e0447c8285028e21cc00988f707ee07942a481370a9a38f42bb85791bc623aa009c079010603a407181410286051c43981451176025400988ea812b05040a1814710e6051445d82a30023004446f408380f202240a38141026e050c192854d0a860cbc14f809711d2221406d80a906220a14041852707ee0fb41fa897712de25ac2be80cf0bc214e42e4808112ae0b7c17b81d705a620ea041c079053e050404b8147110a020c009896b00220a8c4a5408380f20a7c0548311091a04dc0a08143012e23a426e80db010602042818815105a216c4348147110a0224192854312ee038404a85c902321bf437b83e106161a4437082de81c3172c23d40958282051c04b888500f2) (ReplayFast.packedGroup 6 0x30c42178c2c8af70f3c14044d5809a1ed4029435185b606d2176c0c105da0d4216ec23905ba027a18ac2930a550bb617685990629125614884951c9d0c5618a84d48af30b5409b431585da0c545748c7508f616ac63f431585da3064109831515c611ec16243e78de21e3a176cc3d053e0bb42bd82ed04260f9c60f8c1d0af2002460245c384be05e2176c2ed18d6315c00484a318210bb610982ed1836314c18f8c5485db084c60c8009062a31a41768c0e894728e41b28a4686a30d4425185998b320e022e0c2bb026d101620283b28b33154c2148425098e0b12251cc390182128c26acc1904260f9e1f383151881128e1a88c190946030410982f889472b3c2518c2e86a30fd41a84479820e0d1a1c3c5530aa216621a8c0c1070e054e1a8815307ce084c18f8c40870f030460c847918790c7e18f838688f3084c61c847905f230c223cc47905f230ba23cc11d070d07f6708841482a731a42d68c5c821f0d944c240c18182043c0fe41118222014a092c7e70691043e09284290aa61d3c1fa8423084a028c050800d0b82043c2b984950a26023c2af85530aa200240a984791c9e163426a8319065209640e881788b37315c2178c5285eb0bec0424281875e0bd20fec0c1001a0a04060800903fa0e042a98423086e109c0f585c1098e12fc04785290a6107f60f585c103fa10dc20d838109530e7c468871c83fb157c0f585c10aa61d3c05180a1084a043c24a85130ae611e4047858d09aa07f40ba85c30b360f9c10c8c43095228a22e1cc210b52308a0fec495075e0e6c0a981fd07fa1a8c72744d58aa614a430084d50dfe05b470a45198dfe1b1a097c519025d12a62bd84a9077631822e0c43b0222028a0f5c14502860272048c1eb012116f622e808e82630534098878c8b77180420083f28b6b0f7c28a851b126d0a06060800d187a030414083808b3f0024604428198720024140459b989616b4626457f8f1237bc31c814d067a15fc31945998dfe1a1208ec3a1073a128420b89b50fe6171c08e4579889e10543f98def0af1165e250858f8dfe0b1a2c6c25f0419161e222879e8af731442d68c548af320cc61045318a6214e62d485af18f114c663d85ab18e514be29083e48a1f28c434444db89b6318c2d68c7289b716c461d40c181821306621848b8b52310222bc4eb09e60e721fac3f51889097612e87fd0eb10fd62178c3c818303041c042cd88ae1e6212ec02b000109460058c0a8183094460c825d0aa6154429482cd0852130424580c107a20c9c1cf855f024a104c1ae84450a26136c1fa44138aa2104a26dc08f08b6108a1fac42907ea05fc00580a1182203341278169137e02d21fac429085e0fd40bf824f02d202843cc80cd0e1602d2060c4290aa6315c2178c53084602842128495018212fc23c448b885214a42a98acf186230a421783d1185a0c9c1cf8423097e122a260c52915da31f462c84c1085e0f44636832708ca122e22d808e859b094460c825d09160b3422284c1187215441e8839f0736002c1ae855f07420dc42c6833f0bde17ac3eb81bb0a2e37a40b382bd0ff62a0a260c5290aa22bb462c83d1064e0e7c1ae855f08270dc42c6808f07bb145c2f542cd8916104c1ee840d059a0f44005839f07360e8419f87d71bd21f542608c0f0b56136a260c5510f350b3656c847b0599117e22f843708450f76294855115da31f462c83d1064e0e7c63b84bf098e023c1ee8c808827104c2608c5307a20e6c1d0833f00161f5c606817f1bd2232a260c4c11812002c61c44c1849e10543fa8de90981104e62c8c6d07a20e7c1cd84a107421d9c209448b8a5215446198acf18520f44193839f0736157c1d0833f00161f646038e1709161114228835d185a0dc425f808e891712846178c31159e104c61684bf098e023c61a83dd87ba116c49886d3153d094660c825d04a2143c245452d819a0282292c4c70849143e14f84290a4a11142a9842318d2143c31e836502fe1e2c3eb833b0b7e052a292c4290a4914a61e48527875e0e6a292c50f06ca1d04288c7df0691143e1b2817f01421436066801e8a131f9470d8503869614061dc84a78fa20e7a245c4290682154c618842f185a108c0508425092a144c0608478890b1a5c19e4251988a12141288381094e122c63484e1088a27e416244e9867a138e75e83488917122c3c78835090e1f5c1b2817f1002198c2de862e89c3121c3eb8deb0f3d136e60684c71825135e12784c182fe05a2253caed18ee31b42d5847b1901094612884a7089a12a4630841506621d9a254c5ad1875129e63385ad18ed09461288c46890b30cc2428c2e894b06242c24485959e16b46158485185a128e2d5847b1869122e3ed848786ca0cf2242c5ad18560946226825089070d8c084447b898e102c3a1839e88af1f6c07c44338d1e05da1fbc7890f5237da186c30d03fd0fd6629800b18190fb673b80b487cf31942d68c7487130e2420b40c38432030a1f0c7db0eb50f16315858487871d5419e425d84ba0e021dac0cd0eb90c5618a8387867e1f743ec87910cf2235c0a743158b7e16ec0a783150c690e0661d83558b5a31021a8cc1d0b5a30821a6c5b318910cc61c3838b04350c7e2df85bb029e225418ac6790f190c4e2228198862305fc3af42cd98b616ac62a425d84ba0b32187c18106c6)) (q (ReplayFast.packedGroup 6 0x218a4b8c94d149d25be68182f11b4925b621787e092d7099c6c6826712d600346aa496b92d610bc05e8d8892d70a9452787fd0e4a080c1238d208fef0a9425780270fed1666217840d1a5e001c2cc8969804e11624b3c665004e001c62449638436359a4b0c44d19f9257e5dc885283fb11340fe495d873e1b042f54957885e1f1a4a8c44f12a20e3c1c889e892a31cf41c68ea28d730d8c3d386a30fbe12846f786b8929f162432c40e98eca03a405b4693889e1a4c20c494d885e355a428c6110aae2334677845110a1252e466890d19dd25163cc881c8bab1e6441f8d550baa05aa466cd591aa221862b18e6683fb07f420a87f50ffa37a439288cd10c1250e25080829023091c40848cd842607ec46641fd889a07f46fc4941891e1a2249fc15b02ba06340d7493d827204f405841f5880607d2472c70f17722392413c5a303eb07d42be46bb88a2106435f86bb104e080a1a1c33706860e4a438c569012504b6438812c90c7218c65840958c1e02521eec39507ba134a49dc5ab1aa524ce6ad85b31a9924be6ad85af1aa924b63cc89b28fe31fc4398492b9c5a1052494c6150aad249e2d98ca4924b084c0bd8dfe8fe311443858e1b0fe117562ea866a9247114421781fd100d2486228824b0cb63a8c3b28df5016e03a445a491d8d02383248ccc490ec6311248bc2491c1924560108be2922705ec0b4490d88a21054473c24711cd242e2688010920f349c2d78d20920b35d42d78d6e9203341c2d98d0c91ff35742d98d7491fb045c07848fb9ad216bc6b148f98666361a47bc8f70b6616c46ed48f79b8e16bc6e14803854a361a22cc7290cb63a8c057c7751bea02ba0a9c02902a50bce401845885e310bc17842b9863a150c19282b905e523d64c1814a91e7091c1258d368fe31fc440248f1804e045c29fc53f0cb523ae6c686111b111cb6259872d054d23a625782a51073009c08b88390cb51e0e3c18682901f168c0fa880e91cf1fd43fe8de90e4a05a442a886090a3155411b885091cb20143fd80630001238e216842b077d14fe3b280b6873314fc29b840109a60e6246fc45103fa22d246ec60f11af1a7c32c48d38d3e1a0a466c95102d1231618084e489f313e41db463b852618ea334c6690cb1230e1528cfe918318742ab468b848e1a2a45fc18110d522f665d855b191522ee0a28543064a050c195854908862a52454c2470f79229e1238a74911b0db4409488586be10a419e487f805634f243cc02b1ac910e62d687ba883f023c15f8439083d0ea6234819886d30da41d4833a90d71a044d9457f885e08642bf43898fb6386c1c4833e90d316c46c04867899a0e72052c0cd0149219610980ff081e029406680b290c7091c696457f8afe1c8242fc02317c1217661c885b87b2190a42cc79902d1193632686c8909f0eac0108e2485c70b8c364484b885e351a422c57b098612ec1fa4843804e204a057c0f1015e080a41cc65f01e115ee1cf857b073920be0e685ee905b0c0c0e647f7822e1fdc20b48298aba156c6bd4825867e09f613e8416902b091c70647ff854a356a3f8c0e708311fb66c485591af11f866ab85591aa11e0e344830714111bb61d581ab0f050a36146852a85b31bfc2a986cf0d8e0b642b982b51cb614f418c852b070d188e37686228fa3329464f819919451f161c684188d7b1af410147bb8b52358a037c3bd00dd1ed6684855d1b891e9e1b185de8f3733dc2ae8d828f1b35dc2ac8d828ef7156c2ae8dd08ee31ce42ef476b99ea156467d4541885e15023aec55d1ac91c26384878e8dc3045c370435386a6037a3aac3b910711d461d581ab00851d2637f86ce8e8f10bc51c47438756389a39dc02300011cae2d48d788e4707cc306471f84fa3a8a38ec3ab14551c6e21789fc8e2f008c39846fd81861bee70086ca80d71d4403546f98f62080237bc45504961eea37ac19f02ad1b8e214864a8dc3115405b46df819a02c236ec4cd073d1b6e12386d982fe1b5e4c1814c8dab33842d58cd88da70d8c3f387dd068e278c5154435886a107a284c44d049214240b446d1848e080a284c5090f311b2e0c086b28d7b1fb43d546b9873a0d8c4e746b58dfe17b2359c24702d11ac606680b48a031f9c3fe8502868b14041a246ad8492049a351c44f1c62177a34ecd430b52351234bc3650dc90c7e2178219063d1a562d485af1a2109ce1b6818904e51a4e3fa8e131cee19fe07280b68cf716dc2c14675889e09722dcc5b90b0519ce1b285fb885e17ea336c365068d198e217821b895a00ac10d464f8b5235b2325c365090919266a986438b523552320c5590c57154437f8a1b1155182e1dc848481f3388c07c45ff873e0e6c25083a113d517ee19e8ebd0bbd17a61b187891bde18b40a58a2b0b8a160a2efc44f06910bb631f86c881830bb400680c0862314544a3415380563052060c2ed0182054c18884290bbe0e022f2c10b013d177e2a9842308b611942358425096a12541fa8143013d0fd6140808f078e0e6a188c38102a6084c1fa8c2706220f442ef83a1081614c2188c39b07420c421facacd184211ec2d58c2482a70fd40a983f51832084c2ef83a1073a128461385e50fe6105c61e45e58f12178e0bf814c8bc331942178c5c8bbf0c4461345db8886274a0fbc1f303ee01422e5c39f0736144c27684d28b33) (ReplayFast.packedGroup 6 0x9c2e68de9048e229c706829b1ac60cd430b80d7081a1bfc36786c909de134429b83db0c550b360038c3a84bb097413ec5ad1aa5097604a8d4c815f12b4015825d0e5202bc32d40e5859a207204ac0e5001a025413e80271242356213ec27d18710256072800d012907b610981fb03d915fe1b6818914210da601d801c812b09f407680e50ae2025413e80010ffa30e467788e91ab6399c3b18d571aa610bc2d4884f082e35542cb8bec812b09f404a80ed804e30e204ac09301ca09f46a8857f0c920b642b88c391aae23a4307809501da356c14d86ff0d9e1b24250863f1c1e3a8a16cc0010b3509f600280e581ca09f416c80070d7a0c0e4908d2485b3345c13ec0e5012611646ac8d7d000e311c013844a83db1b7c05041e7830223d2072c0e503da079c16c800719ce1574613802712361ff4691842f04fa389216cc1e703da15bc7338007184e23a469341e783da024c181800705b2079c1b486650b9a37a42608815030e35e2298cc19102a33e216cc2d90896009c162444b830e1992181c1ed0ade399c07281ed05e2009c18183d1073e0e6c00384a10742289c4388c448607001c29842f78b5e310a178c8a71152199442a88c285b330fc4748d7e83db07b4072809301ae07e4677855d1aa6355c49d842f1ab619243a182d917da128429484170c561ff448d885c83db24ec6ad83350c9103ae45488550cc9039604980e50cfe03ac0f681e705db34842d48d1e83cf1544003855303cd03b6013865b1bea1d94214811701d907b62a880070aa6024c17882f703cf0f4437f88ab0be607b40e6831906060bf40f382ed070d0bde17b81810cca0da601384c085ef1e342d487ec81d7345c0728093048e0bc433187e116b22d546a982a1053a1b2c0c087990f261e5c33288f50e161f6c70d87891bea03ac0d382f706d2105c0a6844b0b31039633f80e50df715bc73346bd804e309a072cd170126091c3318d510d9606043cc87930cca1c2c70d878901ca03ac0588417029a0334349c4290426028233fc0930cfe1a4c69380930d2623a40038c268d271a4c6bf818112cd1a4e12382a511d2080c3d580071bd21b2c61f467f8126356c1528d170cc7091c10186fb1aa103a638f884281cf113c12380e90d2603ac07386bc81d3091c227865b1d4603a445340938126175622784a306ca10a41a486a30ee21f9c07580e70e1e1c9410080b30a5b084c29642f78cfe080a049c2f7001a024a076c83901da219410044af9b1e198c6b3430b8ace202a049c09308a2092c47882f7000a30e2049c0931ab10bde18580930baa12bc2b2880b08b2114412582f71a4d116622887f112421ec445a845901d639dc3fa84188d13359c2d68d84895f1594257880b1b2512be25782a51072001c62345d58616024c6ac845104960bdc6ad86291ab2345c12584510fe21752185c689061610bc049821b0fee258c4918cf10eea34623fbc42f0fee114412588df082a1da447887f5074239dc5208459184d1fde692842f000e311c013891b0b9a1ff46f4829f102a362a178c42f05e11dd62ad890c8d130c2c21780931ab2114446f84150fea345c73b8459900a0394490430b8126355c6c78451049623c40038c4481c7156c2ab409388b2038c30b80930d3e15640158563061511660498663061b16b46c140e3861a003404984590056198c07185590c1e086c21488d70b66084c454823719d5038e0718d908c73393c29e811288b300ac2b1866308b21564307869f0617086c21488d704261cc4185825c88b300ac0718d3902fe1992071c4ad0056038a186c09306fe24ca185c4450f620c32071c2a508b1024e04980e3061618e4430855b19e118e600688610ab2359421782190d121ec43d487db0f1218e419f814f112a171c6b0468981863462185c09301c6353208ec42f043218cc20a830b03fd038e08e800d023a21842ad8577014e07e40718825000e1a24217876a8d131dd42cd40e38c2e158c2a2846106e21a84344868302ee038c38087f6904b047443085590ab615dc0fc840d000e1dd42cd842f117621143c68c4507e71bb45fc426987e609a23fbc2690afa0fce14483f28f5b084c051477592362b4c422873b17bd04762b1880b02391b462d48d52823b15dc430855b12da04722ccc21511c504762cc87e119de001410c8d531872009c08e8e248b371ff43ee88248b33355c2178d1719de0bc606187b105bf1f6c70d88248127024c4b58d69017a356c16f842f1b210b7e003829f0ffa246c624429f87a2105c250839e8127024c2ac855b0aee0b7c006829e85bf0a944a6886312da293a049c96b0ac60bc404982df0b32166c2f0c42f1ac9166e3fb800518751666152840d0b3210bc698824704061ec400389af0bc116661528a4f0fee1ff43928203048e001c61542df854a36944b7842f149e0b7c3fe82130e4a080c7498247031e34aa178c8710ac6166c006800705e210bc2cc82471a4516661e882a505ee080c22287b106ba1f6c1af89cf07350bc61528a4f0fee1ff43928203048e309a14fc007054a12bc178829f004e045c07887750b321eb436842f1854a293c3fb87fd0e4a080c1238c1705e230c22cdc2a5095e10344b8894d031e00144b989690b3525ce16f82131d2525364a687f7000a306c1788c5692e30a944b88863814e1ff439282030b56))))) (q (q (q (ReplayFast.packedGroup 6 0xc522cbc15b0aa608322c6c61b0b1913f64fa815c85cb13f417285728967182435584b28b0312b40774539937a21621f8c1ef12690eb6102848f013603ea0efc18106c61bcc4aa8539068e12143ef84df0f1205341648909006a0e2c1f881df075a1fbc39981ac82232a2c0478281022114e637985c512a90bd60c383670a950a1e14382f484af1f546f48deb089a09243e6883c8443095c110820c84bb1bc43ed801f04ba0cf227bc09d014213dc0894531889a1ab2285c5650aad129e0bf89d5029906460e3819102f1126e01388fc891f188421242e988ae0ba222cc22901b5112e10f825704550fd630d825f0ae21a321dac13714d60482115c6210419083e30a822b041a0784107436b8c2610920f8c1ff0f5637ac06f4073809e0ffc03981f085d715541ce8425084e13cc174c48f09510b061b38908853f1ebc32c426f856e0bfc07b421d885e292a10ac757067507b60df8d4481171564494405981161ae402c41199aae018e217859a80b3022c225808b048e016408c806318720f641cd83a101270db44d0881c80c7036402c811901263344123840d00422fb410a8d57085e166c3878bb90e4a042c0b5816903fe080c031817b042607b422b849a842b15744388d5908a20ed4486405981b219240458247103a2ee42cd842f000e091c0498059042a122c7068797177237d42cd81ff0b5210a4109874f19b108560498cdb16ea362410d810b046e10fc05140598116091c10a821d1c1a06fc3cc879717723814378870b1bea166c0c3836d003a07fc214805903d908765ef818706da20743cc86f10fb60074019833a842b1b7c5fb41a1846e068206cc08b048e036445480010cb6229c332868b05821d940c08183030a0ba449e8b2f1d16166c73a842f0439036604582470126036408c8cef19a2060436581e702621e645dc82130fb6166c214874f17da00d450a41198116091c2b583d1073e0e6c25083a106d6251206cc08b01b21bf421785ff0b3614c4075c3d319dd0366324808b01d6001c08c83f5011616a42d788210ffa091c049837f03021b2c0f3859b02621e643cb82c9085210ac10a870b1bea080c0f6871f0a160bac22880d9054e00843df87c11d0a1ba434c81ad0bf2160208ccbb90d9614c2075c08b048e024c67c8cdb03021b2c0988bb90426166c214874f17ee00840038c428117022c075844f0a022ee4392811906ca1f1a08cc42f1052204203bc07701f903ae075811904de10bc2ff83d9053d09be0758119011635442ad80a702be165c22888e70832250c007411987a20464045882907a209bc22888e7094d09be1e8856b012609ba1b8c3d90bfd0a7e053815f001d0466217829f0fe637bc08c833e84df155c1b8839f073609bc250802f098a0e8422c844506ba14b46be860f1af50dc666f860f19b90b7e08584d481d7022c0758d510ab6355416f842f121a35442ad88cd125d0b7e6a8855b0292091c6ab85af1ab6252c214885081d7001c123867f085e03ac1b88e0d05be1e621b8c42f011630fc2b2855b121a022c61f855b188e399c29c40eb8cfe10bc62180eb08a223944f640eb811635e42ad856516ea024c66d8d8b06e22fdc01080ea8cff022c123809306fe1aec3968e0d037e1e643cb8e050e16386c6fa81ff0b5e16a4160877b0e3e11446c2867f0aae183c3a18d7a8e3f1c7c21684148e8702f47338d908e5b30fc2b285af12311aee1238d79188636243f68565017a155c6c588eb11ca1ff435d4371843611841b886a106ba203c2ce471f816e106417585050e591b7e0108c428cff15942b78d7c8117057c045867f089e091c04985010e1e1c9405b8203022a0a6c66580fd09420d943514531977214c233fc44f048e107e1b2817f024d0fee30e841e87330fec1cc46638c7e3582165c61d059518fe2d688688bab18642c6426f873e0e6c25083a104dd022e0458cef012a12741e88ccb0dba166667f857b8b5633da24eccf907eb16a467b421b87ea13142bd408b8436001c123817f011615ac1e8839f073612841d0885906d71f6c70d833b023e1062151c49d054509be7518813023f11141af835c8117091c0bf8131042e084c04a866502d223d43cc879717721bc43858df50b36080c214808b19b6310c3a7802117ed022e04a85af042607b405082eb019a0a9c00f80190f860dac02c81dd0062047c045421b814e003c123817f0262086410d83d9073e0e6c25083a10b32165a10dc17f048e04c410c8213012a029c0fc840d19a235443f08d570b2e02f4228847704de086c49789b10852202c308894e8b33114422c45979aa2356405e8d568a5b0dc415e445988321da43fe842908b112be25080fc87eb15ec25e83f488b3091c3878725016b02d429681fe876b10a41238cd117da042c3a7809f04260ed2181c10b01390b36266835684bb0334519421b8ed20e84433892e812b175404a4093812a1ae404940e9804e30fa049c21b012a113c0498005187e0d9401380e88437025435c80950126039c68e40af82ba24940ac4095812a097400682cd0056086c18182cd043602bc152802b0126116425785cd1afa364c2d88de91b161b2c3c08cfc843715bc10d82f18b5a347a10dc02b0126086c2e6842f1bd216b46bb86cb0f36399c17840a581fe0292166c2cd1a3211646b342cd81260b3468c88e91ad2) (q (ReplayFast.packedGroup 6 0x6ac5b840f5822e189c39440e3802214ec0a081430a8603d426940dd8002018a064c325063a0adc0a0814301ea0322065ca8515850326192831d056e2d3c008802f094200541958325065e0c745c28b1f054a20e44538ad3000a3972040c4c90571005600a8afc80bf16b447b405d8e821c8200ac01500ba14645458ac2802b000c569805f00ba146400a80a70656051c0a08143064a0cbc18e8009039a065c72e8b2d02fe01fc44988751102224444784dd059e037428281bd0209017e4f780e280bb038c4f7854d002a0e742a181b515160eda02ac7e302e61cfa00ac003002a038c192831d00aa188400584c9098e0aec1088b5700be032402e405f80122cda02ec4c9063a0c9426382bb02422634214821305f227bc5964055828a05040718055088a002c065826116ce2e042268b5680ab05142a4853b0282015411d886f019611bc5ab81450a9214ec0a08055047621bc065846f00ba017c1a4405d805e1ce202ac0e300120154130800b15a615242a68375065e0c740e6805d00bf017c136405d828e050445089f100ba259202fc5490a8602f42ed405581020cbc071832500aa27bc0d94055828a152429d814110de0cbc18e8009039a00540a38141028603245698ac300aa01fc3b6887d113622cc01e8395115d01560a381431222227c01b89e0802b038c29d81410286150c00a84d11d3e133a00acb5f001614640718009005e1284195814702820c942a6832f063a05145ab8e5d000616d40e68ad3077a01541c982850fd211146f58de901960d1c11d8169002a005c4364055828e050c1d0805f00aa2b0a071c0e3169d02060a3814315160204027410d864a0c7426380110bd60ad2071c00b16ae0cac086800b01c600241368373005e07e40a0831d028a07ac22280cb04d6169c21480010fba0cf20f5c00b01c609b41b9802f0249038e1b9810d0282050c0a2837b001204340fc832b063a09ac2d385630c3207e41958325087a07ac0718238883b146402a437b8836032a1b9c1f9064a0c7400882b5057305040a180f6850b0ef43a98df10725074e0bf81c387ba0532087c42f021d043608686aa833f20c46fb4163891a0a1434c8163109904360fc85490a7605040a283730572070c1a085490a7605040a1854d065e0c74004800301ea03dc0cf86c5099a073405e83df06f6074c19a826d0219074e1a0854d0c8217620cfc1f90cdd04362a6832f0b260cac0cf831d03a604345678ae715c2162c0c389c50b9e272215cc1f90a9214ec0a0814505720dce356886e857307e415c81c30682152429d832b0a9a0cbc18e86b706e60024001826d033e107419a859307ca074c0868acf15ce2b840c389c5134e174c4e0441d83f20ae41a0853b0a9a150c197831d0aa21574306841d149207341db839b0d6a0f9235bc1f90ac6156473382b88d5b0cac18e800904d5070e0058143028a027c35581c3166207ac21481470286084c0048003167a2b640bf875f029a0e843c7804f137a2b12355c5490a86176a337ca93057314ec15c41258002049202fc147028219bc02f86ab007a220c03488968d57051c0a0814310ee01a4439405f8282050c01d805f00722382337c6ab007219ba355c1470286226401e887a8cfb0d9c2a3c6910a8d19be0a08143121e017447746378ad6394220ec53b064a150c18e841c8bdb001c56945eb8282050c192831d0e6e279a28cc325065e1cd40db44e7877a0d1a20dc41b013d107615a890a87bb1cc43c7434b87820d2a104c21308521d7a103c3651025074630b8518838708dc0f54155865e0c9404081b6821b051c0a084e6810306d439a808102de050c0a289ef03d6027c086821302aa106c0178395083a155c0e1800306560c94197831d1cba2d3c4548afc83870c7406781c30ad61adc5ba41c38656050418e8145001e032c1358a7f0ac619f42ec416f8a92050c2a1814503d6027c11b8442810300140da82070cde17b439a832f063a07442a6808103860034306853b0282050c19285430aae05bc0ad8209090217ac4ae83dd07c6276c07a42098022082408641c38a921534738818f0ab6056c2ab85490286150c0a281c30c6e110c04f466f840e0204197831d03a206d42a4832b0a9a19bc006855b06ea155c53f81c30c261042337c207036a0204197831d03a21534306800d0bda14ec18e8557118229fc31083e3021a12042f54207801a06d410385ed82aa07aa2ecc6ad04da0cbc2a6860d0a920dd435585d90b162b841e08b9c84db0db41b28b9c840f15342a481b506ea0cac197831d0bda215c306856d031e070c2ab815b02f20024337820704d917b62f686b70d5917662a6854906ea0db42fb858b1406176454046b78b522dc2356c54d0a760f942a48375028e05045d18ae706ca139e4ac84e7113a01a444344e7828e050427346ab8a9a14ec1f2854906ea2b8c5d08bc706ca0f042c545ed8a760c9418e856d0bde17b42ab848100221b0c15b8e3707c506d6192832f036904362a4853b02820c942a6831d0022043415a425384a61a6a345c7dd0fb21c9433c82010c6b1adc31a40d381a6028233fc61b0419182614b81ef033d0c0618082ba843f063410f859689fb156c27e45f98012321227ec4fd1d2515e612f85790ba9170e2b885c282e305c40ab44e5801a33ba244c4e50912147449b43158926) (ReplayFast.packedGroup 6 0x182611b87270342182432c45818ad60d741fd839a8a87131c0dc442784be3a9a1edc5510aaa19621c2c3630a861f2a09fc3cb073504f609e8b1d07b60d940338b650d260e3c1dc8384827b04f41ed813f06ca006c3a087df00562d7421383b90cd90f6e09e813f07b5147e1b2875a884f04f409f8365003618f43eb839b0742281209ac51f02690f6e1b283da87ff0a0421343db80ba006a1c2c72f16b90c7609d81390b010a56246839a81670f6c18e40b188a224ac402406781622bec03380091669019e0588afb027a04fc1ff8b7900ce2cac0bf80190c7a1d043eb85cd0fbe0a545aa83650cda0cec1dc83a1070a0e6c5ae4067827a04fc0d0817b003218f42e680b3027a04fc00c87410fbe1bc43cc81670cda019c0018ad087ff04f409f842f052a2d541b28a1700350a56058800b15f502ce0058b5480eb0ffc03a40b18d322cac05380b316aa02c42e6800d000e2cd45688029004e00845ae8b1d158201640858b4d0452395404e828b052a165a058c13d027e04e431e8e77003202c40bd823b0b2e00345a6824716691aae1168a768d3304f409f81390d321e2c0598b55001a2cd40bf8019029a1d1410987650162201411d824716fe19fc5a640b3827a04fc09c844f06ca02cc00d87410ec11a6609e813f0c7a006400d817f06ca2cd40068b548d2704f409f801b12b619b2337c2291d0d198e49a8e5484c71c1c1318a0a8b1b08b42c642ab8f560aac73b86b082e305140b841f1849607c2326c29f13490d4e348845504960d4a325c3631079190630e88b88c4f09c40c5808484ab354c2d68d4c843f095410f46058a8a39fa035c02100fe01ac2e6457d8c1a18a42be426b85aa09aa28ac51507f2023a2cbc2290b2d02d63b28df5016917de2ad8e6282830bec0ae815b051205022f6c499128117ae2b188d28bd31fe420a45db862e0c8c0e645d98ad21ad204cc087013222d222ec619084a108c25a845d011d174e0138117089e23522e8c5230e5d02461d58a0480eb01d4048419783d2065c18c81cc80c301840b345cf849220722e0c6ff1156287430287b288f30d9c23c879487cf0f9c00e45bd86ca0db467145b78f3e3af450242dd85ba02822dac18104921b5a2c9c36d0a91162e07b813501f515ee0858357000e04d407b454d8bde0c2403845498492151a2a1c445118e0cf211cc323065208e210ac36502fe085229dc3ab0356271a296c36d0312085228cc181029914463f287db068e278c19d4505874216dc1cd83b912a90a162a984c9050a109a27ec437011d11ae27e8cb708d6369a27ec46908da32b2271c43d123d13764a4809e89a3125404f42858aa613241428424899f0d8c271871c89530db40c485e90a210186030801c891b042c03942058aa60814326432d926e0a1424740c9873a186419680c888f7000c17f430986120f8a08fc42f082a047c19e446f85f6050220ec0251c49104e30985d085ff0a6424f8e4e826b0bfc09a43fb89e6100404743cd99de354c0d58bec872b35446a985f71aa90dee30c89fe86e7350c30a8d82865f0b5417e808486570534349833c864b32d46448219194d0c761e6808e8623053c756833c85d712ec1ce42e99a8608646c142cf874a358215fc4cb1d4e0eb43b742bd8c2e1d2215cc4230622109a15bc33311f216b46b442ab813a027c10984290f6d0a1e29484bb011d083e0c38a428197083c6778cf701960e8c67883a107360ee43b5828719e610bc325428799ee032c1d18cf1098e16ac67f420f99ee032c1d18cf107420e6c1e885a919f10046008820e850b00441744281802212a2136c01105d509ae00882868437004427e41eb802214b20f0c011043506d6008893e836700441fd41af802221120b7c01108f505560088280828f00442094145802206ba0a1c01103c1050600889f4808b0044022412980220afa086c0110555041600882bc811f0044047408580220212065c0cb01c7396467840cb8af633fc250876b098e289c67940c9802218641cf88d1084e0f542de40ab8e120102040c6ff0ad217ca01dc56f0d0500de21c8662802b15a471b4011802a00440aa85490a76153408885430a9a0edc008402f86c6204a00ac77900230054192832f005e032c016803b0102045c01b81b302de00444f7810c810300440178867163d00ee008802f10ce2c7c0658023002200bc205839b077200ec56f8007173200f600087e70cd900ee2f680150076113c5ab403b805e0e7425080cb00463a8a01cc44f0e7900be017808114f6050c0a28a371c4900de01c81470282050c01d88ed006e222201dc1470282050c01e803b10e502061d28b5e80230044065402f828e050c20e8ac2802300445af85b31709004600a8141028600440408b6701ee1284017888b07360f445ab844f1d4500460648011000e28fc05583b901c606d40178105002a0c9418e82bb16ae04dc39e825f08aa2e02071c325063a0aec0714105802202ac1dc8b1f000e1cec3f381050cda2cf2082c01101560ee408287170f3205a439d87e70022032400381eb02520d1a0f5c9ef02fe2cc2082c0c9064a0c7411d85c080232c7c0828015064a0c7415d8ad30022128441c41bd88a23a8a01cc1470282050c4a988e10072220a0dac325063a004415c82ba820b032414d80e30242084c008802f150a27bc5968ac31bda))) (q (q (ReplayFast.packedGroup 6 0x1c41cd83a1073e1284006856b000e0a8c61389eb08520a4407f810b01ea3332151c19700b20b5415183278b56360a16ac5ab1a850a8e1e8807107360e7c0068327032e1034089856b000e022c20084d302aa0a8c49885e483d71c4c50a407183d6065c1e8839f094215ac1af835d088a3a8c1b6807083d70f441cd83a1001a15ac003840300e20cec3eb8de90ca607ac01083e3184d07ae1f18be880e3065c1e8839f09420e6c1d08a27000e01c461f802117e501c616a83d1073e12f4262839b032e10342b581eb076e0d742a28475097201c4414855688070f441cd83a110250b561e88113032e0b5420685ca854715ac1518e4f011e0c641948403105d0a460518291013d0e6621480b485ab065c206811307a215ac1ae8399073e0e6c27683b685530564507823483c3084416a820c832f0aa4089845680e30f441cd84ed001a0aa42b5800708c213140f081eb076e0d7420185ef00e2065c33885ba89730f441cd84ed055215ac23084c503c207ac1db835d080619dc038446187a20e6c276800d022615ac00385cb09a60d7428b85f300e2180c2ca882d0d0d07861e8856b098a07840f585c488af35b42d58d748803145c12643e38bce1e1425d437d8a6a144c1be835c861312fc38842a987a20e6c08983d10ad60aa41ae8401073e12fc0f583fb08ba06be0d78a1c8553044c1e8856b08d2119422d839f0972100c2a641af86120f8c2f7831b0f65044e1e8839b07a215ac15481af0a6a0e7c006800708ae0c641948113039a0d742f781eb0f65115e26e8113855206bc230844507a21b74089856b00160a4422b809f01fe001c1cf800d074205bc25086bb0d8a30f460481bd188d1b1625082130d8a3a8c64c8d3f11e61ef2362c4a1045a1b1464c80f519a91b163628d8f037a3282362c42f0ece26b235dc655045a1aec0138cd5144e337235dcc3d144e311232ac581004e1af461b8c3d00b230222c0cccf1906335402c8ccc89bb0f442b5811300160aa41cf84a1035e14d4006816f0a520e84109835d06be07ac50e85c10e0a1b1436082710422204c1e886dd0ad6001c1a0833b0fba1e4432a84dd0ec616041cbc397187916065138ca11a8e016469144dd8b02137232ac33b0fba1e440a6817f0d7a33322c0cc8519da036467344dd89ba189c67944dd81d2339225dc1870b050aa62b583d10226002c14886dd08ae0e7c25d84dc85230a4415444f197be1aec60c411387a215ac089832108ae0284151800b1c9d115e2b583d108ad044e1e8856b0226115e498800b02de0e7c1cd84570986110c2c084750c5217021cbc91b19a9044e1e886dd0142028c15181af022613c427d8396846b3a3c0db81f30bdd062e0c5818d010906d60c5818d0aba06d411a8084855f18443738654840b187c157813702420c1c10288ac8e2b154c4788eab10710a26144815680ab093c22a80550f951c4e3eb87dd1bd21e442a981811c1227440a646d7977205340b48213047608aa311c42f08a217a226fc62708fb041c3e543e980521cc2070c7dd0fce0d8c1a3834914561d6c19e850707d2038426f847d0c4518ce01483bd121114060ef84788863111420943ad8302093c36b4361826e0eb4090427b889a1402129c5db1d1d04ee31982e704f6094a09cc43106c20cf2077c139027603ba317c7130e2a18ba207c029007b0ef401e43dd881e0e4a197c3dd100109865dc87910aa605344e8816881b7154c2a880db04c21d7a147c28f065d0766362830081570eac0d580ab03b11dae1fb87068517154c145829104191da61b68a108abf10f42af47618aa620aa3afc6ff03320cd418a86848163045c058475787ae023a04cc29b01311d261af88428e8b0f54047405d80ba007a3a1c0230b391a6e742869a8e670924399473988a2092c05b473587ba189a399cdfd0f9d1cb612486d88b3b06ac6f641f58b4607d42ce471f904e1672113c22701451c4625a808e8e130eac01088128e0f0864313466f804e30f22e2c46106b9046e329811a812f171404b446f8ab608a43378a6f0cfe11bc0ae4647804a0e9444646278312053218ac647062903d601380f4853f10fc14f458187a216022e0c5690b810a2614486268c1f15544ae44718a6e11c218ec02b06390a1e261828681a708bc069453d90521daa24bc53d092d17ae30785ea8a4b18742924143846e050a02fc37f00bd06462b381908a2b156446e446f851211ba24bc4ed0a290fee24b83fa8dbf019c5b2413d827a2d520a3c36f028d1b0e0d588008d7706ac62046b787fa17ca239c6ff141511c62a2847304ca11c2358c1ab1b01181e10c810e8bfb0f6436e42398472395228eccb9049232a2268c2fd0bb60ad2179c2f30c0d0ce628e88c4808b0bf402241e38672078a25cc4ed0a26023a21dc56f08d20d721e3c6ff06010e9e25c843b0841089e26884228447088c113808486570f3c1e3808f09321172126c5370d6109061b1880c809b042c02641dd8e821e246f7801f019a0caa081c18706ce113c2ef81270fbe093412087410f1218b400e8795029a160c0ee8103059217f2021c74b1bde010c19f80ff114501060d583a7008114f629a853d13451ad60e485f28d630f5450e42998532028224fc71110750a6624f829909611ab6679842f19f511ce29b854508e51a6649c822902823a42349c1810dad) (ReplayFast.packedGroup 6 0x1da2284ccef03d633e2281c1d9012a03b425dccef001632120ecc0ed03b233b2175ce1b0fca113428141d983b203b4679424186ca14420ecc5090bae03b406b82eb0c3e33d41b181870a221e6440f85e7103a12ec0dd823b0bea08440f0824119f20f640ec80828483090467b42eb8a12175c07685f105d615dc30f83650caa33f443080bd0a7a1ab4305827e8cab0d942bb844d02121f1c29e8cfb08521a9411686588be31424076857717ce1cec13d8cfd10c2018c29e45d781da30642848575804e0f2a284c0ed19de07ac24e40db81b60cd21ebc3c10cd903b60b783d70aea1424076800302fe0d9428887990d6632621ebc16f0a1203b42938d3e87970d9410389e312110bae175839b073e130c0aa42eb87ae0f2c0aa82ea8aeb05bc07685090cde30f439885cd0f3237ac31e8060886710cc2c242dd86520b72284c0ed0be215d400180e70d5e05fc1b285090a2207743cc87df02ce05a41a4866d047611142eb87d08aeb17c4076857502fe0d940ee87df0f261c841a4866d02ce05a401384450bae08ec6238199188517c607685f1089e05fc1b2879f03ba1f7a2f8c5f101da000c2938c928c5714a431545f18caa03b42f886d30a4e350232ac0ed0be209ec2938d4900c602f46a345f19236149c61b45c18b522fda2bac17f0a11151651f83d90b8114b61b288010a221e3a293c17f06ca14443c787990aea178a1b4c5cd0c7a05fc1b2832f06d2081a278c5690ebd122e10985271c1111de11d8686882305a411d8e910426074a030c17f0cda0d9403043f782fe1de21cac5690dcd010e0218dec81db0e54076800703d61304013841108c600043ee832f142a16fc6c043958eaa03b41fb8395000e002c40581eb081a057c06b8477004e19540608e5088ef00040318476872b03b400385650ade07ac0bf848b1af2310c01383948917122c208c027086a118a1fbc75501da001c0a8800103d6018c23b840308c605fc20883f688ef31143638d88872b1cc43cc81690ef20e542a28c3688c730fc3638d788823060421a873117ee1ac44db43f782a21cc43c784f102950e560c084350e62362c6a2879911b10546011802717bd03b63aa80ed0eea17c43a480ed08ee057c0cd8e5106ee35440bf836d072a14a451f83d9010618ac50e83a102a2104429643cd87ee053a088c21903a503b63a4847701da0f343c18d3b0da21cc43c787990ece35440c086cb1aaa052c0b485290dfe32540d1823b049a04442318198879b03b43a483cd0e621e3c0a581811aa11d2623b880b0eaa1d246ab8d3b063e354a3a4c75508ee202c2bb8e510e92355c6a9885b04fd1d2607680dd0fc117c61e6832f00462fb223bc7550da217c40af874903360ddc206876d1aa235540bf80a70ad20db423b8d5908a2270a2f8c7550be21b443a4878381da1dfe6a8877b83021de639881c30f3215d610981690a4f08ec7484395872a271451a85270ae917c62f887759a7602543b6c003192917c62f887491a7635542b480ed0ecf1cc43cc8d51030223646ac47498ac235522f8c5c90c861d2462a41d983b217c221ac027117d0d66013891c836715542638435073e23441ac83cf036510d622d84348eaf131c19647558e8a05bc6a78007187a1d264d7817f12590ce629289f90c3a131c044846506711b1e0bf886a87a3353c0f58d6e86730ce427a86cd07a21b1a3a2c74503d605bc6b7474582de353a38cc18106ce137c4e881268e2710a4072441184261c62149c41110460a4c1064711889a3a8a252c691094911f623e87948e0b00043f387211bde0d8c3ad46f98052081a376c4450f951916211864502ed1b9e6f48deb0dfe05a40b3823b037606643aa85f28b9708ec2e5437d8e621be20efc18106c60eec1a381df13561f7a15cc4690c32022415c842306fa251a362c43d0b4d1aee1b18a2b0de61f5c1dc8653109222aa346c55910c1143631e850c8d0f084c349402f874a00940174683885e19de1988e25072227aa338c51919ad189e66986158b5a33622e5c2130db102d612580b50fc51716226879e87db113c123812685f3280441e410986ca042205dc55b017507c60bf848705f21f5c1098de9108e08aa00bc2190496115440381f102621eac00b83ec8b772294467814c820f1e7c08385e28b2b08ec3554141845205022c8c469082505061158141024115361dc83e2893315a437f817709320a3227cc39d11a213e21e1c16906c60f0a2a2c249188d14de1248247196d145e49d8d5a8087084c02145139a86200c66c43158b220c52146c683051a1a3222ec61908ba12fc21243c987921d1227ec2a504010f2e1e5875686fb14dc1be44f38f22189a26ec39b073a0f2418444d387f213cc27e408f811e124c24c897e897b12f469d42db85b606da195c56f0c320cac3c144c58c26202225ec7ff19a112e60f7877e896f0a4c3e9433990560ce440c447582de35321e8c19707a111860f58d4e8807159440544018c3a12dc40d43d188d20ce2151c72511690a46264826c83d7002c038411399fe2ff462486ed1b0d01c60cb840d02260f442b5800700e20e7c1cd84a1074207ac60489eb08520a4408585cb19061d241ae41eb87a20e6c1d0839f0942065c51383d107360e840068197022615ac1518d911a4e01646a5808b002218546bf8cff03d6155a151c19707a2)) (q (ReplayFast.packedGroup 6 0xea466242c98abe108c2228469032e32fa13fc5cd1bd205fc46c87310f1e196c6fa827f0d961c1c2d68dd9001611a42098cc684ff37540058469197a104c0618dd2811f009c2e68de902fe236436387310f1e100406b827f0592275c40e81bb047616b46d885690dfe0cd42ec8199070e17cc23383fd011d0b2630e8daf0ad20bbc37f845f08da104c146427f9b5636d4365870719661b146d940ef8b9a37a40bf88d90d8e07e403880ef0016074c10c827f0d9611ac209832484ff37042c88dbe81df01c416480ef1b46169c2af833484eb094401386c704ea07e41c9862903a616b41744275804e17346f4807102fe236436387310f1e196c6fa8275001601c46b18629057909d66d3868d0bc608646d2425184a2009c2e68de9008601c41a786c704ea34ec0bf800b04fe350440e831f04760ea213ac027069e1dec13a800b077e18dc0e982131d22048411d829b0e2a326a1dfc02708c5078e0f18d3c869f0d3c11e834f04fa002c01386c7072619040e982131d22048411d829b0e2a16b464e43938b5a36021a7cd3d004e3534005834f0c82074c1098e91024208ec14d8715192d0d3e3638d62863f35244658c92863b1bfc2b486b70bb10bbe013865b1bea18746578dab032e030c37f8569066a11145448dac85cb245c65142c9995a1b2c6d040ef9b4e03bc6d042bd992e030c6b2427f83da275c6cc4275804e1dfc69d423d8b5a350a0eac071187504b637f8617057a1b2427785728087010c13a8c3c81e306043c7879909160532021c04300e209d461d802b0b9a0b2407885b10b5a31cc13f8c6e81e300ac32d865f063a1cc43cc878f00021ff4256871118e22bbc0c0877b1c12275c0e1814b189e08f412181d5042e07ec33a8759069e03c4224812c859330ec01580010ffa0b242d885ad0eb231cc22286ff0a8217ac63a42c9987600ac2568711188d09fe0c0839484eb010c128c0270b9a18f448d87e7135e1e6403040438086082603880b19aba16b46b64043808601c41c04043808601c4058825500e2082412885ad1a8602540058c9c84a3009c2d8865b1c2e1cc43cc82510b5a373c31b85410f1908261048d3d012a047e0058c96816301c412a80b10b5a009c2d8865b1c2e36042a086291b0502c60388565004e196c70b87211bde35842018d65085e047c2d48e25082e002c6b183a1094201cc64b82e5016207446b3425183021042104c02703c71dec6af41a58d02173a077c18111b1010e021807100d32fbc2d68bf4808701a4038820901de0e940d281e318d206ac021872083c706944de878f0d8635b20d2c3a500e208242568a27034a12b400088130fd60d7c2d885ad07263a8c1dc844506ba002c2b58d9b012a33020d2c2090c3e1dec2d885ad0f1a18dc2858dce81df01c46ae806900e2082407781a51896025412841a58e421d2c6b081ab109e1d446f6842901fe1eb2077c07104120fda034c07104fe353c0348bff0b5a3002034c2090cb6197c07780010fd6385c39887990f1e35341d2841d10260e4c215842d07d61f14283817f0ef2070c0a5816705920694034816915b60bbc13a81e280d303bc29c82ef04ea01a41df80f103f62e2213fc0711a9e12b46a642098056009c42f4197848e23c2038c16f00e1039e0cb8403067101c6073807119e503f603f8367030e03b651d872081cf05bc03880ed19aa219c1d086dd0772036434b8d4e81b3065c050c64f1add01c605080b900e2028436e80d900ee0f4c0018d0100b2321a06cc0d900e3028403880b990ce0e8436e83b90d2d01c6050807100061b741e980770a0501c605c80a1018a133436e80710a060f3c2bd40b980e2028443383a1099a05fc08580f701720c0c10485e48143039c66580e700e20fe42e58527199e09fc05083b9068203f42de83470fbe37bc19d8cd90b7e14b213fc31f19b10286206815f0b020e6c1cf84c302aa17fc214827f068203f42de80d10a2202843c782130ce103f607e8cda8b97039c07544bb99a207ac66d43f999a207ac182ccdb01d716a466c407181d601c42e585fd093903ae07580710b961b741dc834118322f9c010873d060a2582075c07107f2172c07586dc87f301c406cc0e707f233b406c84ba8b97039c0388cca87f30314665407187f21b7443383b900e20e8434b407180e2172c1fc4077899a1b7415980768b971b741e985210006140a290c76f0b963a9a281cc9500b234ea1fcc07101ce0fe4206815f000616021fcc52701ce33440038070860b219c36e83f9099a0edc27c853303a20f9206ec18107862744187407180e2039c5f280dd00e3219c1d086dd07721a5c03840dd80e2039c06e40fd8c52337206ecc15004200043ee850319b216a4217871d19b633743148cd6818b133436e80c501f901c606e85d700e103f630f82b301fa148436740fd9d4e0acc18280fc8baf219c36e83f9099a175c2c584fb076d175e1fc8533076d01c606e80e719a22f940738071182a0084000806319b6337445f840319ad03762eb88670742002c61c8bed00420374363888d1aae35543148d508baf039c2eb40c5899a3a9c15980c501f9175e0058cd08a07336460a884f17c90766010800081cf103428181d901da17d400385d701ce32122fac40d0006140a2f8c5ff0bcf0d9430545d7812a321a281c50301da15d460c453d830e) (ReplayFast.packedGroup 6 0x640018067006200d40c0804f06ce020465182490a8e049c2188ca0810300d403381df0a02059c64f83b903760202033c0ab006a00640038c948063006400180350062326201ac181009e006403880a70cca1bf436587990f2e37d40338035016e023431340b7899606e415e408d8fca001c43c8d4d0dda104a01ac03500cf013c36587990e16091c349821303ce068c0c086650dfa00c400c8071005600943138067116e111405b81150e6e042c2718bf880cf35c45f8874f009a1ddc220808d0765013e033804f02fa01240388d3d1a8206041b181df0a9635146a486bb0746350a033c071009e037415f86270092019c0778d5e81bb00c402480711aba08b46b5404f868634ec0388019009e08b40ea40a58852121a033c61d01b900d601880711ab900ce3cc881f07c500c601a8181006600c403880670b5a02941b186770c4e10a45fa874f042605343c5878f1bd60f82033c035030200cc018806700e2038412380950262189c10985ad04862fd201ac03300620124038804f014a19dc313842917e61d3c1098d7707460852019c0670092006403881071abe1b2c3cc80070fca1e9c6a640318062191c0128049065e06ac6bb403181e20604038836d020600c4139814b00660f9a018c0350062281c19d4103911a0eac167406782fa012400c807103c6015c0338b511a8234f40c080071a7609fc012810284ff113c05387310b9a1cf43cc83bb05fe0c7a0f1c07103c60fdc015827e83c7019c0be80490032015c0388d5f16c2078c29086270046040c0ea417d820e05f400c8003192505f6116817c814b12b4052422d80e208b4015877a814b00ac05283371d4508b6313876f08ee3a9a0bec0490156326a083c0710156325a078c04900e2357a070c019000e1db2027c0490032001c6a8404982fa006402488b7123e1114214804f09c2001c27188b71aae086439686db1ab211b464a404f803201240be88b7057e247c2148007088a138469d4049809205f400c807101c203c40bf80071a9e0d940838bf1009e0e8410a833b04261f5c286830281e305f400c800704fa0d9433b85ad0852041c5fa804f0e9e0e84109821481c335740038d4d05de038401b404982fa0d3c0be80f1009208b2027c17f02161ddc02781a300fa0f9c40040498a4200640248beb020f00941b440498a42000c649844f094601240834275871e0e2c34b422d82fa006413a817f0ede084c11685e30f1e070c1c4842f000e355a078c17d00e203c21a7c5211a7d0bfe1ca8d44809310a40244275800e34ea0bec0710c4e0bfc015817d0c3a051c13a42ff82fa09d4038862700320d3c128887f02fe0d9417f8d6700061a3415e81dd0f510bfe0bf8a6d05fd0d3e0be82750c3a07c60bf836503ba07c421487df0b0e108a0b3c36502fe129c0b3821304ba1e620bec07102fa02c213ac2750687001c00c427584fa09d2198c5b11aa90bfe0018c9682fb01c4313817d06620bfa19bc02b00021f743f587e7095a0d0c3ad433180560004192c7dd0fce147a17fc17d0032001c13e417d85fe09d40be807105de0386308856102fe0d942988d670dfe1a7c2f58685088a038217fc071006d0bbe6b2821902fe043a14bc219079909d6038801903ab001c6a6417d80e2189c00c80ab02fa08f40be84ad0056001c13e80a50e2210a421785ad03aa19d465041d5845a14546c2417d9a7a325c0038d4d089e05f40e9c6731ac905f635580e18476107a055c0030031029619889ea80c3113c0f2405387220e3c71a4043852e1a1200cc04300320d52021c1d5003301c40218627003209d403080a507d21e3c0be802903a6084c10c810b0e9e10a471283a100a6068c0a581811ad6138c6bd40a5866e1abc5ae8b611abe060405582130e9e10a4052878f0f32052c4eb88d91366068c0dd8d671ac601341bc85d88157357c0c08b6116ba00b405585b505de1e2c3c88d671a9a0e5421c80e080c3006413a80710086189c19280290e421d0400087e707d21e640be81d300c20864109802900021f741f4878f0aee042c3a78303085220cc19f833d0f1a0e841af80530346052c0bd834f0aca002c17f85a2869f353c2718d5683a700a40e9417d80520fa43d8802d0d5e05f410982438e9e10a433b417d9bda070c3de82010b5a05f412182c3035a28341534325803201c40218627064a0cde6ae81358216132c45b873706ae031c09a432580e2010c313801904ea1abc5ae8b61064a084c3a78429014a1e3c19b40a58fb6386c19f833d082a029420b4337900208646b282130e9e11040d18777080a0132192c2ef1a9a178c3c58deb0c7a37a403042ef80161b6c64b42e996c21aa2171c115095d02ae28c8d5e814b13fc26c847f07de12ca00cc071003201a201fc3bd005219dc000863303ca1fac19b83dc803301c405580210e421d2c3a083a51c4a10a40bf807f03a6006401f8213014902ae0bf80ab1ac10b2630b86ff05c604b213ac2c9047a09d2164c071008609fe290862684eb01c4021862701e3148469e40dd81e21f9406e42518c3a051e1b28001024a1f7422288c7090d03be01583f681bb037446487ca808701c40218380811f051c21d4043804e00042e687e70c7a37a40308251004e17346f480430c3a01c413a817f0d8e2364077808f04fe15ac005855705921b2c40e823b0b5a)))) (q (q (q (ReplayFast.packedGroup 6 0x7d62478a13126d07b6222842909d1077e1118a7683670f0439e419786ea1c7a0bec36501f901b603f806d0b99059e1e08902829733c467380710b31047e2e4850882070d9c08141158612041621b845c820715341a340fd8782009c48440f186ce049204bc4ab005206f203dc18906da1e5450a801d0b06025c3ce807a81df092c228865b073217a2070c75d19e10376392895e816f23cc28e8c908033001c00c408d81de357a044c11519e100ee340881c80330224006808d0076077c00c403b816e00ec0f58c430b5e02dc0468c48816f02dc046800b04d200ea061c5af194902de05b80898ade11a430c803b011a022421184b5097e037421d8931020a0e6a05bc0a7016e030c66f808d001a030c6a48027007607ac39887991a4a088440a8dde818700ec0f5808d014e02dc0618ce10b5e336a061c00d014e02dc046803b03d6009c3988799018634540f687fa8187092c11682311a4d02de01d84c905a202dc3978421079e134a05bc03b05a2132422d84650b1613ec14040b380422f92046c03b011a07ac2068338811b00ec00c81b30ec500ee01d821480cf0a94061403b856e006401d855b0aca230201dc0b3023e02342b580a700ce00ec00c80b702ce052a05bc03b016e02cc6b38d3d048e065a046c0b311f6019e01d80190166019c01b403b816e057c00c865d011a077c0598037007602cc01b856b011a0afc66988c1016e093c0af865d001608141da829b0e29023615b80b3003200dc3c080b71abe34f42c98d6480cf03846b3401981fa006403381eb05ed019e00c817d189100661a080fd0032019c2d7850880cf006407e806700e233fa033c01901fa05bc0068ceb03d616bc6744019803203f403381f5011a040c00580f1048609a60f58ca50b5e327a121c1eb0486098e6c585a91b09090e12781eb068208c42d78263097508c667083591b1903c607e80f100cd07d60818565001607ac31084c905a20a14006848f126e116c232858b07f607d404d836105261a9c10682ad04e1040e046856508d202244c684b501ba10ec498824281e302340f5800d120d019e00c80fd02fa03c408181e903d6019c6c58d7d086a337a081c0f1001a05f407e8019020613240448d2482073494666856f08d2022448d84b50fba037408140f1803203f40be800d04d205f407880fd03d616bc1184269814e19740f5862104e609fc2d7824f1af209a4349427f83d6241a139c65d014e18846bf8d27075a09a6109820d02420bec1388321057607a6264832c80cf15bc2348089097e019a07ec0b319e202cc15b800d01f902de05980b6829702cc6b340fd8062346200cc0b303d200640f58d3c803302cc0f481eb003230ea061c8311bf1006600c81e9016600ee0f5811e803307a40f580b319e2006405381e903d615ac05980c302be091c07e814b0076065e2348619084610a40728d5e829707ac6b340fd83d605fc39687330a72084c6b2814b17dd030e0f480b303d602de0068d18803302cc0f481eb19e207a40f5862700320884018802703d602cc39881970f62111406184131b9500660f481eb0c4e006435780b3014e15ac006822d1a6600ec15c4019804e07a40f580b3001a34d405b80191a66111407e4215816630ea0f4c1e9042a3512131c0270e621e6426b421583d205f410a424386de0c2210ac5af1a9507a60f4817d0682085434a8508845b009c15281e6842b00340f4817d042a310c6c68d21045a132414882850112002c1218cc90e5a08642ab8613198d090e123828505221b6410c85570c263622116c22d0463002c64f422d868212ec110c027054a229a10ac17d04cd07760c4836d03b907a60be80b311f5079e41888b483c7009c61d40198e621ec400c8d331a52104c4038d3082fb00340b780b319e2006468c41678896078c04440b7801a15bc005803b016d04be458812f102d04a6309804f887a013a059c37f01660e02083c22905120832059c167020e02cc31f80e18c3a02ec05b40b38c7e041c070815f0ad6230400580b3057e08141da829b0b5a18546c2817d193902ce0b3810701c216b46c285ad0ad623040058781029202cc65588bd0b26330a059c5ad00520fa4127856b1182156c3cc80b3103a365a059c4010f32232c0bd87fb037620fc127856b0c3a1e0445388a90536084c0ab87870d9a1b24377866b088a108c21b80b3025217bc203835c83bf18840a0822902ca002c0ef41e3857208a40b280f31ca9077e10682fb04e20c8414582bb0606073a0eac2e5193d06e60ad83f102b906ae1178e92816f15ac460861d08d2191405b417d849e1c520b3c0e1020e00c472c414b887a1d3a098c5ad0f1a155a08ac5b319fd023e2d685b31bb900ee30c855708d21864044842309d6023c73e80b30d4217b401d83070bba09a2047c0890c3211a421184eb011d041e1bf82b6804b00940148bde80cf26343108067082610dc295850f0519040e4c6888506b903f612588f081e3002c65240ef8b6635fa05bc619016e108a073c55b0c2608dc118843d0c99038600682f081bb07ac19540c5804203f205bc617093102ae30b84f0809315c4024408d881a039a03bc077018902060f4828e80cf186c1104031829200c2027c55d0c11012618c8262806300c402480711abe00c402480358b5a35da018c0ab006200d40388c968063) (ReplayFast.packedGroup 6 0x5bc020801701ae04ec0a9c40f19e104ee679830b093a054c433813b074233f4226877319f5054e66580950bf104ee26688610b1e13e40e840d78276010400b814f1a16341c06b8704829f00fc678413b8082005c09d86dd10ce0ee41d086f319e904ee00b80411996246c3f385f919e61e9c67a413199fe33cc6658c85054a174a091c4b1055d043e143839d073e0f540aa40f582e60a6c13440ed99ba0c2c66b40d78052357203ec02719a901ce11e8d3c8037054460a4017802e006c61b405d909634fa00dc041081e006c00b801d00e634f200ec2d51a95005e00e801706a9007600b801b00820b1405c8c3a802f01042078017003a006c020805d0c260ccc14282910aad0176271861300fa0f0402e8d6880fb138c6b484c90dc60daa02ecd8d00b70a1405a401d8082103c02e801d056d01360108bee803b005c00d80410796115c010801d017a01d4036844d024616da00ec02100ea01342d58d770da6090400e404d81ae090440f401d903e1c3406b85ab1aee06241b3805b003a068c03e804c81af361c6bf818906ce16e402d407597fa16ac5fa406d9b2616ac6c2405d8082005c00d80b900da156402e8d5d1ac200dc6af84a90312016c22685bf0d76359a02ec5590c4a357402e8d5e80db02e430880b5006d016e23c879503120d9c02d83e680bb17346f58731103e017200bc01701ea0e0201ec1d109ea1d8200bc041081e006c03680f5008201d410c80d7007a00845f783650216002407684d5192e068c00b83110262359a01ec2190e6a37b43de81a30476358c6af81911ac200f416f8bee81af010400d80f500ea0d042e483d70fca04ec47d407581ea3592036c06d187a01b42cf806d008203d44a88c3a80db010407a801b01ae057c0878029077a0fa43d88075043237dc3e78ded038616c42d985ad05ce076c16182a70f821ba437581ad038201b203ac02900e9043e6b28d5d02be043a09dc6af0432035c3c787b1029e05346fb87cf03b60b9c1618277054e04f417440f58036010407a813986ca1cbc16883b907421b9208ac10b0b1503d602080f502be30f40878c4481eb045407a804102be115c087c3650432043c15c842f0ce6042410e81890fba1f6422387250cf237dc09d87ce822b35c4155804100360d9408a8a0502470e8414a41158fae1f646f58e17068a113c0048ca0822704246c240f5803601ce05c8040807b00842ce401b8036333c00d8c37003601040398027007a34f2077c91b064903361b384a480e715d4020406f8a4a07b44fc40519c4604ca00dc06f182a01bc020801b1876054c3908def06ca1e8c620401b80de006c02885430589014603780728037010403780730682311410c836501de312415284fd033e1dac14b87ab0f621ea40a88c3f034618f43ed87890182121c19d814d08520e840bd805100fa0de400d85a1019a0b7420440ef81de2f7c3a18c4081df131c06082cb11a20e7c133852e80e730f404a859e80df0104039862700de03d402080730c4e246c3ee80ef007e0d943d18d6c81df189c6ae80950012325a037c04100e6189c077891b004e044c128806e82270c946b2406f804e08640e1817b135e1ec43e7823b09fa1e3c6b487071afe159c0bc8009037601bc65240ff8012327a077c04100e6189c4d787b112361f740138341027a01d410c8df70f9e37b40e182a1053a076c13b82b91aba2da41b28e8b14321e8c2a74075807a3592039c07500e6010407f80ef19b2335c21884a881ff01d4039804119ba0c140048c83002e337c06480ff016614a408a40ff802e08645908341027a1cd43de8ded0cb61c841038cd9047e09140d481a70b8e19e46f781230c6204e434d4075808201cc03a80f58c26009c0a340759236009c10383a108161f9c1eb865b0cbe1d944d787b10f1e002407a82190f9e1c1c0a6814f09fa08ec0bd81a31afe159c0898179073601d402840f582de32846c88d890446081411c8d8e816b15b42ab407380e6335403980b5008101761b38189107a017205ac0091906113c3398cdd016a337c05e8cd90952335a05ac4a30852113c05a85c480e70104004816300d7009c64c8207022e0e841ce839b09420ee407a806b01fe01cc5f841638012246c3f380270e420af40b180950b8a328c0ee80bd19350af648d87dd057310bc24342ab87e6360a0b1c095194101761b3858500ba1dc40b1429399360c2c652423989420322098c4290c32089a08ec24b08a20aac0ff40ed865208e2020c041001a145a03fc02100fe03b2020c041001a34ea020c04109c904660108bf081df159c2624041801a09f40208c391a9e2fb40048c95012a334408580ef1a9a133436e80f70a46162a077c009192a00a41f48721000203bc3d888350ffa35642b88617023a07740984041801a09f461c8d4f00421734000863d0afe35440208d4d06160462020c0210e52195c0208d5284fb09f400c847484fb006413e428f80123252144c01919dd0a066c885af1b11099e2b688c0849f099c127427f89be357a078c0f11af109ce3398cfa84e317045fa4269889a1d32127cd810b56363206fc36501bd090e228853f05c606f209fc3af027d0886264872f05a223441f285330ba20d6a04cc099044108c613d870f0e71088e12586e080db0084036422193d20b8c37b4215804e06ca102c2a50935)) (q (ReplayFast.packedGroup 6 0x2a618b82330111029e0c3836707d901360018c9c804b00940268c3a814b364c6a585cf1afd026e3cc87b11021026669e81eb1a89021e0fc80b68037021c00d4097803207d2044c0790435021e01380b2805700ac0f14079832a06aa014c149005101ae002801680cf1cec09d40618fb6386c19f833d082a0e841af8445091a0d7202fc24904ae192c3d587f50fc603d46fc405b885e213a029c3670a9101065dc813a807b009c0334039866a15a42638525007a12440e840178052306401c802919e6005c0148288802f00a42fc8029093a010400b80530c42016c0308cf102de33f46658027123617343f38e7700bd018602d837f01de189a02dc621093a0afc02d808880bf15b404386e1077208ec10881e106021ad415d4053805200e46794041802e00a424e820b007233cc0298088807300a460c8039005201042fc806119e1010601484e4807300a42fc8041007215b4014801704e61ae40458cf4808300a408f8039893a00a60148039070100a601c82c5002e1d5c0144039802e00a401c804100a6082c15b4041802e00e402080290c42016c15f82b680830104004806b029d010603582b700d600e402080170052188405a805f088a11544c6893719be364c21484a1123620e441b829b0242084c32886351b1d017e00b802900d61b54013805e80d7005c014804102de189c0138621028d00e601c806b01fe00242d88c9680d700a401c80ff02de0024061405f8c4223c411d822b026e0784109829b0576070c41c82fd02f6128413681788073029c02080170052017c2ea825f026e01ac03c8495012e189c01c80f30835025e12f8137053620e448d84a10fba0294247407984be04dc49b80a907e901ae00b802900be097c09b85d5042615e4053804102de01ac18082bb07ea0bf422285c302f605343c5878f1bd60d2c4d78cda80d7132401c405f84c60104014845500d60dfc1de87530fc61d9402f801902ea11540538017057e096c09786270912045c3708991131208ec330822b131e18ec18584b680d70104014806b11f6115400b82bf0c4e009c098406b808200a400b816f00f201ac6c3407983d216ac22a8ce1042a3632035c5af1b01014e12f8137041615e42ea862100b602d415d83c703920fd46f283150b850106014827d0032145a01cc48f0baa0dec04d858a805300a461e8029008223fc02980390052010400b8d5d01de189c2138d7280a7014c01c845503ca00a40208d5c80a700a40d34039818200a601c80290b3d00e60358029069a01e403580390052005c029820b188d014e014804109b500e602981bd071a00e203cc029019501ae0148041187500a6035807900c216c400b80290012249c004820b193d00a6035807900c200a40b140798082002464b8041005201ac04c8079002e097c30d8211053619fc109844f11f6025c2e9827f0c4e19cc0c882ad03be359203cc01700f2109c6b1817d0c4d026601480411acd01ae0148041002e01ac04c800d1265026610581a8812f35a403cc20b1acd00a6014844d03ca010415b80410052005c0048c97012e009c31382b300f2074a04bc3650ee100a60208029012e06b2014c0090052003464a4029802e010400680991d4e0acc11d8d4d0052090a04cc0170012197400680ea812f029c32e800d012d01ae04c8041808230f400b804101da118406f8d7304be19fc109836501e235ac6b681910a760d445f882df19aa069c053806a81e313cc36940df802e0104076846108ae01dc004839719321f9c06f40ed808230f40768041034d03b6020801701da241403b80a700d63352076c041018300346a740418182054c076844f04f203b40608041002e03c435c85ab03f21e341b980b481e31ae42b68d91011635fa076c0c10082035e0f58516818301042b680170416394400480f101ae005c03b8c15188e302435c8c3f0616311406081510c45035e105800900ee1abc06b8c831946246c22687e70ffa192c3be82931941035e03b844f01ae1ae413c80ec81af246c06b87e70ffa1e9c3a38d7d0616363a078c1eb187207ac03b820b001203ae6ac8cd1192a009c08b84510c46070429f4041849e010400b80eb04be19fc109800901e2067c604830b0ce63112078c00900ee03c42ba8c8281e301dc22781671236009c03181b301e20c2c6c441678ce6163466e40eb8082130400b80eb01fe01dc0048ca302ce320a075c07701d6362c06b8cda81d7113c0d9802701d507062ca8d56835b003414741a9801a35620b3c16712361f9a0d3c0091931023e0478d66833f30fc604844f09bd058e0048ca282a700240a7cca50b563272078c1b301e104c60f281b31ac5035e48d827a8197003461c40979ab635646a68097192903260108bec813300341988d4c80cb1cac6bb4041808200346a94041801a190a00bc01719da005c60c801700ca054c02040658082019409c8041002e019404c8ccb093a186405a891b019204ec065409981ae005c0048ccb1186009c04c8c8d03ce344a04cccfd045a3212032c01700ca01040a78cf280cb010400b80d7033e33cc2fc8065017a09ca032c13119fa058c04c823104960a6c0328242833f010400b819e834712141dc85fe833f33cc2fc86b919e904c6053813082c70a8c13d40d7802e035c071403d8dfe187401e842482771f743f3838481af) (ReplayFast.packedGroup 6 0x35aa009c007002634fa003c02500ba001c30f8229041a08ec34c855b0ede02640438944813300d40f58064810f00ac66b80e90e61017601280131a8616b42d48098804b009430f82290d32083411d805d0ab600446ab8d51085e039202ec0250d32156c0a4805d06fe16b401a879b06c610bc2fd8101193a1164344405d804a1a642ad801100ba000c0438095089e1ae413c8828812b326c0218ca0810f00dc1b2809480bb009434c855b0022017461f8c4509820d8c21785fb0202302406d8c4680bb009400882290ede1a642ad8087004e0172043ccd719ba0c141b185fb12ae320c22680db19bd017601286990ab6004402e808706c60f2c04acd65085e17ec0808c9701b61a22043c3cb1abd01761e580b2804b0094009823c804b004c012855d0ab6350c6a08d3b00ba0d8c2d487c71a8a11346a4818700bd009600980251a7a350c6a08d3b06c616a46a283351a9211344ab84cf1a8e2fac3088237053e043a012c0131a8634ec4308d490b52351431481091a8d004e012801300b703640584025802600941bf85ad0cee00dc21787811b05009600980250196016a030cc09004e320a02dc05903d60302015c18706da0972012c01301960184012800700b614dc6b380b70056325c669810b023a084c6af87130e9d016e0308c97048e15bc6af8a2d0bc20392012c025016e016c012c0070049016e00387210e821bec2ae805b00d214f41c040618ab6018437d840300b2328c0438ca080c303742b28079000e033c29b80950056334c0858e55042608dc0ff87b100c210bc65a811d1b91025629b80790e621ef43cc82131d2639540bd810b11b2334c04a8cb681bb156c06e80070df607ac02c80eb122a3022075c7310f32075460440dd819e001c29b80250e621ef43cc821312263a4a067c55b066a02ca065c00b002502de6b381a51abd02ae0a2815880bf185c055405b9b7a36fc601805b18bd011674a803e808710bc1b181a2807f185c2b484728027004c01f86110aba1c9c0d0823703de010c12a864910e20a7c08781b70642048a021c03f0c2208dc00981a102f61574022804300be02c40508d731ada23643cc87db053e1c740878bf080bf0d8c308805f07da098c6c2829f194616b46b3810f0006033a021cd6b008635f2022c611008a02ac01b80cb098202dc182802706c6246c07e8813104219ec6c040ab86c615a437f80ab0476066434284450d1e236c3e540ab82d2049c3c984450c5a10ca022c87100c9010e2ae8044807f004c01f80431ab23544053c5931aad010e009803f0156010c6b98d6b00a635c2021c043014e04246bd40cf988e1c245fd40ab816200d434480a78c96017c3f3855301b9010e0768d8e807f004c01f804304aa151432440859a9e016464a4043807e004c06585450162151401a80430fae000c0538a1504ea0e0c16040438ad237ac6f48653020500fe00981f902be00fc12a8d4f0c921bfc19a80431aae30e46a9805b17d9010e0548529058e18ac2ec80ab0c1900fe00981f902be010c2a8803f010a1bfc05485d9063a17cc044860d0b1e02ae24081f68153176c09684d105fa042c06782d30399022637f8617063a17cc30283df0a360a3201ac0351abd02160448036807f010c009803f010a02a45f98bf101562fe2054c0a9187a311461f80ab8e36061c1ca87d681531bfc2a88617004226f42e687990f6202a41ca4085816e021201fc149004a02c41c08069000200fc3ee80e10e3610bc4278dbc815305ec054816b047602ac505815706520c840db40a982f606ec0b085d9063a07fc39187a48087010c19a8089816e13042ba8304810b02842608271060a1cec3f387dd00ca296438d8d888087185c0098085006e15a437f80ef0536010c3d5839502f6056c0ac822f028a0bec50540438402080c109823b02b6010c505408582be00dc077829b010a05ec25c839502ba1eac3d0408582b6056416d825303e61762022c24903fa113406e8429108219a2009c013034208dc308855b008a18a440585890cb210a4324826303fa0282022c1a1032608dc30880790ab6158c28a869f008a10fc0bb82af0dfe02143428265028628f40eb408186ca14c2022c6110ac6145434f843f055e021438085eb0d0a11c40cb4013808a353c00985610ab6020473380450ab6355c6ac8087885e03742cd408184aa0116009856100f2156c0af8045010202c451f83d90106399c2ab800309da183c36080870c0217cc05783b703960512040c013008a30f40408d730112092403c855b015e0f2c08c807d028a0ac416640898026011405840818ac2156c73340458ac2156c040804500b2399c07540458112156c0fc842f03fa011433b8d66808b156c07786ff0ac201e405480450bb217cc30183b9021a273472d831281df1bfc30b88ad05920572040c5610ab6020473380ed01be363a076c42f0be102060408089861a3592040c55b085e07f40408d67007e311a040c5610dfe02042f385f28103057c2ed812d008b01e42ad82fd0112020402281588027032c00940eb8006328c06fc0dd04f5032e050803700b2000c060cc9d0b52327a009c55b10c2192400984c0816f133443386dd11a20f94291853306b5004e05080131b1202dc6c54013837e0f040098262816f10bc0fe40a79abe029c64b40b582f60aa2059c7bb1ac1))) (q (q (ReplayFast.packedGroup 6 0x236410b87990f2616ac37887db0f1218b403d404d8b2a3544018893303021a4c0b482131772166c214829907b5012e0038cee807b00bc003800f0ada113401e83630c961f1c3ef84290f1218b40218e590295010e28c81810426161434783da807b00bc0078561007a001c0188cf4807b001c0468cf505d61e640bf88d902d216546a0403b800e33bc0188d5a805f15ac2b68d17007600f40174041889a38c4325403d8ada15a42b08d251a3a113432587e31c2e1064250839f073a0ee41d086f2805f15b468c856d05e1003e007802f007715b468d402f801e00bc2b68d230ac215b468e85690ada120c692402f8ada003c2b58d16801f003c6b8800f0ad6355c00385690ac215b42aa802f19f600ec1b1803103023784298844d0e32367a01dc0071a1e00c46eb402f9af6001c2aa8d8f0b6616ac017818119f500be32587df0f1211341b180070a62049c0a5823b0a32084c1068d9c801f15a42aa802f001e10bc01d8181007a0d8c18782f90786084c10c823b041a352201ec56b0ad23564217820e807710bc003856b0ad200ec1078d048077001c2b4836312c2255a007c561000e00bc2b585690ada00ec01e814b0aaa06040078d7306c62294288881e801f06041b18dbb001e16ec11d8249042608346ca403d8ad6353a01dc007041200ec2d98da88077001c104803b0fca0d8c1f0403b86fe207c2d98901019a3732017c02f0ac235aa017c5610ad215ac6a881091af900ae2178370804b060409d87910dad008e05e806d0c52098a008c2b70c8200da007cdbb1b7219f46db400b804e1b52003c00b001e0594114822b05f605042ad800702be008c02180108047001c005800f02820594114822b05f6057c2ad81cf004600ac15d402386460b5c37a400f8076003c0058019000e00942a8855b049e0adc14283d9147e020c36a84bf004601d409f8155020a06ba011c2b700460f2c28b4025807a057c0058025005e003c003814f048e02bc12782b707b228fc041852914fe012c25f8309086e034c04f8227014611ec06a85550b4a168c0d7403d804a003c0058007049e0adc0a7807507b2026c38b872f0da900be0738128804b000c007c007056e00bc012855b0aa6002c00c800702be00f4007845f049e14a426e830907620ffa01ec0190daa145c03a806700a500be012800b000e00ae14282b6804b00ec0af800b005604a40128019000e00bc6a88cd1097a30e46ab802712360db40c380f906fa20841e2402f800e00ac01286d5058a009c017837f0e0a0232017c0070016009436a803d0c32155c2b4824e805700bc012800b0032001c28b800b000e00ac36a82c5007b001c01383cb1ad200f4047402b8c3202ea012c00b02be00ac00c84c9001e04ac012839f09ba0f241d384fb018e03da012c0190441004e01284f68023013415d400b802600ac003800b03d6093a005c00b002200ac003804f0082355c2178371125d010600180110452001c02e805900820154001855b00f2057402f8e548083010433980c280bf0b8451f83d90ac2012c11a405d802211bc02a40598022363c6508a6d05ea05ec5378d7a809f013c0054055829e006c2fd836300a735dc2d58d7e809f057c00780070a2e11640088007009e36440848d92809f116400880070b56044c00d40419b1204246c5400b8016004e00384568017004c003801d005601640d0817b0aba001c0058ca50b5e327c0f58871010a0204651400b8aba001c005824f10e201b406f85168027004c01dc0070039004e01d802b00b2004c003815f0082010e1918321046606c437a403b8026156c01d802b00b2001c020c14f0056001c00182c5003610bc03185ff12361b5402084970529006e1938d908027004c01580590dbe001c00d8ca5012a16bc04281eb193d006e02c80070006010c00d865b0b9a1c846fa8e170cf237a46f7804f085e1df4099833f082e18bc1f7847f09fe1364179865d1bf21afc052404f850207ac6ab4043809e0ae402187dd17e6076461f404f97f231140628d7a8037002c0648c38802700ac00380590026084c00d824f0b5607ac6c18d53085e1a2c243401b9b2232942178003009d004e03c855b0056056c0ae81b9032612e4009809d0146000c0688429088613ac16c80fb0035013e5fe8c49109e361a026c2290aa608340858303017e0a2c72a4041821609bc1ab403b846606c40ae402b805600be2d980070b5a361a015c007050635a2012c6391ca9004e7368662800f001c0b780070c3a006400981410452156c115823b04aa00d4020881c8027001c00c825500e600ac009855b0aba15440038149005e00d41b185b10b5a1e6c01283810006327412382750075009600c813d0b5a00dc357815f00ae139c09a80250fc61f9c30a8d851bea05cc5dc82490d2223646fc873f0cce06140c182a1053a114c24f402f802600ac026802f00d101362ad8034805734f4009855b029200dc6af80e1030e164c02f8688804b02a40444013800e00dc00c80131a76001c00c86411aa20cd46ac815f0c3a013c0534013806e01cc0af80070c3a190419a804f002616b401280351b06361402a804c804b0e04003861d0c820cd400985ad006a0d8c27387e717721f8c6fa88531b09004e0af804f1abe35940298d66800f004c003861f0452083411d86990ab635ac4a2855b0056) (ReplayFast.packedGroup 5 0x141407881fb0125003e014802d000e166428083b906ce093c008800f048200ca016cd270b56347a014c02908ae00141628011001704e400583ca8053004435c81528027004402180130052002468e40298026002400880431a3e16a469080291a3602e4666802d0106151425080411a4900b635e83ca805305bc0084013802205bc0088043002601ac68e8c8f0d72346a009c02d0ec6004c64d8d6b0ce635ea009c01306ce00b40088763008600a46478ca11932001405c802f80c20142014c0110086113c68d8005003330f405c802e80270d9c01680110ec6004c02187cb1bd600a400c8d1b1a7e32646b8800506a630f46b981c51cce1bfc5f882c7099a00be03e83ca803300b43e587e31c2e1d8c00c877d194100b600780650053030405080198d720042009c0110086004c2a8816f001e019406080a106ce113c2ef87df0c5a1a641b3849d00d6062423e85b91a3d004e008816f0032004403b804300621d8c112802904b6062c10f8597045205c40094029991e346c3398d228033004403b80430032347c68e8c8f199a16a41b38d21007a00a468d87710d46250c35e40298072131c04b4019829201aa008c019002200141c04019805e0bc40178d188023012c1a08057002e00a400c802d006e15b415b8bef0022185c2fb8035009202240e38045001200fa022c017031a011201fc6170bee00d402486ff0ada00fc1908259025a066434282b5033a124c2b981d1099628f201fc6ff0c2e00fc0a2815704d622b2024c55d0f7206d405540358c2e0c6c0e4816d00920c742be40118052006402b8017005a359c03980370ada0adc0048763192e359402680350ab6004433980b0809b0d9c1a9402d806e0adc30f820b043e0024112825b00d20514083401980ae005c00c840f04a900a602b8017005216b416780190df2095200cc5ad006e0adc00c805b0f021a0c6c14029809600840008365009a334c010802d006e15b402b8029002e0adc3f387dd0cda0d2404883b9088a22dc058805100fe1ed405a404d8042246c3ee800d04aa081c04882ce8097003412a402f856e001c0174043800e01c2012c621004900ee49d803a807b1c0c126403180d6339a017c03101c5003e2b0803d1ad6010c0178031007a23fc2b4800f005e00f402185c907a20d8c0c08d730096146408d878a80970604109804b0f32382446c823b14ee34fa025c3630a21010e017800719e600f601e802f000e15a467e804b007a00bc00785690ac201346be8363034610a4288878f103e010a026c031011d012e01e856b0ad2356201ec02f001e15ac2b485610b9200f40258d51007606040268d3b0b6a)) (q (ReplayFast.packedGroup 4 0x4243ee806d04c20052009c62103e100261b28001001e0034008806f0011002e0008011003a010c68a4005802600140054013800200441628043184d002e1b28001001a003c008800908ae00b4003859902fe14c40118607003500261b280430c5202e46918ccd1a361af40284005801e00342b08011098a04e40b78001005a006c36a8007004e04442cc4001801e004400280170bee000430e801300160b12000c011001a00142e48029000200641e84001801a00440028029004a07ac0048d53187210bc4278bed021e018c29a80210001002601480250022001405c83650ce600240174029804a115c00980090ce6053a012c00f002200340028017031e00940d0801a804b001400b85f703d618a430b8d711aae31146c7844d01720d94092802719b900360078011049e00940b78011049e003432480a100d6063c2fb855b0c3e185c34e8263001209ec0ad80c10e4a084c3e44025802200a4127400f801e0094324800d004a004400780130053010c17640258022003c009804303d6345c2b68005007a005c3b1802103d6355c6a885c906da01443a2402183d6010c68b80051872009c0108cd117da133400481148027004406b824e801f004c0298029005a001c2cc819b030e0d9c1a0801106ee003c0128139003a011c4dc8513030e) (ReplayFast.packedGroup 2 0x8800d03d60004001803b1a2d000e000800f001a00441b28005147e0e84120833b0f321f5c6f5863d0692000c021862902de348c0158d1a8007000401680070b3205fc0b4801f015a000c0a7400586ca0004007800d0ac20014005808b001200b400d80070b3205fc00984570266))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27823 : (runProg 6 (evenMask 217) (s27823,get4 s27823 0) p27823).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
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
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 58] [63] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6303 := (m.poolC false [12, 20] [63] 0 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h4 h9 h21 h34 h50 h51 h53 h57 h67 h74 h85 h98 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u2 := (R u34 (R u4 (R u1 Z39 1) 4) 34)
  have u68 := (R u4 Z141 4)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u53 (R u49 Z2500 49) 53)
  have u17 := (R u53 (R u49 Z2501 49) 53)
  have u117 := (R u53 Z2681 53)
  have good : Claims4 f s27823 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),Z3710,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5543,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2067 112),(R Z7004 u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z2872⟩,⟨⟨Z356,Z4768,Z356,Z356⟩,⟨(R u32 Z1430 32),Z5785,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2248 48),Z7172,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3045⟩,⟨⟨Z680,Z5083,Z680,Z680⟩,⟨(R u96 Z1602 96),Z6252,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2403 48),Z7513,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3250⟩,⟨⟨Z993,Z5272,Z993,Z993⟩,⟨Z1873,(R (R Z6486 u21 21) u85 85),Z1873,Z1873⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R (R Z7678 u21 21) u85 85) u118 118),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3800,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u74 Z1336 74),Z5586,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z7090 u118 118),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,(R u113 Z2939 113)⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4839,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1478,Z5849,Z1478,Z1478⟩,⟨Z2295,(R (R Z7340 u21 21) u85 85),Z2295,Z2295⟩,Z3086⟩,⟨⟨Z740,Z5138,Z740,Z740⟩,⟨(R u96 Z1648 96),(R (R Z6303 u21 21) u85 85),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2435 112),(R (R Z7574 u21 21) u85 85),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3317⟩,⟨⟨(R Z1041 u68 68),Z5306,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1924,(R Z6582 u118 118),Z1924,Z1924⟩,⟨Z2677,Z7770,Z2677,Z2677⟩,Z3534⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3857,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1368,Z5686,Z1368,Z1368⟩,⟨(R u74 Z2181 74),(R (R (R Z7113 u21 21) u85 85) u118 118),(R u74 Z2181 74),(R u74 Z2181 74)⟩,Z2984⟩,⟨⟨(R u67 Z547 67),Z4916,(R u67 Z547 67),(R u67 Z547 67)⟩,⟨(R u32 Z1520 32),(R (R Z6053 u21 21) u85 85),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2333,(R Z7388 u118 118),Z2333,Z2333⟩,Z3143⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5183,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1765,(R Z6432 u118 118),Z1765,Z1765⟩,⟨(R u112 Z2479 112),(R (R Z7637 u21 21) u85 85),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3351⟩,⟨⟨(R Z1170 u21 21),Z5374,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z1996,Z6668,Z1996,Z1996⟩,⟨Z2748,Z7806,Z2748,Z2748⟩,Z3594⟩⟩,⟨⟨⟨Z310,Z3881,Z310,Z310⟩,⟨Z1402,Z5733,Z1402,Z1402⟩,⟨Z2223,(R Z7147 u118 118),Z2223,Z2223⟩,Z3006⟩,⟨⟨Z627,Z5058,Z627,Z627⟩,⟨(R u96 Z1559 96),Z6146,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2360 48),(R (R Z7433 u21 21) u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3181⟩,⟨⟨Z941,Z5242,Z941,Z941⟩,⟨(R u34 Z1820 34),(R (R Z6463 u21 21) u85 85),(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u113 Z2602 113),(R (R (R Z7662 u21 21) u85 85) u118 118),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3422⟩,⟨⟨(R u32 Z1218 32),Z5425,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2026,Z6893,Z2026,Z2026⟩,⟨Z2823,Z7852,Z2823,Z2823⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3739,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨Z1287,Z5560,Z1287,Z1287⟩,⟨(R u112 Z2074 112),(R (R Z7056 u21 21) u85 85),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R Z2890 u118 118)⟩,⟨⟨(R u4 Z372 4),Z4775,(R u4 Z372 4),(R u4 Z372 4)⟩,⟨(R u96 Z1444 96),Z5801,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2259 48),Z7312,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3049⟩,⟨⟨(R Z697 u10 10),Z5100,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1607 96),Z6272,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2407 48),(R Z7541 u118 118),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3260⟩,⟨⟨(R u4 Z1005 4),Z5286,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨Z1880,Z6499,Z1880,Z1880⟩,⟨Z2663,(R (R Z7682 u21 21) u85 85),Z2663,Z2663⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3829,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u74 Z1341 74),Z5625,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨Z2136,Z7098,Z2136,Z2136⟩,Z2959⟩,⟨⟨Z518,Z4860,Z518,Z518⟩,⟨Z1499,Z5860,Z1499,Z1499⟩,⟨Z2311,Z7346,Z2311,Z2311⟩,Z3101⟩,⟨⟨Z747,Z5143,Z747,Z747⟩,⟨(R u96 Z1652 96),Z6340,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2461 48),Z7580,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3321⟩,⟨⟨Z1113,Z5334,Z1113,Z1113⟩,⟨(R u34 Z1936 34),Z6598,(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨(R u53 (R u49 Z2682 49) 53),Z7781,(R u53 (R u49 Z2682 49) 53),(R u53 (R u49 Z2682 49) 53)⟩,Z3553⟩⟩,⟨⟨⟨Z289,Z3861,Z289,Z289⟩,⟨Z1375,Z5697,Z1375,Z1375⟩,⟨Z2200,(R (R Z7117 u21 21) u85 85),Z2200,Z2200⟩,Z2988⟩,⟨⟨(R u67 Z558 67),Z4971,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨(R u32 Z1530 32),Z6092,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2339,Z7393,Z2339,Z2339⟩,(R Z3153 u117 117)⟩,⟨⟨Z883,Z5189,Z883,Z883⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6446,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2483 112),(R (R Z7641 u21 21) u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3359⟩,⟨⟨Z1192,Z5381,Z1192,Z1192⟩,⟨Z2006,(R Z6680 u118 118),Z2006,Z2006⟩,⟨Z2787,Z7815,Z2787,Z2787⟩,Z3615⟩⟩,⟨⟨⟨Z320,Z3885,Z320,Z320⟩,⟨Z1407,Z5745,Z1407,Z1407⟩,⟨Z2229,(R Z7153 u118 118),Z2229,Z2229⟩,(R (R Z3023 u51 51) u57 57)⟩,⟨⟨Z634,Z5062,Z634,Z634⟩,⟨(R u32 Z1574 32),Z6158,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2364 48),Z7497,(R u48 Z2364 48),(R u48 Z2364 48)⟩,(R Z3205 u118 118)⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5257,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u34 Z1830 34),(R (R Z6467 u21 21) u85 85),(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u113 Z2612 113),(R (R Z7666 u21 21) u85 85),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3430⟩,⟨⟨(R u96 Z1232 96),Z5505,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2032 48),(R (R Z6959 u21 21) u85 85),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z2833,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u4 Z158 4),Z3760,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R (R Z1306 u73 73) u81 81),Z5565,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R (R Z2104 u33 33) u57 57),Z7065,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,(R u113 Z2924 113)⟩,⟨⟨(R Z404 u68 68),Z4785,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u96 Z1451 96),Z5824,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2273 112),Z7325,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3054⟩,⟨⟨(R u74 Z715 74),Z5109,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u32 Z1631 32),Z6282,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2411 48),(R Z7560 u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z1022,Z5291,Z1022,Z1022⟩,⟨(R u53 Z1891 53),(R Z6516 u118 118),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2669,(R (R Z7686 u21 21) u85 85),Z2669,Z2669⟩,Z3496⟩⟩,⟨⟨⟨Z250,Z3842,Z250,Z250⟩,⟨Z1348,Z5659,Z1348,Z1348⟩,⟨(R u34 Z2150 34),Z7104,(R u34 Z2150 34),(R u34 Z2150 34)⟩,(R (R Z2968 u50 50) u57 57)⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4875,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1508,Z5870,Z1508,Z1508⟩,⟨Z2315,(R Z7365 u118 118),Z2315,Z2315⟩,(R u53 Z3107 53)⟩,⟨⟨Z773,Z5147,Z773,Z773⟩,⟨(R u96 Z1656 96),Z6366,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2471 48),Z7609,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3326⟩,⟨⟨Z1138,Z5357,Z1138,Z1138⟩,⟨Z1959,Z6616,Z1959,Z1959⟩,⟨(R u53 (R u49 Z2693 49) 53),(R Z7789 u118 118),(R u53 (R u49 Z2693 49) 53),(R u53 (R u49 Z2693 49) 53)⟩,Z3560⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3866,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1383,Z5707,Z1383,Z1383⟩,⟨Z2205,Z7137,Z2205,Z2205⟩,Z2992⟩,⟨⟨(R u74 Z595 74),Z5020,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u32 Z1534 32),(R (R Z6121 u21 21) u85 85),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2343,(R (R Z7425 u21 21) u85 85),Z2343,Z2343⟩,Z3158⟩,⟨⟨Z920,Z5211,Z920,Z920⟩,⟨(R u67 Z1798 67),(R (R Z6451 u21 21) u85 85),(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u113 Z2506 113),(R (R Z7654 u21 21) u85 85),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3384⟩,⟨⟨(R Z1198 u85 85),Z5394,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2015,(R Z6688 u118 118),Z2015,Z2015⟩,⟨Z2796,(R Z7834 u118 118),Z2796,Z2796⟩,Z3619⟩⟩,⟨⟨⟨(R u67 Z332 67),Z4750,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨Z1411,Z5764,Z1411,Z1411⟩,⟨Z2236,Z7161,Z2236,Z2236⟩,Z3031⟩,⟨⟨(R Z644 u9 9),Z5066,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1578 32),Z6166,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2378 112),(R (R Z7504 u21 21) u85 85),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3222⟩,⟨⟨(R u67 Z970 67),Z5261,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨Z1852,(R (R (R Z6474 u21 21) u85 85) u118 118),Z1852,Z1852⟩,⟨(R u113 Z2616 113),(R (R Z7670 u21 21) u85 85),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3439⟩,⟨⟨(R u96 Z1241 96),Z5522,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2044 48),(R (R Z6975 u21 21) u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R Z2837 u117 117),Z3680⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z162 u2 2) u3 3) 4),Z3764,(R u4 (R (R Z162 u2 2) u3 3) 4),(R u4 (R (R Z162 u2 2) u3 3) 4)⟩,⟨Z1316,Z5576,Z1316,Z1316⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7083 u21 21) u85 85),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,(R u113 Z2933 113)⟩,⟨⟨(R u74 Z501 74),Z4805,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1458 96),Z5832,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2280 112),(R (R Z7336 u21 21) u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3075⟩,⟨⟨Z736,Z5127,Z736,Z736⟩,⟨(R u96 Z1644 96),Z6290,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2431 112),(R (R Z7570 u21 21) u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z1037,Z5302,Z1037,Z1037⟩,⟨(R (R Z1919 u69 69) u97 97),Z6574,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2673,Z7719,Z2673,Z2673⟩,Z3505⟩⟩,⟨⟨⟨Z262,Z3852,Z262,Z262⟩,⟨Z1355,Z5671,Z1355,Z1355⟩,⟨Z2168,(R (R Z7109 u21 21) u85 85),Z2168,Z2168⟩,Z2978⟩,⟨⟨(R u67 Z543 67),Z4903,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨Z1515,Z6032,Z1515,Z1515⟩,⟨Z2328,Z7381,Z2328,Z2328⟩,Z3115⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5164,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u34 (R (R Z1734 u2 2) u33 33) 34),(R (R Z6404 u21 21) u85 85),(R u34 (R (R Z1734 u2 2) u33 33) 34),(R u34 (R (R Z1734 u2 2) u33 33) 34)⟩,⟨(R u112 Z2475 112),Z7631,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3333⟩,⟨⟨(R Z1147 u118 118),Z5363,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1977,Z6648,Z1977,Z1977⟩,⟨(R u53 Z2738 53),Z7800,(R u53 Z2738 53),(R u53 Z2738 53)⟩,Z3572⟩⟩,⟨⟨⟨Z302,Z3877,Z302,Z302⟩,⟨Z1395,Z5720,Z1395,Z1395⟩,⟨Z2214,Z7143,Z2214,Z2214⟩,Z2996⟩,⟨⟨Z620,Z5053,Z620,Z620⟩,⟨(R u96 Z1549 96),Z6134,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2350 48),(R (R (R Z7429 u21 21) u85 85) u118 118),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3167⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5225,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1808,(R (R Z6459 u21 21) u85 85),Z1808,Z1808⟩,⟨(R u113 Z2550 113),(R (R Z7658 u21 21) u85 85),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3394⟩,⟨⟨(R u32 Z1210 32),Z5414,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2019,Z6704,Z2019,Z2019⟩,⟨Z2807,(R Z7844 u118 118),Z2807,Z2807⟩,Z3637⟩⟩,⟨⟨⟨(R u67 Z345 67),Z4757,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨(R u32 Z1419 32),Z5776,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2240,(R Z7166 u118 118),Z2240,Z2240⟩,Z3041⟩,⟨⟨(R Z668 u69 69),Z5070,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1582 32),Z6244,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2388 112),(R (R Z7508 u21 21) u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3233⟩,⟨⟨(R Z984 u81 81),Z5265,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R Z1868 u68 68) u98 98),(R (R Z6481 u21 21) u85 85),(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,⟨Z2645,(R (R Z7674 u21 21) u85 85),Z2645,Z2645⟩,Z3451⟩,⟨⟨Z1254,Z5534,Z1254,Z1254⟩,⟨(R u112 Z2058 112),(R (R Z6979 u21 21) u85 85),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z2847,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3716,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5547,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2070 112),Z7010,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z2873⟩,⟨⟨(R u4 Z359 4),Z4769,(R u4 Z359 4),(R u4 Z359 4)⟩,⟨(R u32 Z1431 32),Z5786,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2249 48),(R (R Z7295 u21 21) u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3046⟩,⟨⟨(R Z692 u10 10),Z5087,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1603 96),Z6258,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2404 48),Z7531,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3251⟩,⟨⟨Z996,Z5274,Z996,Z996⟩,⟨(R u53 Z1874 53),(R (R Z6488 u21 21) u85 85),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R (R Z7679 u21 21) u85 85) u118 118),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3823,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1337,Z5597,Z1337,Z1337⟩,⟨(R (R Z2133 u73 73) u97 97),Z7091,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,Z2942⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4843,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1482,Z5851,Z1482,Z1482⟩,⟨Z2305,(R (R Z7341 u21 21) u85 85),Z2305,Z2305⟩,Z3087⟩,⟨⟨Z741,Z5140,Z741,Z741⟩,⟨(R u96 Z1649 96),(R (R Z6304 u21 21) u85 85),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2436 112),(R (R Z7575 u21 21) u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3318⟩,⟨⟨Z1095,Z5309,Z1095,Z1095⟩,⟨(R u34 Z1930 34),Z6586,(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨Z2678,Z7772,Z2678,Z2678⟩,Z3536⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3858,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨Z1371,Z5692,Z1371,Z1371⟩,⟨(R Z2183 u98 98),(R (R Z7114 u21 21) u85 85),(R Z2183 u98 98),(R Z2183 u98 98)⟩,Z2985⟩,⟨⟨Z548,Z4926,Z548,Z548⟩,⟨(R u32 Z1521 32),(R (R Z6054 u21 21) u85 85),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2335,(R Z7389 u118 118),Z2335,Z2335⟩,Z3144⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5184,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1770,Z6434,Z1770,Z1770⟩,⟨(R u112 Z2480 112),(R (R (R Z7638 u21 21) u85 85) u118 118),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3352⟩,⟨⟨(R Z1172 u21 21),Z5376,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z1998,Z6670,Z1998,Z1998⟩,⟨Z2749,(R Z7808 u118 118),Z2749,Z2749⟩,Z3595⟩⟩,⟨⟨⟨Z314,Z3882,Z314,Z314⟩,⟨Z1404,Z5738,Z1404,Z1404⟩,⟨Z2225,Z7148,Z2225,Z2225⟩,Z3009⟩,⟨⟨Z628,Z5059,Z628,Z628⟩,⟨(R u96 Z1560 96),(R Z6150 u118 118),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2361 48),Z7455,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3182⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5247,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u34 Z1821 34),(R (R Z6464 u21 21) u85 85),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u113 Z2603 113),(R (R Z7663 u21 21) u85 85),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3424⟩,⟨⟨(R u32 Z1219 32),Z5453,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2027,(R (R Z6920 u21 21) u85 85),Z2027,Z2027⟩,Z2830,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3756,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨(R Z1302 u81 81),Z5562,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u112 Z2076 112),Z7060,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z2891⟩,⟨⟨Z377,Z4778,Z377,Z377⟩,⟨(R u96 Z1445 96),Z5813,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2260 48),(R Z7315 u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3050⟩,⟨⟨(R u74 Z702 74),Z5103,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u32 Z1627 32),(R Z6274 u118 118),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2408 48),Z7546,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3261⟩,⟨⟨Z1016,Z5287,Z1016,Z1016⟩,⟨(R u53 Z1881 53),Z6500,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2664,(R (R Z7683 u21 21) u85 85),Z2664,Z2664⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3830,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1342,Z5649,Z1342,Z1342⟩,⟨(R u34 Z2138 34),Z7099,(R u34 Z2138 34),(R u34 Z2138 34)⟩,Z2962⟩,⟨⟨Z519,Z4862,Z519,Z519⟩,⟨Z1502,Z5862,Z1502,Z1502⟩,⟨Z2312,(R Z7348 u118 118),Z2312,Z2312⟩,Z3103⟩,⟨⟨Z748,Z5144,Z748,Z748⟩,⟨(R u96 Z1653 96),(R (R Z6353 u21 21) u85 85),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2462 48),Z7597,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3323⟩,⟨⟨Z1114,Z5336,Z1114,Z1114⟩,⟨(R u34 Z1943 34),Z6600,(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R u53 (R u49 Z2686 49) 53),Z7783,(R u53 (R u49 Z2686 49) 53),(R u53 (R u49 Z2686 49) 53)⟩,Z3555⟩⟩,⟨⟨⟨Z293,Z3862,Z293,Z293⟩,⟨Z1376,Z5702,Z1376,Z1376⟩,⟨Z2202,Z7120,Z2202,Z2202⟩,Z2989⟩,⟨⟨(R Z561 u73 73),Z5001,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u32 Z1531 32),Z6108,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2340,(R (R Z7399 u21 21) u85 85),Z2340,Z2340⟩,(R Z3155 u117 117)⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5197,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6448,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2484 112),(R (R Z7642 u21 21) u85 85),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3372⟩,⟨⟨Z1194,Z5389,Z1194,Z1194⟩,⟨Z2007,(R Z6682 u118 118),Z2007,Z2007⟩,⟨(R u53 Z2789 53),Z7816,(R u53 Z2789 53),(R u53 Z2789 53)⟩,Z3616⟩⟩,⟨⟨⟨(R Z322 u3 3),Z3886,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1408,Z5746,Z1408,Z1408⟩,⟨Z2230,Z7155,Z2230,Z2230⟩,(R (R Z3025 u51 51) u57 57)⟩,⟨⟨Z638,Z5063,Z638,Z638⟩,⟨(R u32 Z1575 32),Z6160,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2375 112),Z7500,(R u112 Z2375 112),(R u112 Z2375 112)⟩,(R Z3208 u118 118)⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5258,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u34 (R u4 Z1831 4) 34),(R (R Z6468 u21 21) u85 85),(R u34 (R u4 Z1831 4) 34),(R u34 (R u4 Z1831 4) 34)⟩,⟨(R u113 Z2613 113),(R (R Z7667 u21 21) u85 85),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3433⟩,⟨⟨(R u96 Z1235 96),Z5508,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2035 48),(R (R Z6971 u21 21) u85 85),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R Z2834 u117 117),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u4 Z159 4),Z3761,(R u4 Z159 4),(R u4 Z159 4)⟩,⟨Z1307,Z5573,Z1307,Z1307⟩,⟨(R (R Z2105 u9 9) u33 33),Z7067,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z405 u68 68),Z4794,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u96 Z1452 96),Z5825,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2274 112),(R (R Z7332 u21 21) u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3055⟩,⟨⟨Z721,Z5110,Z721,Z721⟩,⟨(R u32 Z1636 32),Z6284,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2428 112),Z7566,(R u112 Z2428 112),(R u112 Z2428 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z1028,Z5293,Z1028,Z1028⟩,⟨(R Z1893 u33 33),Z6528,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨Z2670,(R (R Z7687 u21 21) u85 85),Z2670,Z2670⟩,Z3498⟩⟩,⟨⟨⟨Z251,Z3847,Z251,Z251⟩,⟨(R u74 Z1350 74),Z5660,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R Z2159 u10 10),Z7105,(R Z2159 u10 10),(R Z2159 u10 10)⟩,(R (R Z2970 u50 50) u57 57)⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4877,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1511,Z5871,Z1511,Z1511⟩,⟨Z2319,Z7366,Z2319,Z2319⟩,Z3108⟩,⟨⟨Z774,Z5152,Z774,Z774⟩,⟨(R u96 Z1657 96),Z6380,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2472 112),Z7610,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3327⟩,⟨⟨(R Z1142 u85 85),Z5359,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R Z1971 u98 98) u118 118),Z6624,(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨(R u53 (R u49 Z2698 49) 53),Z7791,(R u53 (R u49 Z2698 49) 53),(R u53 (R u49 Z2698 49) 53)⟩,Z3561⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3868,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1385,Z5712,Z1385,Z1385⟩,⟨Z2206,Z7138,Z2206,Z2206⟩,Z2993⟩,⟨⟨(R u74 Z607 74),Z5028,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u32 Z1535 32),(R (R Z6122 u21 21) u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2344,(R (R Z7426 u21 21) u85 85),Z2344,Z2344⟩,Z3163⟩,⟨⟨Z922,Z5213,Z922,Z922⟩,⟨Z1799,(R (R Z6452 u21 21) u85 85),Z1799,Z1799⟩,⟨(R u113 Z2508 113),(R (R (R Z7655 u21 21) u85 85) u118 118),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3385⟩,⟨⟨Z1199,Z5404,Z1199,Z1199⟩,⟨Z2016,Z6692,Z2016,Z2016⟩,⟨Z2797,Z7837,Z2797,Z2797⟩,Z3620⟩⟩,⟨⟨⟨(R u67 Z333 67),Z4751,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨Z1412,Z5765,Z1412,Z1412⟩,⟨Z2237,(R Z7163 u118 118),Z2237,Z2237⟩,Z3032⟩,⟨⟨Z654,Z5067,Z654,Z654⟩,⟨(R u32 Z1579 32),Z6236,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2385 112),(R (R Z7505 u21 21) u85 85),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3226⟩,⟨⟨Z971,Z5262,Z971,Z971⟩,⟨(R Z1865 u98 98),(R (R (R Z6476 u21 21) u85 85) u118 118),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u113 Z2617 113),(R (R Z7671 u21 21) u85 85),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3443⟩,⟨⟨(R u96 Z1242 96),Z5524,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2047 48),(R (R Z6976 u21 21) u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R Z2839 u117 117),Z3697⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z163 u2 2) u3 3) 4),Z3793,(R u4 (R (R Z163 u2 2) u3 3) 4),(R u4 (R (R Z163 u2 2) u3 3) 4)⟩,⟨(R Z1330 u10 10),Z5581,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2110,Z7086,Z2110,Z2110⟩,(R u113 Z2934 113)⟩,⟨⟨(R u74 Z504 74),Z4807,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1466,Z5834,Z1466,Z1466⟩,⟨(R u112 Z2281 112),(R (R Z7337 u21 21) u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3077⟩,⟨⟨Z737,Z5132,Z737,Z737⟩,⟨(R u96 Z1645 96),Z6292,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2432 112),(R (R Z7571 u21 21) u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R Z1038 u68 68),Z5303,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z6576,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z2674,(R Z7723 u118 118),Z2674,Z2674⟩,Z3506⟩⟩,⟨⟨⟨Z263,Z3854,Z263,Z263⟩,⟨Z1360,Z5679,Z1360,Z1360⟩,⟨(R u74 Z2169 74),(R (R Z7110 u21 21) u85 85),(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z2979⟩,⟨⟨Z544,Z4904,Z544,Z544⟩,⟨(R Z1516 u85 85),Z6040,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2329,(R Z7383 u118 118),Z2329,Z2329⟩,(R u53 Z3119 53)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5167,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),Z6408,(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩,⟨(R u112 Z2476 112),(R (R Z7634 u21 21) u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3335⟩,⟨⟨Z1148,Z5368,Z1148,Z1148⟩,⟨Z1989,(R Z6656 u118 118),Z1989,Z1989⟩,⟨(R u53 Z2742 53),Z7801,(R u53 Z2742 53),(R u53 Z2742 53)⟩,Z3579⟩⟩,⟨⟨⟨Z304,Z3878,Z304,Z304⟩,⟨Z1397,Z5727,Z1397,Z1397⟩,⟨Z2217,Z7144,Z2217,Z2217⟩,Z2998⟩,⟨⟨Z621,Z5055,Z621,Z621⟩,⟨(R u96 Z1556 96),Z6135,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2351 48),(R (R Z7430 u21 21) u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3175⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5227,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u67 Z1809 67),(R (R Z6460 u21 21) u85 85),(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R u113 Z2552 113),(R (R Z7659 u21 21) u85 85),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3395⟩,⟨⟨(R u32 Z1212 32),Z5416,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2020,Z6710,Z2020,Z2020⟩,⟨Z2818,(R Z7845 u118 118),Z2818,Z2818⟩,Z3639⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4760,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u32 Z1420 32),Z5778,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2241,Z7169,Z2241,Z2241⟩,Z3042⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5071,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1599 96),(R (R Z6245 u21 21) u85 85),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2389 112),(R (R Z7509 u21 21) u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3234⟩,⟨⟨Z989,Z5266,Z989,Z989⟩,⟨(R Z1869 u68 68),(R (R Z6482 u21 21) u85 85),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2646,(R (R Z7675 u21 21) u85 85),Z2646,Z2646⟩,Z3452⟩,⟨⟨Z1255,Z5537,Z1255,Z1255⟩,⟨(R u112 Z2061 112),(R (R Z6980 u21 21) u85 85),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z2864,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3719,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1281,Z5548,Z1281,Z1281⟩,⟨(R u112 Z2071 112),Z7054,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z2876⟩,⟨⟨(R u4 Z360 4),Z4773,(R u4 Z360 4),(R u4 Z360 4)⟩,⟨(R u32 Z1432 32),Z5787,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2254 48),(R (R Z7308 u21 21) u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3047⟩,⟨⟨(R Z694 u10 10),Z5091,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1604 96),Z6264,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2405 48),Z7537,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3252⟩,⟨⟨Z998,Z5280,Z998,Z998⟩,⟨Z1875,(R (R Z6490 u21 21) u85 85),Z1875,Z1875⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R (R Z7680 u21 21) u85 85) u118 118),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3827,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1338,Z5603,Z1338,Z1338⟩,⟨(R (R Z2134 u73 73) u97 97),Z7094,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,Z2946⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4848,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1485,Z5857,Z1485,Z1485⟩,⟨Z2308,(R (R Z7342 u21 21) u85 85),Z2308,Z2308⟩,Z3092⟩,⟨⟨Z743,Z5141,Z743,Z743⟩,⟨(R u96 Z1650 96),Z6308,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2457 48),(R (R Z7576 u21 21) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3319⟩,⟨⟨Z1107,Z5312,Z1107,Z1107⟩,⟨(R u34 Z1931 34),Z6588,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨Z2679,Z7773,Z2679,Z2679⟩,Z3540⟩⟩,⟨⟨⟨Z287,Z3859,Z287,Z287⟩,⟨Z1372,Z5694,Z1372,Z1372⟩,⟨Z2189,(R (R Z7115 u21 21) u85 85),Z2189,Z2189⟩,Z2986⟩,⟨⟨(R u67 Z555 67),Z4932,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨(R u32 Z1522 32),Z6066,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2336,(R Z7390 u118 118),Z2336,Z2336⟩,Z3147⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5185,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1787 u3 3) u33 33),Z6436,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2481 112),(R (R Z7639 u21 21) u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3355⟩,⟨⟨Z1173,Z5378,Z1173,Z1173⟩,⟨Z2002,Z6672,Z2002,Z2002⟩,⟨Z2750,(R Z7809 u118 118),Z2750,Z2750⟩,Z3613⟩⟩,⟨⟨⟨Z315,Z3883,Z315,Z315⟩,⟨Z1405,Z5743,Z1405,Z1405⟩,⟨Z2226,Z7149,Z2226,Z2226⟩,Z3018⟩,⟨⟨Z632,Z5060,Z632,Z632⟩,⟨(R u96 Z1561 96),(R Z6152 u118 118),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2362 48),Z7468,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3184⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5248,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u34 (R u4 Z1822 4) 34),(R (R Z6465 u21 21) u85 85),(R u34 (R u4 Z1822 4) 34),(R u34 (R u4 Z1822 4) 34)⟩,⟨(R u113 Z2604 113),(R (R Z7664 u21 21) u85 85),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3427⟩,⟨⟨(R u32 Z1221 32),Z5459,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2028,(R (R Z6934 u21 21) u85 85),Z2028,Z2028⟩,Z2831,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3758,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨(R (R Z1304 u73 73) u81 81),Z5563,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2083,Z7061,Z2083,Z2083⟩,(R Z2892 u118 118)⟩,⟨⟨Z383,Z4779,Z383,Z383⟩,⟨(R u96 Z1446 96),Z5815,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2261 48),Z7319,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3051⟩,⟨⟨Z706,Z5104,Z706,Z706⟩,⟨(R u32 Z1628 32),(R Z6276 u118 118),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2409 48),Z7551,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3262⟩,⟨⟨Z1017,Z5288,Z1017,Z1017⟩,⟨(R u53 Z1885 53),Z6508,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2666,(R (R Z7684 u21 21) u85 85),Z2666,Z2666⟩,Z3493⟩⟩,⟨⟨⟨Z247,Z3831,Z247,Z247⟩,⟨(R u74 Z1343 74),Z5657,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u34 Z2141 34),Z7100,(R u34 Z2141 34),(R u34 Z2141 34)⟩,Z2965⟩,⟨⟨Z522,Z4865,Z522,Z522⟩,⟨Z1504,Z5865,Z1504,Z1504⟩,⟨Z2313,Z7362,Z2313,Z2313⟩,Z3104⟩,⟨⟨Z749,Z5145,Z749,Z749⟩,⟨(R u96 Z1654 96),(R (R Z6354 u21 21) u85 85),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2466 48),(R Z7600 u118 118),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3324⟩,⟨⟨(R Z1119 u21 21),Z5337,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1948,Z6606,Z1948,Z1948⟩,⟨(R u53 (R u49 Z2687 49) 53),Z7784,(R u53 (R u49 Z2687 49) 53),(R u53 (R u49 Z2687 49) 53)⟩,Z3557⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3863,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1377,Z5704,Z1377,Z1377⟩,⟨Z2203,(R Z7123 u118 118),Z2203,Z2203⟩,Z2990⟩,⟨⟨Z565,Z5007,Z565,Z565⟩,⟨(R u32 Z1532 32),Z6114,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2341,(R (R Z7411 u21 21) u85 85),Z2341,Z2341⟩,(R Z3156 u117 117)⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5203,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1796,(R (R Z6449 u21 21) u85 85),Z1796,Z1796⟩,⟨(R u112 Z2485 112),(R (R Z7652 u21 21) u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3375⟩,⟨⟨(R Z1195 u85 85),Z5391,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2009,(R Z6684 u118 118),Z2009,Z2009⟩,⟨(R u53 Z2790 53),Z7832,(R u53 Z2790 53),(R u53 Z2790 53)⟩,Z3617⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4743,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1409,Z5747,Z1409,Z1409⟩,⟨Z2231,Z7156,Z2231,Z2231⟩,Z3028⟩,⟨⟨(R Z639 u9 9),Z5064,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1576 32),Z6162,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2376 112),(R (R Z7501 u21 21) u85 85),(R u112 Z2376 112),(R u112 Z2376 112)⟩,(R Z3210 u118 118)⟩,⟨⟨Z967,Z5259,Z967,Z967⟩,⟨(R u34 (R u4 Z1834 4) 34),(R (R Z6470 u21 21) u85 85),(R u34 (R u4 Z1834 4) 34),(R u34 (R u4 Z1834 4) 34)⟩,⟨(R u113 Z2614 113),(R (R (R Z7668 u21 21) u85 85) u118 118),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3434⟩,⟨⟨(R u96 Z1236 96),Z5513,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2039 48),(R (R Z6973 u21 21) u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R Z2835 u117 117),Z3675⟩⟩⟩,⟨⟨⟨⟨(R u4 Z160 4),Z3762,(R u4 Z160 4),(R u4 Z160 4)⟩,⟨Z1309,Z5574,Z1309,Z1309⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7070 u21 21) u85 85),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u74 Z497 74),Z4796,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1456 96),Z5827,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2275 112),(R (R Z7334 u21 21) u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3056⟩,⟨⟨Z724,Z5116,Z724,Z724⟩,⟨(R u32 Z1642 32),Z6286,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2429 112),(R (R Z7567 u21 21) u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z1030,Z5298,Z1030,Z1030⟩,⟨Z1899,Z6532,Z1899,Z1899⟩,⟨Z2671,Z7705,Z2671,Z2671⟩,Z3500⟩⟩,⟨⟨⟨Z257,Z3848,Z257,Z257⟩,⟨Z1351,Z5668,Z1351,Z1351⟩,⟨Z2165,Z7106,Z2165,Z2165⟩,(R (R Z2971 u50 50) u57 57)⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4900,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R Z1513 u85 85),Z5872,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2326,Z7374,Z2326,Z2326⟩,Z3109⟩,⟨⟨Z775,Z5156,Z775,Z775⟩,⟨(R u96 Z1658 96),(R (R Z6401 u21 21) u85 85),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2473 112),Z7611,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3328⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z5360,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R Z1974 u118 118),Z6632,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u53 Z2736 53),Z7792,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3564⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3874,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1388,Z5713,Z1388,Z1388⟩,⟨Z2209,(R Z7140 u118 118),Z2209,Z2209⟩,Z2994⟩,⟨⟨(R Z616 u68 68),Z5043,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R u96 Z1546 96),(R (R Z6124 u21 21) u85 85),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2345,(R (R Z7427 u21 21) u85 85),Z2345,Z2345⟩,Z3165⟩,⟨⟨Z927,Z5217,Z927,Z927⟩,⟨(R u67 Z1800 67),(R (R Z6457 u21 21) u85 85),(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u113 Z2512 113),(R (R Z7656 u21 21) u85 85),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3392⟩,⟨⟨(R u32 Z1203 32),Z5405,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2017,Z6696,Z2017,Z2017⟩,⟨(R u53 Z2802 53),Z7838,(R u53 Z2802 53),(R u53 Z2802 53)⟩,Z3632⟩⟩,⟨⟨⟨Z336,Z4752,Z336,Z336⟩,⟨(R u32 Z1414 32),Z5767,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2238,(R Z7164 u118 118),Z2238,Z2238⟩,Z3035⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5068,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1580 32),Z6238,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2386 112),(R (R Z7506 u21 21) u85 85),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3228⟩,⟨⟨(R u67 Z972 67),Z5263,(R u67 Z972 67),(R u67 Z972 67)⟩,⟨(R (R Z1866 u68 68) u98 98),(R (R Z6478 u21 21) u85 85),(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨Z2626,(R (R Z7672 u21 21) u85 85),Z2626,Z2626⟩,Z3445⟩,⟨⟨(R u96 Z1245 96),Z5526,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2048 48),(R (R (R Z6977 u21 21) u85 85) u118 118),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z2840,Z3699⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z164 u2 2) u3 3) 4),Z3794,(R u4 (R (R Z164 u2 2) u3 3) 4),(R u4 (R (R Z164 u2 2) u3 3) 4)⟩,⟨(R Z1333 u10 10),Z5583,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2115,Z7087,Z2115,Z2115⟩,(R u113 Z2936 113)⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4816,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1472,Z5837,Z1472,Z1472⟩,⟨(R u112 Z2286 112),(R (R (R Z7338 u21 21) u85 85) u118 118),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3078⟩,⟨⟨Z738,Z5133,Z738,Z738⟩,⟨(R u96 Z1646 96),(R (R Z6301 u21 21) u85 85),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2433 112),(R (R Z7572 u21 21) u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R Z1039 u68 68),Z5304,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z6578,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨Z2675,(R Z7724 u118 118),Z2675,Z2675⟩,Z3528⟩⟩,⟨⟨⟨Z267,Z3855,Z267,Z267⟩,⟨Z1362,Z5681,Z1362,Z1362⟩,⟨(R u74 Z2172 74),(R (R Z7111 u21 21) u85 85),(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z2982⟩,⟨⟨Z545,Z4910,Z545,Z545⟩,⟨(R Z1517 u85 85),Z6044,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2330,Z7384,Z2330,Z2330⟩,Z3121⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5173,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),Z6414,(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50)⟩,⟨(R u112 Z2477 112),(R (R Z7635 u21 21) u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3337⟩,⟨⟨Z1165,Z5369,Z1165,Z1165⟩,⟨Z1990,Z6660,Z1990,Z1990⟩,⟨(R u53 Z2743 53),(R Z7803 u118 118),(R u53 Z2743 53),(R u53 Z2743 53)⟩,Z3591⟩⟩,⟨⟨⟨Z308,Z3879,Z308,Z308⟩,⟨Z1399,Z5728,Z1399,Z1399⟩,⟨Z2218,Z7145,Z2218,Z2218⟩,Z2999⟩,⟨⟨Z622,Z5056,Z622,Z622⟩,⟨(R u96 Z1557 96),Z6140,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2352 48),(R (R Z7431 u21 21) u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3176⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5230,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R Z1812 u97 97),(R (R Z6461 u21 21) u85 85),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2557 113),(R (R Z7660 u21 21) u85 85),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3397⟩,⟨⟨(R u32 Z1215 32),Z5417,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2024,Z6712,Z2024,Z2024⟩,⟨Z2821,(R Z7848 u118 118),Z2821,Z2821⟩,Z3641⟩⟩,⟨⟨⟨Z353,Z4762,Z353,Z353⟩,⟨(R u32 Z1425 32),Z5780,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2243 48),Z7170,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3043⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5072,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1600 96),(R (R Z6246 u21 21) u85 85),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2390 112),(R (R Z7510 u21 21) u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3235⟩,⟨⟨Z990,Z5267,Z990,Z990⟩,⟨(R (R Z1870 u68 68) u98 98),(R (R Z6484 u21 21) u85 85),(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨Z2647,(R (R Z7676 u21 21) u85 85),Z2647,Z2647⟩,Z3454⟩,⟨⟨(R (R Z1275 u9 9) u17 17),Z5538,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u112 Z2064 112),(R (R Z6981 u21 21) u85 85),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z2865,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3735,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨Z1284,Z5558,Z1284,Z1284⟩,⟨(R u112 Z2073 112),Z7055,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R Z2887 u118 118)⟩,⟨⟨(R u4 Z366 4),Z4774,(R u4 Z366 4),(R u4 Z366 4)⟩,⟨(R u96 Z1440 96),Z5788,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2255 48),Z7311,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3048⟩,⟨⟨Z695,Z5097,Z695,Z695⟩,⟨(R u96 Z1605 96),Z6270,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2406 48),Z7539,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3255⟩,⟨⟨(R u4 Z999 4),Z5284,(R u4 Z999 4),(R u4 Z999 4)⟩,⟨(R u53 Z1879 53),(R (R Z6492 u21 21) u85 85),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2660,(R (R (R Z7681 u21 21) u85 85) u118 118),Z2660,Z2660⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3828,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1340,Z5624,Z1340,Z1340⟩,⟨(R (R Z2135 u73 73) u97 97),(R (R Z7095 u21 21) u85 85),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,Z2958⟩,⟨⟨Z512,Z4854,Z512,Z512⟩,⟨(R Z1490 u21 21),Z5859,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2310,Z7345,Z2310,Z2310⟩,Z3093⟩,⟨⟨Z746,Z5142,Z746,Z746⟩,⟨(R u96 Z1651 96),Z6328,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2458 48),(R (R Z7577 u21 21) u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3320⟩,⟨⟨Z1108,Z5330,Z1108,Z1108⟩,⟨Z1934,Z6594,Z1934,Z1934⟩,⟨Z2680,Z7774,Z2680,Z2680⟩,Z3542⟩⟩,⟨⟨⟨Z288,Z3860,Z288,Z288⟩,⟨Z1374,Z5695,Z1374,Z1374⟩,⟨Z2191,(R (R Z7116 u21 21) u85 85),Z2191,Z2191⟩,Z2987⟩,⟨⟨(R u67 Z556 67),Z4951,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R u32 Z1523 32),(R Z6084 u118 118),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2338,Z7392,Z2338,Z2338⟩,(R Z3152 u117 117)⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5186,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6444,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2482 112),(R (R Z7640 u21 21) u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3357⟩,⟨⟨Z1181,Z5380,Z1181,Z1181⟩,⟨Z2004,(R Z6674 u118 118),Z2004,Z2004⟩,⟨Z2754,(R Z7811 u118 118),Z2754,Z2754⟩,Z3614⟩⟩,⟨⟨⟨Z316,Z3884,Z316,Z316⟩,⟨Z1406,Z5744,Z1406,Z1406⟩,⟨Z2227,Z7150,Z2227,Z2227⟩,(R (R Z3021 u51 51) u57 57)⟩,⟨⟨Z633,Z5061,Z633,Z633⟩,⟨(R u32 Z1573 32),Z6154,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2363 48),(R (R Z7489 u21 21) u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3191⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5253,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u4 Z1828 4),(R (R Z6466 u21 21) u85 85),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u113 Z2605 113),(R (R Z7665 u21 21) u85 85),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3428⟩,⟨⟨(R u96 Z1229 96),Z5480,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2029,(R (R Z6947 u21 21) u85 85),Z2029,Z2029⟩,Z2832,Z3651⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u68 68),Z3759,(R (R u67 Z139 67) u68 68),(R (R u67 Z139 67) u68 68)⟩,⟨(R (R Z1305 u73 73) u81 81),Z5564,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2084,(R Z7063 u118 118),Z2084,Z2084⟩,(R u113 Z2921 113)⟩,⟨⟨Z403,Z4784,Z403,Z403⟩,⟨(R u96 Z1450 96),Z5816,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2269 112),(R (R Z7320 u21 21) u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3052⟩,⟨⟨(R u74 Z714 74),Z5107,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1629 32),Z6278,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2410 48),Z7554,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3264⟩,⟨⟨Z1019,Z5289,Z1019,Z1019⟩,⟨(R u53 Z1887 53),Z6512,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2668,(R (R Z7685 u21 21) u85 85),Z2668,Z2668⟩,Z3495⟩⟩,⟨⟨⟨Z249,Z3832,Z249,Z249⟩,⟨(R u74 Z1347 74),Z5658,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u34 Z2144 34),(R Z7102 u118 118),(R u34 Z2144 34),(R u34 Z2144 34)⟩,(R (R Z2967 u50 50) u57 57)⟩,⟨⟨Z531,Z4870,Z531,Z531⟩,⟨Z1505,Z5869,Z1505,Z1505⟩,⟨Z2314,Z7364,Z2314,Z2314⟩,Z3105⟩,⟨⟨Z772,Z5146,Z772,Z772⟩,⟨(R u96 Z1655 96),(R (R Z6355 u21 21) u85 85),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2467 48),Z7602,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3325⟩,⟨⟨Z1133,Z5353,Z1133,Z1133⟩,⟨Z1954,(R Z6612 u118 118),Z1954,Z1954⟩,⟨(R u53 (R u49 Z2692 49) 53),Z7785,(R u53 (R u49 Z2692 49) 53),(R u53 (R u49 Z2692 49) 53)⟩,Z3559⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3864,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1380,Z5706,Z1380,Z1380⟩,⟨Z2204,Z7126,Z2204,Z2204⟩,Z2991⟩,⟨⟨(R Z588 u10 10),Z5015,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1533 32),Z6118,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2342,(R (R Z7423 u21 21) u85 85),Z2342,Z2342⟩,(R Z3157 u117 117)⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5205,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1797,(R (R Z6450 u21 21) u85 85),Z1797,Z1797⟩,⟨(R u112 Z2487 112),(R (R Z7653 u21 21) u85 85),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3378⟩,⟨⟨(R Z1196 u85 85),Z5393,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2014,(R Z6686 u118 118),Z2014,Z2014⟩,⟨Z2795,(R Z7833 u118 118),Z2795,Z2795⟩,Z3618⟩⟩,⟨⟨⟨(R Z326 u3 3),Z4745,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1410,Z5749,Z1410,Z1410⟩,⟨Z2235,(R Z7158 u118 118),Z2235,Z2235⟩,Z3029⟩,⟨⟨(R Z640 u9 9),Z5065,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1577 32),Z6163,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2377 112),(R (R Z7503 u21 21) u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3211⟩,⟨⟨(R u67 Z968 67),Z5260,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨Z1850,(R (R Z6472 u21 21) u85 85),Z1850,Z1850⟩,⟨(R u113 Z2615 113),(R (R Z7669 u21 21) u85 85),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3437⟩,⟨⟨(R u96 Z1238 96),Z5521,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2041 48),(R (R Z6974 u21 21) u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R Z2836 u117 117),Z3679⟩⟩⟩,⟨⟨⟨⟨(R u4 Z161 4),Z3763,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨Z1312,Z5575,Z1312,Z1312⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7082,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R u113 Z2930 113)⟩,⟨⟨(R u74 Z498 74),Z4799,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1457 96),Z5831,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2279 112),(R (R Z7335 u21 21) u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3067⟩,⟨⟨Z735,Z5122,Z735,Z735⟩,⟨(R u96 Z1643 96),Z6288,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2430 112),(R (R Z7569 u21 21) u85 85),(R u112 Z2430 112),(R u112 Z2430 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R Z1036 u68 68),Z5299,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R (R Z1918 u97 97) u117 117),Z6572,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2672,(R Z7718 u118 118),Z2672,Z2672⟩,Z3503⟩⟩,⟨⟨⟨Z261,Z3849,Z261,Z261⟩,⟨(R u74 Z1353 74),Z5669,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u74 Z2166 74),(R (R Z7107 u21 21) u85 85),(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z2976⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4902,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R Z1514 u85 85),Z5951,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2327,Z7375,Z2327,Z2327⟩,(R u53 Z3114 53)⟩,⟨⟨Z777,Z5160,Z777,Z777⟩,⟨(R u34 Z1723 34),(R (R Z6402 u21 21) u85 85),(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u112 Z2474 112),Z7616,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3331⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5362,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R (R Z1976 u98 98) u118 118),Z6640,(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨(R u53 Z2737 53),Z7797,(R u53 Z2737 53),(R u53 Z2737 53)⟩,Z3566⟩⟩,⟨⟨⟨Z300,Z3875,Z300,Z300⟩,⟨Z1390,Z5714,Z1390,Z1390⟩,⟨Z2212,Z7142,Z2212,Z2212⟩,Z2995⟩,⟨⟨Z618,Z5046,Z618,Z618⟩,⟨(R u96 Z1547 96),Z6128,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2349 48),(R (R Z7428 u21 21) u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3166⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5224,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u67 Z1801 67),(R (R Z6458 u21 21) u85 85),(R u67 Z1801 67),(R u67 Z1801 67)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R Z7657 u21 21) u85 85),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,Z3393⟩,⟨⟨(R u32 Z1209 32),Z5413,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2018,Z6698,Z2018,Z2018⟩,⟨(R u53 Z2803 53),Z7841,(R u53 Z2803 53),(R u53 Z2803 53)⟩,Z3633⟩⟩,⟨⟨⟨(R u67 Z344 67),Z4754,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨(R u32 Z1418 32),Z5775,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2239,(R Z7165 u118 118),Z2239,Z2239⟩,Z3037⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5069,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1581 32),Z6242,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2387 112),(R (R (R Z7507 u21 21) u85 85) u118 118),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3232⟩,⟨⟨(R u67 Z979 67),Z5264,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R (R Z1867 u68 68) u98 98),(R (R Z6480 u21 21) u85 85),(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨Z2628,(R (R (R Z7673 u21 21) u85 85) u118 118),Z2628,Z2628⟩,Z3446⟩,⟨⟨(R u96 Z1247 96),Z5529,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2050 48),(R (R Z6978 u21 21) u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z2841,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z165 u2 2) u3 3) 4),Z3799,(R u4 (R (R Z165 u2 2) u3 3) 4),(R u4 (R (R Z165 u2 2) u3 3) 4)⟩,⟨Z1335,Z5585,Z1335,Z1335⟩,⟨(R Z2130 u97 97),Z7088,(R Z2130 u97 97),(R Z2130 u97 97)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4820,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1476,Z5841,Z1476,Z1476⟩,⟨(R u112 Z2287 112),(R (R Z7339 u21 21) u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3080⟩,⟨⟨Z739,Z5137,Z739,Z739⟩,⟨(R u96 Z1647 96),(R (R Z6302 u21 21) u85 85),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2434 112),(R (R (R Z7573 u21 21) u85 85) u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R Z1040 u68 68),Z5305,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z6580,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z2676,Z7731,Z2676,Z2676⟩,Z3531⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3856,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨Z1363,Z5683,Z1363,Z1363⟩,⟨(R u74 Z2178 74),(R (R Z7112 u21 21) u85 85),(R u74 Z2178 74),(R u74 Z2178 74)⟩,Z2983⟩,⟨⟨(R u67 Z546 67),Z4915,(R u67 Z546 67),(R u67 Z546 67)⟩,⟨(R Z1518 u85 85),Z6050,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2332,Z7386,Z2332,Z2332⟩,(R u53 Z3125 53)⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5178,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),Z6428,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50)⟩,⟨(R u112 Z2478 112),(R (R Z7636 u21 21) u85 85),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3339⟩,⟨⟨Z1167,Z5370,Z1167,Z1167⟩,⟨Z1993,Z6664,Z1993,Z1993⟩,⟨(R u53 Z2744 53),Z7805,(R u53 Z2744 53),(R u53 Z2744 53)⟩,Z3593⟩⟩,⟨⟨⟨Z309,Z3880,Z309,Z309⟩,⟨Z1401,Z5731,Z1401,Z1401⟩,⟨Z2219,Z7146,Z2219,Z2219⟩,Z3005⟩,⟨⟨Z626,Z5057,Z626,Z626⟩,⟨(R u96 Z1558 96),Z6142,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2359 48),(R (R Z7432 u21 21) u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3180⟩,⟨⟨Z936,Z5236,Z936,Z936⟩,⟨Z1818,(R (R Z6462 u21 21) u85 85),Z1818,Z1818⟩,⟨(R (R Z2574 u98 98) u118 118),(R (R Z7661 u21 21) u85 85),(R (R Z2574 u98 98) u118 118),(R (R Z2574 u98 98) u118 118)⟩,Z3399⟩,⟨⟨(R u32 Z1216 32),Z5423,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2025,(R (R Z6889 u21 21) u85 85),Z2025,Z2025⟩,⟨Z2822,Z7851,Z2822,Z2822⟩,Z3642⟩⟩,⟨⟨⟨(R u4 Z354 4),Z4763,(R u4 Z354 4),(R u4 Z354 4)⟩,⟨(R u32 Z1426 32),Z5784,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2247 48),Z7171,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3044⟩,⟨⟨Z671,Z5077,Z671,Z671⟩,⟨(R u96 Z1601 96),(R (R Z6248 u21 21) u85 85),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2402 48),(R (R Z7511 u21 21) u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3248⟩,⟨⟨(R u4 Z992 4),Z5269,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨Z1871,(R (R Z6485 u21 21) u85 85),Z1871,Z1871⟩,⟨Z2648,(R (R Z7677 u21 21) u85 85),Z2648,Z2648⟩,Z3455⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5541,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2065 112),Z7001,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z2866,Z3708⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27823 ok27823)

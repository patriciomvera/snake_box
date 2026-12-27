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
private def s21948 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1143993478645571600) (lf 90117) (lf 90117)) (node (lf 12416622771) (lf 7896107279136445759534) (lf 12416622771) (lf 12416622771)) (lf 48934106587159) (lf 9298262528114529304756)) (node (node (lf 114910844559501) (lf 1144031961552699459) (lf 114910844559501) (lf 114910844559501)) (node (lf 67624059232307) (lf 134149948997646) (lf 67624059232307) (lf 67624059232307)) (lf 138003676356819) (lf 14093884496544902398014)) (node (node (lf 121506572230797) (lf 6715425574329711493144) (lf 121506572230797) (lf 121506572230797)) (node (lf 1548465) (lf 97867541135396) (lf 1548465) (lf 1548465)) (lf 1892581) (lf 3309863)) (node (node (lf 128105521160357) (lf 9150341752166807830558) (lf 128105521160357) (lf 128105521160357)) (node (lf 61028197523471) (lf 134153975529546) (lf 61028197523471) (lf 61028197523471)) (lf 69826572574799) (lf 3391835))) (node (node (node (lf 2751602693) (lf 927828389891956766) (lf 2751602693) (lf 2751602693)) (node (lf 34638307680279) (lf 7822320309438543102010) (lf 34638307680279) (lf 34638307680279)) (lf 135804250415255) (lf 9150697582724241866934)) (node (node (lf 47832447049751) (lf 6420169582758764707864) (lf 47832447049751) (lf 47832447049751)) (node (lf 1126004373065261210) (lf 9224443971639603740686) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 6241869909) (lf 3195139)) (node (node (lf 999886538786652302) (lf 7896044216647034552344) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 14430101703) (lf 9224480012531250675748) (lf 14430101703) (lf 14430101703)) (lf 16040911047) (lf 3424565)) (node (node (lf 1433647) (lf 7379472340983537303592) (lf 1433647) (lf 1433647)) (node (lf 8781587041621250719886) (lf 137450899849266) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 9372026984762365821102) (lf 3178857))) (node (node (node (lf 112711552868493) (lf 837765192699297838) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015642841239) (lf 9076545758776975998988) (lf 105015642841239) (lf 105015642841239)) (lf 5973401673) (lf 2056315)) (node (node (lf 1261056277933662230) (lf 9150296712871999160344) (lf 1261056277933662230) (lf 1261056277933662230)) (node (lf 12685107357) (lf 8560090973405255712790) (lf 12685107357) (lf 12685107357)) (lf 16980353229) (lf 3178761)) (node (node (lf 98967590600869) (lf 9298086838244058185752) (lf 98967590600869) (lf 98967590600869)) (node (lf 58829979639883) (lf 115459861659686) (lf 58829979639883) (lf 58829979639883)) (lf 132506789388457) (lf 3211591)) (node (node (lf 3288703017) (lf 7896026211044618059816) (lf 3288703017) (lf 3288703017)) (node (lf 14027432081) (lf 127556905664586) (lf 14027432081) (lf 14027432081)) (lf 16443662515) (lf 3342709))) (node (node (node (lf 43433863667727) (lf 927843783054745658) (lf 43433863667727) (lf 43433863667727)) (node (lf 8120639543) (lf 84671925010446) (lf 8120639543) (lf 8120639543)) (lf 1794139) (lf 9372081034555501134010)) (node (node (lf 102815008792731) (lf 6420241640352802766872) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325087) (lf 127553684439066) (lf 12819325087) (lf 12819325087)) (lf 17114587351) (lf 3391773)) (node (node (lf 12282355879) (lf 9297915703657241051164) (lf 12282355879) (lf 12282355879)) (node (lf 128657491869899) (lf 1720402) (lf 128657491869899) (lf 128657491869899)) (lf 1007723) (lf 3440975)) (node (node (lf 1378133375436873762) (lf 7822347321140702724136) (lf 1378133375436873762) (lf 1378133375436873762)) (lf 133055538446547) (lf 139104664576213) (lf 3375485)))) (node (node (node (node (lf 1161964990027087876) (lf 1116976278524944408) (lf 1161964990027087876) (lf 1161964990027087876)) (node (lf 134702322573477) (lf 9298059828740921819182) (lf 134702322573477) (lf 134702322573477)) (lf 47834326425623) (lf 69827109511223)) (node (node (lf 12147990681) (lf 1135043453861691427) (lf 12147990681) (lf 12147990681)) (node (lf 11585104751533025091634) (lf 8560090969007209201678) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 138003676356763) (lf 140204578889919)) (node (node (lf 1302559) (lf 6863008534118911098904) (lf 1302559) (lf 1302559)) (node (lf 614467) (lf 130852890460196) (lf 614467) (lf 614467)) (lf 1990887) (lf 3440941)) (node (node (lf 1044936280432255142) (lf 7379481342685233922078) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 114912858300615) (lf 130857453863016) (lf 114912858300615) (lf 114912858300615)) (lf 13503521126143666798638) (lf 3408225))) (node (node (node (lf 4899282961) (lf 1080950779503992862) (lf 4899282961) (lf 4899282961)) (node (lf 34638307581975) (lf 9298059835337991585850) (lf 34638307581975) (lf 34638307581975)) (lf 135804116164807) (lf 66528440393833)) (node (node (lf 1252047979033116695) (lf 6346391613663047041048) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4094124085) (lf 90170020102166) (lf 4094124085) (lf 4094124085)) (lf 8389369941) (lf 3260675)) (node (node (lf 303139) (lf 7896107267041817853976) (lf 303139) (lf 303139)) (node (lf 57729796874311) (lf 111061815083046) (lf 57729796874311) (lf 57729796874311)) (lf 1908841) (lf 3473719)) (node (node (lf 11142328850567662002214) (lf 7379481348182792060968) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1712209) (lf 9076689894855773044786) (lf 1712209) (lf 1712209)) (lf 7584211049) (lf 3178861))) (node (node (node (lf 112161729937549) (lf 954858784151855150) (lf 112161729937549) (lf 112161729937549)) (node (lf 135801968418967) (lf 127552744914956) (lf 135801968418967) (lf 135801968418967)) (lf 8120901717) (lf 68727731871803)) (node (node (lf 118759605084310) (lf 6641584554839210524696) (lf 118759605084310) (lf 118759605084310)) (node (lf 16980091061) (lf 111060741341206) (lf 16980091061) (lf 16980091061)) (lf 6376087639) (lf 3244303)) (node (node (lf 125356406571173) (lf 9150548914451132366872) (lf 125356406571173) (lf 125356406571173)) (node (lf 99739700883462732043010058) (lf 7453376409769309945894) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 136905372803273) (lf 3342663)) (node (node (lf 16174686383) (lf 7379535391378320605224) (lf 16174686383) (lf 16174686383)) (node (lf 1728595) (lf 127557442535506) (lf 1728595) (lf 1728595)) (lf 16846315731) (lf 3309943))) (node (node (node (lf 10671497359) (lf 1135009369000796218) (lf 10671497359) (lf 10671497359)) (node (lf 12416639157) (lf 8781388847497343172622) (lf 12416639157) (lf 12416639157)) (lf 67626072694811) (lf 8389615733)) (node (node (lf 119857371906203) (lf 6641611576436974796824) (lf 119857371906203) (lf 119857371906203)) (node (lf 17114325175) (lf 137449289236506) (lf 17114325175) (lf 17114325175)) (lf 17114587295) (lf 3440927)) (node (node (lf 57727112241189) (lf 7379517370382741323804) (lf 57727112241189) (lf 57727112241189)) (node (lf 12249052440094493458444) (lf 2015350) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 8255266891) (lf 3227987)) (node (node (lf 102266796671155) (lf 9150548923247225389096) (lf 102266796671155) (lf 102266796671155)) (lf 12544308438262711230546) (lf 139104933028021) (lf 3506557)))) (node (node (node (node (lf 1237135) (lf 1144000075715338268) (lf 1237135) (lf 1237135)) (node (lf 16443187381) (lf 8043681235024925491252) (lf 16443187381) (lf 16443187381)) (lf 103367511432038939215151174) (lf 1684412239320891446)) (node (node (lf 12080873624) (lf 1144052852273938499) (lf 12080873624) (lf 12080873624)) (node (lf 138001394393267) (lf 127552879132686) (lf 138001394393267) (lf 138001394393267)) (lf 138003407790235) (lf 140204310388927)) (node (node (lf 10551960982613777399830) (lf 7822239225953552613400) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12027664488512367419458) (lf 108862657576996) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 15638241445) (lf 3457327)) (node (node (lf 11068316686594672459788) (lf 9297996769550045495326) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 122609439695047) (lf 137455463252086) (lf 122609439695047) (lf 122609439695047)) (lf 132507192058031) (lf 3514795))) (node (node (node (lf 5033271307) (lf 1134993975838007326) (lf 5033271307) (lf 5033271307)) (node (lf 93696104730989123407855654) (lf 84671790792716) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 9076798002144061571270) (lf 136905775554793)) (node (node (lf 14429659287) (lf 6862900447727854010392) (lf 14429659287) (lf 14429659287)) (node (lf 4094074925) (lf 1228822) (lf 4094074925) (lf 4094074925)) (lf 8389369885) (lf 3326211)) (node (node (lf 29139809902597) (lf 9298059816646293913624) (lf 29139809902597) (lf 29139809902597)) (node (lf 128107668906183) (lf 134151559610406) (lf 128107668906183) (lf 128107668906183)) (lf 1621361844068098088) (lf 3375425)) (node (node (lf 855780697969049742) (lf 7822230227550390878248) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7583965261) (lf 9224443991430813040690) (lf 7583965261) (lf 7583965261)) (lf 132507191877809) (lf 3244399))) (node (node (node (lf 25839664226315) (lf 1116988373153112110) (lf 25839664226315) (lf 25839664226315)) (node (lf 7010591510958326464662) (lf 9076599801972504543244) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16711885015) (lf 13946306040904549089338)) (node (node (lf 32437673615371) (lf 7527028270378879615000) (lf 32437673615371) (lf 32437673615371)) (node (lf 1564735) (lf 135249997512726) (lf 1564735) (lf 1564735)) (lf 8523604055) (lf 3293463)) (node (node (lf 1324083581899038754) (lf 7379409283991684235292) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 120410416455883) (lf 108863597101106) (lf 120410416455883) (lf 120410416455883)) (lf 9150666052579048063176) (lf 3195211)) (node (node (lf 11879653521) (lf 8043618178033072422952) (lf 11879653521) (lf 11879653521)) (node (lf 1522266157846519874) (lf 135255500439656) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 68727597867093) (lf 3424633))) (node (node (node (lf 13892837519) (lf 1144024264971190339) (lf 13892837519) (lf 13892837519)) (node (lf 12416622761) (lf 91268994875406) (lf 12416622761) (lf 12416622761)) (lf 104576584825608357357895706) (lf 139105000128732)) (node (node (lf 1279055281468424204) (lf 7527055291976643887128) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 9371806279240076607646) (lf 108861986488346) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 1827037) (lf 3227941)) (node (node (lf 7046766631) (lf 6346436652957855711262) (lf 7046766631) (lf 7046766631)) (node (lf 990906280989769868) (lf 127556637229126) (lf 990906280989769868) (lf 990906280989769868)) (lf 7584178221) (lf 3391829)) (node (node (lf 133053390700723) (lf 7896107278036934131756) (lf 133053390700723) (lf 133053390700723)) (lf 134704738771155) (lf 139104664461525) (lf 3506559)))) (node (node (node (node (lf 1630359) (lf 819741997224189982) (lf 1630359) (lf 1630359)) (node (lf 9002857885867424759972) (lf 8043681236124437119030) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 119311441748167) (lf 140204310421687)) (node (node (lf 1237015) (lf 7379409277394614468624) (lf 1237015) (lf 1237015)) (node (lf 138001528610971) (lf 137448483930126) (lf 138001528610971) (lf 138001528610971)) (lf 9224371956933029609626) (lf 1148555359906676926)) (node (node (lf 105014032031887) (lf 9297978751853001097240) (lf 105014032031887) (lf 105014032031887)) (node (lf 118211393167559) (lf 134151425392676) (lf 118211393167559) (lf 118211393167559)) (lf 16577798375) (lf 3309875)) (node (node (lf 103365905588388) (lf 7896107270340352737310) (lf 103365905588388) (lf 103365905588388)) (node (lf 122609439694991) (lf 127555295051826) (lf 122609439694991) (lf 122609439694991)) (lf 140203773255855) (lf 3228003))) (node (node (node (lf 1155085) (lf 1144006672785104936) (lf 1155085) (lf 1155085)) (node (lf 101717107957911) (lf 9002749775282748817420) (lf 101717107957911) (lf 101717107957911)) (lf 9076798002144061472918) (lf 1121531563521933528)) (node (node (lf 118209782210711) (lf 7822131139562495524888) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389107757) (lf 97866601611286) (lf 8389107757) (lf 8389107757)) (lf 14832853149) (lf 3482023)) (node (node (lf 10773132750418740527108) (lf 7896134288639582126104) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1044953874766045382) (lf 8560090982201348735014) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 136904835915945) (lf 3506497)) (node (node (lf 8781505959783715618958) (lf 9371756729744811786280) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16174948559) (lf 130855172161606) (lf 16174948559) (lf 16174948559)) (lf 132506722107568) (lf 3482023))) (node (node (node (lf 43433863553039) (lf 1144013269854871604) (lf 43433863553039) (lf 43433863553039)) (node (lf 9076653868811560468630) (lf 8559964868217642598414) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 14564368537) (lf 140204578857179)) (node (node (lf 10404224882845128286218) (lf 8043537104443686584344) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 4228243487) (lf 91269800181786) (lf 4228243487) (lf 4228243487)) (lf 14967070927) (lf 3195163)) (node (node (lf 11745435815) (lf 7379454319987958022172) (lf 11745435815) (lf 11745435815)) (node (lf 1053962173398221003) (lf 135251876560946) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 9150666052579047833768) (lf 3391821)) (node (node (lf 32439284441139) (lf 7896107275837910876200) (lf 32439284441139) (lf 32439284441139)) (node (lf 1089990970954121427) (lf 9224444021117626990696) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 1675407239156768852) (lf 3195259))) (node (node (node (lf 3288473615) (lf 1117009263874179107) (lf 3288473615) (lf 3288473615)) (node (lf 16711622825) (lf 1163278) (lf 16711622825) (lf 16711622825)) (lf 138003542139083) (lf 139104597278908)) (node (node (lf 1279072875734867980) (lf 8043564126041450856472) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 1564861) (lf 135250265948186) (lf 1564861) (lf 1564861)) (lf 1810641) (lf 3162407)) (node (node (lf 128104447402149) (lf 7379454321087469649950) (lf 128104447402149) (lf 128104447402149)) (node (lf 61028197556295) (lf 137452242026566) (lf 61028197556295) (lf 61028197556295)) (lf 1639378441600843852) (lf 3424599)) (node (node (lf 64324987412517) (lf 9371783754641110941742) (lf 64324987412517) (lf 64324987412517)) (lf 16443416787) (lf 9298276040563618513108) (lf 783705504496336912))))) (node (node (node (node (node (lf 286725) (lf 711652306357305368) (lf 286725) (lf 286725)) (node (lf 103915996995749) (lf 8043681231726390607918) (lf 103915996995749) (lf 103915996995749)) (lf 48934106488855) (lf 9298276040562678857908)) (node (node (lf 936845489248256140) (lf 1117012562409111587) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 34638576115739) (lf 135249460641806) (lf 34638576115739) (lf 34638576115739)) (lf 122610245066907) (lf 14093884496544365527102)) (node (node (lf 12684861581) (lf 7379508360984463310872) (lf 12684861581) (lf 12684861581)) (node (lf 1515697) (lf 1343524) (lf 1515697) (lf 1515697)) (lf 1925349) (lf 3326247)) (node (node (lf 828759099802173604) (lf 7379472335485979164702) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 61029271330831) (lf 135253487173706) (lf 61029271330831) (lf 61029271330831)) (lf 69826572574767) (lf 3490139))) (node (node (node (lf 4899086341) (lf 954849988058832926) (lf 4899086341) (lf 4899086341)) (node (lf 30239992635415) (lf 7896107285733515526202) (lf 30239992635415) (lf 30239992635415)) (lf 122609976631495) (lf 9372063017957162926262)) (node (node (lf 1252030385236410391) (lf 7379400274593406222360) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 1126003273486450842) (lf 9076897040647423164430) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 8389369947) (lf 3219847)) (node (node (lf 999903581552459926) (lf 7527172385566955733016) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15503909063) (lf 97867675353126) (lf 15503909063) (lf 15503909063)) (lf 16040911015) (lf 3506485)) (node (node (lf 34637770711055) (lf 7600833269868454576168) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781650092566125297806) (lf 7453376416366379712562) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 9372026984762097385646) (lf 3211625))) (node (node (node (lf 112711552966797) (lf 900815587818102830) (lf 112711552966797) (lf 112711552966797)) (node (lf 135802505322675) (lf 97865930522636) (lf 135802505322675) (lf 135802505322675)) (lf 8120901719) (lf 69827377979483)) (node (node (lf 12416393367) (lf 9297870665461944008728) (lf 12416393367) (lf 12416393367)) (node (lf 16980091067) (lf 9002812831175090257942) (lf 16980091067) (lf 16980091067)) (lf 14832738461) (lf 3293449)) (node (node (lf 1026919682631073957) (lf 9371873814539030609944) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 50033081278475) (lf 127554489745446) (lf 50033081278475) (lf 50033081278475)) (lf 136904835899593) (lf 3227975)) (node (node (lf 11879702701) (lf 8043600163634562908200) (lf 11879702701) (lf 11879702701)) (node (lf 16174948553) (lf 130855440597066) (lf 16174948553) (lf 16174948553)) (lf 16846348531) (lf 3211639))) (node (node (node (lf 9961593097067841052682) (lf 963872580610580538) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 3825639449) (lf 90169483231246) (lf 3825639449) (lf 3825639449)) (lf 52232909905995) (lf 9298289549712696230074)) (node (node (lf 120407194837147) (lf 7379472332187444281368) (lf 120407194837147) (lf 120407194837147)) (node (lf 17114325179) (lf 130852219371546) (lf 17114325179) (lf 17114325179)) (lf 14967038111) (lf 3440925)) (node (node (lf 1035927981531660455) (lf 9371702679952213475356) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1679437) (lf 1900648) (lf 1679437) (lf 1679437)) (lf 876619) (lf 3457359)) (node (node (lf 102816619602099) (lf 9150512894450206359592) (lf 102816619602099) (lf 102816619602099)) (lf 1744981) (lf 139104664576181) (lf 3416479)))) (node (node (node (node (lf 106501) (lf 1143997876692082712) (lf 106501) (lf 106501)) (node (lf 16443154611) (lf 7379517383576880857140) (lf 16443154611) (lf 16443154611)) (lf 65426781003799) (lf 66528440148023)) (node (node (lf 14295474329) (lf 1135043453861691459) (lf 14295474329) (lf 14295474329)) (node (lf 94905178124558541550665754) (lf 8781451897892126474254) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 138003407855819) (lf 140204578824415)) (node (node (lf 17044242358287) (lf 7379517368183718068248) (lf 17044242358287) (lf 17044242358287)) (node (lf 680003) (lf 135250937036836) (lf 680003) (lf 680003)) (lf 1990891) (lf 3457325)) (node (node (lf 1044936280432255140) (lf 7379508364282998194206) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 131405666967755) (lf 135255903092846) (lf 131405666967755) (lf 131405666967755)) (lf 13503584176538449985582) (lf 3440993))) (node (node (node (lf 4899282969) (lf 1080950779504255006) (lf 4899282969) (lf 4899282969)) (node (lf 65425170161687) (lf 9150548940839411433544) (lf 65425170161687) (lf 65425170161687)) (lf 118211661586583) (lf 13872496543863466164312)) (node (node (lf 10671562903) (lf 6420178589958019465240) (lf 10671562903) (lf 10671562903)) (node (lf 4094124077) (lf 7305649325995941199894) (lf 4094124077) (lf 4094124077)) (lf 6241820701) (lf 3285391)) (node (node (lf 319523) (lf 8043681219631762702360) (lf 319523) (lf 319523)) (node (lf 7047028807) (lf 115459861659686) (lf 7047028807) (lf 7047028807)) (lf 66528037642313) (lf 3522871)) (node (node (lf 131403519221927) (lf 6715425583125804515368) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436465225) (lf 9224263847445717893170) (lf 5436465225) (lf 5436465225)) (lf 7584161873) (lf 3244397))) (node (node (node (lf 112161730035853) (lf 963865983540813870) (lf 112161730035853) (lf 112161730035853)) (node (lf 135802505322663) (lf 134149814779916) (lf 135802505322663) (lf 135802505322663)) (lf 5973286937) (lf 69827243499579)) (node (node (lf 1269787) (lf 6715371531134182948888) (lf 1269787) (lf 1269787)) (node (lf 12684992669) (lf 115458787917846) (lf 12684992669) (lf 12684992669)) (lf 6376087631) (lf 3162391)) (node (node (lf 1368103) (lf 9371909843336049639448) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 8781541983078813581350) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 136905372803241) (lf 3424585)) (node (node (lf 11879686313) (lf 7600896320263237877800) (lf 11879686313) (lf 11879686313)) (node (lf 50033618231379) (lf 130855977467986) (lf 50033618231379) (lf 50033618231379)) (lf 16846315699) (lf 3342711))) (node (node (node (lf 11745239183) (lf 1144016568389754938) (lf 11745239183) (lf 11745239183)) (node (lf 12416639145) (lf 9002749776382260445198) (lf 12416639145) (lf 12416639145)) (lf 67626072629275) (lf 8389615709)) (node (node (lf 119859250954395) (lf 6715398552731947221016) (lf 119859250954395) (lf 119859250954395)) (node (lf 12819226783) (lf 97866870046746) (lf 12819226783) (lf 12819226783)) (lf 778333) (lf 3490079)) (node (node (lf 3288670247) (lf 7379535384781250838556) (lf 3288670247) (lf 3288670247)) (node (lf 114912724082829) (lf 2048122) (lf 114912724082829) (lf 114912724082829)) (lf 16846282987) (lf 3277139)) (node (node (lf 1089973376620331187) (lf 9298140890235679752232) (lf 1089973376620331187) (lf 1089973376620331187)) (lf 1531274456747122770) (lf 136905641205973) (lf 3359103)))) (node (node (node (node (lf 1368207) (lf 783713199668355102) (lf 1368207) (lf 1368207)) (node (lf 12685058213) (lf 7379535399074901999670) (lf 12685058213) (lf 12685058213)) (lf 103366625961301253300994070) (lf 1684415537855774774)) (node (node (lf 14228357272) (lf 5829855753602429288464) (lf 14228357272) (lf 14228357272)) (node (lf 138001394393243) (lf 130851414065166) (lf 138001394393243) (lf 138001394393243)) (lf 9224371956933029675210) (lf 1148555360443678942)) (node (node (lf 87421577519247) (lf 7896026202248525037592) (lf 87421577519247) (lf 87421577519247)) (node (lf 1468216364308684866) (lf 115459727441956) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 16443547813) (lf 3195187)) (node (node (lf 97318390243469) (lf 7527172388865490616350) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405532717255) (lf 108863597101106) (lf 131405532717255) (lf 131405532717255)) (lf 140203907735759) (lf 3539297))) (node (node (node (lf 1812062219) (lf 1144001175226703902) (lf 1812062219) (lf 1812062219)) (node (lf 93696104730989123407757334) (lf 84671790792716) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 8191327264458147414166) (lf 136905775456473)) (node (node (lf 118209782161559) (lf 7379409281792660979736) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094074909) (lf 111060741341206) (lf 4094074909) (lf 4094074909)) (lf 14832853205) (lf 3350935)) (node (node (lf 10773132750418941878306) (lf 9371846792941266337816) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 118761216090310) (lf 135251071254566) (lf 118761216090310) (lf 118761216090310)) (lf 1621357445551554600) (lf 3408193)) (node (node (lf 1071961176731410598) (lf 7896017203845363302440) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 7583965257) (lf 111063962566726) (lf 7583965257) (lf 7583965257)) (lf 132507124957360) (lf 3285391))) (node (node (node (lf 43431850270731) (lf 1135002771931029550) (lf 43431850270731) (lf 43431850270731)) (node (lf 9076653869361651925142) (lf 135249326424076) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14564384921) (lf 139105067229371)) (node (node (lf 50029859659787) (lf 7600815246673852039192) (lf 50029859659787) (lf 50029859659787)) (node (lf 4228341815) (lf 90170288537626) (lf 4228341815) (lf 4228341815)) (lf 6376054815) (lf 3326231)) (node (node (lf 1324087979945549858) (lf 6420223628153316507676) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 129206509478091) (lf 111062620389426) (lf 129206509478091) (lf 129206509478091)) (lf 9150666052579048063144) (lf 3244363)) (node (node (lf 16174686377) (lf 7527172394363048755240) (lf 16174686377) (lf 16174686377)) (node (lf 120410953392339) (lf 134156391448686) (lf 120410953392339) (lf 120410953392339)) (lf 68727597867061) (lf 3449251))) (node (node (node (lf 927837191354318991) (lf 963883575726948419) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12416622745) (lf 91268994875406) (lf 12416622745) (lf 12416622745)) (lf 121510733439179) (lf 139105000128700)) (node (node (lf 1279072873654468620) (lf 7600842268271616311320) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 516157) (lf 115459056353306) (lf 516157) (lf 516157)) (lf 1827033) (lf 3260709)) (node (node (lf 7046766629) (lf 6641584558137745408030) (lf 7046766629) (lf 7046766629)) (node (lf 120960239378572) (lf 130855172161606) (lf 120960239378572) (lf 120960239378572)) (lf 8389533773) (lf 3424597)) (node (node (lf 1482805) (lf 7379508373079091216430) (lf 1482805) (lf 1482805)) (lf 14564368595) (lf 139104664461493) (lf 684626310546522128)))) (node (node (node (node (lf 1630375) (lf 837756396606275614) (lf 1630375) (lf 1630375)) (node (lf 1499191) (lf 9150485880549023481910) (lf 1499191) (lf 1499191)) (lf 135804250415315) (lf 9372063017957968363734)) (node (node (lf 30238650343447) (lf 7895918111459421437968) (lf 30238650343447) (lf 30238650343447)) (node (lf 138001260109979) (lf 9224281842053018107918) (lf 138001260109979) (lf 138001260109979)) (lf 9224362949183415074970) (lf 1148553160883421374)) (node (node (lf 122606218076303) (lf 9371765728147973521432) (lf 122606218076303) (lf 122606218076303)) (node (lf 13893181639) (lf 135250937036836) (lf 13893181639) (lf 13893181639)) (lf 15638257863) (lf 3326259)) (node (node (lf 96768634421388) (lf 8043681222930297585694) (lf 96768634421388) (lf 96768634421388)) (node (lf 131405532717199) (lf 130853829984306) (lf 131405532717199) (lf 131405532717199)) (lf 9372026984762366017742) (lf 3260771))) (node (node (node (lf 81000834017453136196747268) (lf 783720897659125804) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 135802102669491) (lf 9076536751577721241612) (lf 135802102669491) (lf 135802102669491)) (lf 9076798001593970114710) (lf 1121531563521802424)) (node (node (lf 963870386419859607) (lf 7895918115857467949080) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8389107741) (lf 7305712376390724501526) (lf 8389107741) (lf 8389107741)) (lf 14832804045) (lf 3514795)) (node (node (lf 99517413531813) (lf 8043708241229526974488) (lf 99517413531813) (lf 99517413531813)) (node (lf 127557846040777) (lf 9224173768856100552742) (lf 127557846040777) (lf 127557846040777)) (lf 128108608430249) (lf 3522881)) (node (node (lf 1071961176664227982) (lf 7379517376979811090472) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14027448465) (lf 134153707094086) (lf 14027448465) (lf 14027448465)) (lf 16577896691) (lf 3178869))) (node (node (node (lf 25840603750411) (lf 837769590745808950) (lf 25840603750411) (lf 25840603750411)) (node (lf 1515577) (lf 9002686725987477143566) (lf 1515577) (lf 1515577)) (lf 16711885001) (lf 140204578791643)) (node (node (lf 10404368998033204142090) (lf 9150341748868272947224) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 8523341871) (lf 91269800181786) (lf 8523341871) (lf 8523341871)) (lf 17114587355) (lf 3244315)) (node (node (lf 127005338443943) (lf 7600815248872875294748) (lf 127005338443943) (lf 127005338443943)) (node (lf 119860593524939) (lf 137450899849266) (lf 119860593524939) (lf 119860593524939)) (lf 9150666052578913616040) (lf 3457357)) (node (node (lf 11289668611578937106466) (lf 8043681228427855724584) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 119861130461395) (lf 9224471046013926146158) (lf 119861130461395) (lf 119861130461395)) (lf 1675407239156768820) (lf 3219847))) (node (node (node (lf 5435957263) (lf 1144030862041055299) (lf 5435957263) (lf 5435957263)) (node (lf 16711622809) (lf 111060204470286) (lf 16711622809) (lf 16711622809)) (lf 121510733373595) (lf 2089087)) (node (node (lf 10537361549) (lf 8855220865286147522584) (lf 10537361549) (lf 10537361549)) (node (lf 1564857) (lf 91270471270436) (lf 1564857) (lf 1564857)) (lf 1777873) (lf 3211559)) (node (node (lf 128104984289447) (lf 7527028273677414498334) (lf 128104984289447) (lf 128104984289447)) (node (lf 43435743043599) (lf 115462277578826) (lf 43435743043599) (lf 43435743043599)) (lf 1639378441600843820) (lf 3473751)) (node (node (lf 11363464596172608782372) (lf 7527172397661583638574) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 16443449557) (lf 9298276040563618513076) (lf 900799095143424016))))) (node (node (node (node (node (lf 548869) (lf 783709902542848024) (lf 548869) (lf 548869)) (node (lf 12685058227) (lf 8855337970971087274030) (lf 12685058227) (lf 12685058227)) (lf 52232641470487) (lf 2023543)) (node (node (lf 114361021636750) (lf 1144034160575987779) (lf 114361021636750) (lf 114361021636750)) (node (lf 67624193450035) (lf 137448483930126) (lf 67624193450035) (lf 67624193450035)) (lf 138003676356811) (lf 14093884494345342271550)) (node (node (lf 14832345229) (lf 7600869289869380583448) (lf 14832345229) (lf 14832345229)) (node (lf 104466222612656) (lf 108862657576996) (lf 104466222612656) (lf 104466222612656)) (lf 1990885) (lf 3375405)) (node (node (lf 1044931881915957412) (lf 6715398556030482104350) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 100949364644900102929465414) (lf 137452510462026) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 62129856700463) (lf 3318163))) (node (node (node (lf 4899151877) (lf 963857187447529502) (lf 4899151877) (lf 4899151877)) (node (lf 65424633258023) (lf 8043681238323460374586) (lf 65424633258023) (lf 65424633258023)) (lf 135804653068499) (lf 9372058511608756486326)) (node (node (lf 1252047977422454807) (lf 7600761203478323494936) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 1126004372998078618) (lf 84672461881366) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 6241869853) (lf 3227907)) (node (node (lf 999903581552459918) (lf 7600959361861928157208) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1035945575865450695) (lf 1359910) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 16577781959) (lf 3359031)) (node (node (lf 61026049777679) (lf 6641611585233067819048) (lf 61026049777679) (lf 61026049777679)) (node (lf 8781650092566125265038) (lf 8560181060790966075442) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 9372022478413690945710) (lf 3309929))) (node (node (node (lf 94568470151309) (lf 918829986596020270) (lf 94568470151309) (lf 94568470151309)) (node (lf 100617327796375) (lf 1146892) (lf 100617327796375) (lf 100617327796375)) (lf 5973401625) (lf 69827377979451)) (node (node (lf 14563877015) (lf 9371657641756916432920) (lf 14563877015) (lf 14563877015)) (node (lf 12685058221) (lf 9224173760060007530518) (lf 12685058221) (lf 12685058221)) (lf 16980353181) (lf 3178765)) (node (node (lf 125355869667493) (lf 7896161310237346398232) (lf 125355869667493) (lf 125355869667493)) (node (lf 58829174300683) (lf 135251071254566) (lf 58829174300683) (lf 58829174300683)) (lf 136904835899561) (lf 3260743)) (node (node (lf 11879702697) (lf 9150404808059149271080) (lf 11879702697) (lf 11879702697)) (node (lf 14027399313) (lf 134153975529546) (lf 14027399313) (lf 14027399313)) (lf 16577880275) (lf 3252619))) (node (node (node (lf 9961593105863934074890) (lf 981886979388497978) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 8120639541) (lf 6567779558648170446862) (lf 8120639541) (lf 8120639541)) (lf 67626072694859) (lf 9372076526007534436538)) (node (node (lf 120409073885339) (lf 7600833261072361553944) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819292335) (lf 134150754304026) (lf 12819292335) (lf 12819292335)) (lf 17114587343) (lf 3473693)) (node (node (lf 1384489) (lf 7379472334386467536924) (lf 1384489) (lf 1384489)) (node (lf 5436448843) (lf 1949806) (lf 5436448843) (lf 5436448843)) (lf 8255299691) (lf 3490127)) (node (node (lf 133602945179827) (lf 7896161319033439420456) (lf 133602945179827) (lf 133602945179827)) (lf 64327403610195) (lf 134706483601589) (lf 3441021)))) (node (node (node (node (lf 303109) (lf 927827290380328988) (lf 303109) (lf 303109)) (node (lf 12416622757) (lf 7822320306140008218676) (lf 12416622757) (lf 12416622757)) (lf 65427317907479) (lf 69826975031351)) (node (node (lf 14295670937) (lf 1144050653250650147) (lf 14295670937) (lf 14295670937)) (node (lf 11585104751533025091610) (lf 108861181181966) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 120410684874907) (lf 140204578824383)) (node (node (lf 34636696838159) (lf 7527091320773662916632) (lf 34636696838159) (lf 34636696838159)) (node (lf 1630279) (lf 137449960325156) (lf 1630279) (lf 1630279)) (lf 133056612319460) (lf 3506477)) (node (node (lf 1417261) (lf 7896026205547059920926) (lf 1417261) (lf 1417261)) (node (lf 114912858300559) (lf 137454926381166) (lf 114912858300559) (lf 114912858300559)) (lf 132507192090831) (lf 3473761))) (node (node (node (lf 1188989886728896516) (lf 1116979577059827742) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 65424633159703) (lf 78074720927756) (lf 65424633159703) (lf 65424633159703)) (lf 135804116164759) (lf 13872496543863466033208)) (node (node (lf 100615985504407) (lf 6641539518842936737816) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094124061) (lf 91269531746326) (lf 4094124061) (lf 4094124061)) (lf 8389369933) (lf 3293443)) (node (node (lf 417827) (lf 8855337958876459368472) (lf 417827) (lf 417827)) (node (lf 12101532535098593321030) (lf 127554489745446) (lf 12101532535098593321030) (lf 12101532535098593321030)) (lf 62129453998121) (lf 3359035)) (node (node (lf 131403519221903) (lf 7379508369780556333096) (lf 131403519221903) (lf 131403519221903)) (node (lf 7583965263) (lf 8560199075189475590194) (lf 7583965263) (lf 7583965263)) (lf 13577312605488242360368) (lf 3342701))) (node (node (node (lf 918828892453732493) (lf 981880382318731310) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 135802505322647) (lf 135249326424076) (lf 135802505322647) (lf 135802505322647)) (lf 14564384981) (lf 13946306041455445885018)) (node (node (lf 50029859676187) (lf 6862945483724127797272) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091053) (lf 127553416003606) (lf 16980091053) (lf 16980091053)) (lf 8523604059) (lf 3211543)) (node (node (lf 30239724216359) (lf 9298140881439586730008) (lf 30239724216359) (lf 30239724216359)) (node (lf 99740291233316286277107722) (lf 8781559997477323096102) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 132506789159081) (lf 3457353)) (node (node (lf 11879686289) (lf 7822257249148155150376) (lf 11879686289) (lf 11879686289)) (node (lf 1522263958689046594) (lf 134154512400466) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 16309182643) (lf 3375481))) (node (node (node (lf 13892722831) (lf 927851479636181059) (lf 13892722831) (lf 13892722831)) (node (lf 12416639129) (lf 9076536752677232869390) (lf 12416639129) (lf 12416639129)) (lf 104576584825608357357961290) (lf 14020088513050675216444)) (node (node (lf 119859250970779) (lf 6862972505321892069400) (lf 119859250970779) (lf 119859250970779)) (node (lf 17114325167) (lf 7305712378589747757082) (lf 17114325167) (lf 17114325167)) (lf 761945) (lf 3178789)) (node (node (lf 57727649128487) (lf 7896107269240841109532) (lf 57727649128487) (lf 57727649128487)) (node (lf 121509793849485) (lf 111063962566726) (lf 121509793849485) (lf 121509793849485)) (lf 16040943819) (lf 3293523)) (node (node (lf 133053122248883) (lf 7379535393577343860780) (lf 133053122248883) (lf 133053122248883)) (lf 1531287651155091538) (lf 136905641205941) (lf 3383707)))) (node (node (node (node (lf 1630351) (lf 783713201077731358) (lf 1630351) (lf 1630351)) (node (lf 134702859460773) (lf 7822320307239519846454) (lf 134702859460773) (lf 134702859460773)) (lf 103367511432038939215151126) (lf 140204444672215)) (node (node (lf 14228553880) (lf 6420151563962208682000) (lf 14228553880) (lf 14228553880)) (node (lf 105015911276699) (lf 134149948997646) (lf 105015911276699) (lf 105015911276699)) (lf 8191345281055680184474) (lf 1148555360443678910)) (node (node (lf 105014032031895) (lf 8043600154838469885976) (lf 105014032031895) (lf 105014032031895)) (node (lf 1468220762355195970) (lf 127554355527716) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 134155989721252) (lf 3227955)) (node (node (lf 103915460010125) (lf 7600959365160463040542) (lf 103915460010125) (lf 103915460010125)) (node (lf 113813078204559) (lf 111062620389426) (lf 113813078204559) (lf 113813078204559)) (lf 140203773485263) (lf 3162467))) (node (node (node (lf 5033287691) (lf 1144001175226966046) (lf 5033287691) (lf 5033287691)) (node (lf 93696104730988573316399126) (lf 90169349013516) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 9076798002144061571222) (lf 136905775456441)) (node (node (lf 12282224791) (lf 7526983234382605828120) (lf 12282224791) (lf 12282224791)) (node (lf 8389107765) (lf 130851950936086) (lf 8389107765) (lf 8389107765)) (lf 14832853197) (lf 3416479)) (node (node (lf 10773096719422698307588) (lf 7600977376260437671960) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 127557309112518) (lf 137450094542886) (lf 127557309112518) (lf 127557309112518)) (lf 1621361843598065704) (lf 3440961)) (node (node (lf 1071953480082833550) (lf 8043591156435308150824) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14027448525) (lf 115462009143366) (lf 14027448525) (lf 14027448525)) (lf 132507124760752) (lf 3375473))) (node (node (node (lf 25840603766799) (lf 1144009971319988270) (lf 25840603766799) (lf 25840603766799)) (node (lf 9076626847213796245654) (lf 6124994650483552600078) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14564368585) (lf 139105067163867)) (node (node (lf 50031738740763) (lf 7822176175558769311768) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341883) (lf 90170288537626) (lf 8523341883) (lf 8523341883)) (lf 8523604047) (lf 3375385)) (node (node (lf 1324087980348203042) (lf 6641584557038233780252) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 129207314784459) (lf 127555295051826) (lf 129207314784459) (lf 129207314784459)) (lf 8855486620552901755048) (lf 3260747)) (node (node (lf 16174686353) (lf 7600959370658021179432) (lf 16174686353) (lf 16174686353)) (node (lf 133605092925651) (lf 137455329034356) (lf 133605092925651) (lf 133605092925651)) (lf 66528305913909) (lf 3539321))) (node (node (node (lf 1187857) (lf 1117005965339246659) (lf 1187857) (lf 1187857)) (node (lf 16711622837) (lf 9076545759876487626766) (lf 16711622837) (lf 16711622837)) (lf 138003542139091) (lf 1139548161054572732)) (node (node (lf 1279072875734867994) (lf 7822203197156533583896) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 499769) (lf 130852219371546) (lf 499769) (lf 499769)) (lf 1827025) (lf 3309861)) (node (node (lf 97318121824421) (lf 6715371534432717832222) (lf 97318121824421) (lf 97318121824421)) (node (lf 1695823) (lf 134153707094086) (lf 1695823) (lf 1695823)) (lf 7583932461) (lf 3473749)) (node (node (lf 64325255864371) (lf 6863008546213539004462) (lf 64325255864371) (lf 64325255864371)) (lf 134705007206611) (lf 139104664330421) (lf 711647910458277904)))) (node (node (node (node (lf 108862792450190) (lf 900806791724818462) (lf 108862792450190) (lf 108862792450190)) (node (lf 31339772796951) (lf 9371846809433940754486) (lf 31339772796951) (lf 31339772796951)) (lf 119311441748119) (lf 9372063017957968363702)) (node (node (lf 47830836387863) (lf 5829873772398985314328) (lf 47830836387863) (lf 47830836387863)) (node (lf 855787295844221082) (lf 9003056021156922195982) (lf 855787295844221082) (lf 855787295844221082)) (lf 9224371956382669815962) (lf 3162371)) (node (node (lf 122608365592731) (lf 7379535382582227583000) (lf 122608365592731) (lf 122608365592731)) (node (lf 14430052551) (lf 137449960325156) (lf 14430052551) (lf 14430052551)) (lf 15638257831) (lf 3375413)) (node (node (lf 103365905588364) (lf 9150485867354883948574) (lf 103365905588364) (lf 103365905588364)) (node (lf 131406606491847) (lf 134152364916786) (lf 131406606491847) (lf 131406606491847)) (lf 9372026984762366017710) (lf 3309923))) (node (node (node (lf 95118293082253) (lf 927836086473351212) (lf 95118293082253) (lf 95118293082253)) (node (lf 135802102669479) (lf 91268860657676) (lf 135802102669479) (lf 135802102669479)) (lf 1777753) (lf 1121531562716496056)) (node (node (lf 1253401) (lf 8043492068447412797464) (lf 1253401) (lf 1253401)) (node (lf 12685107381) (lf 7453286328980669349910) (lf 12685107381) (lf 12685107381)) (lf 16980353237) (lf 3547567)) (node (node (lf 125906229469349) (lf 8855364980474223640600) (lf 125906229469349) (lf 125906229469349)) (node (lf 1663051) (lf 108862791794726) (lf 1663051) (lf 1663051)) (lf 136905372803301) (lf 3547567)) (node (node (lf 3288719405) (lf 7600878305864728363048) (lf 3288719405) (lf 3288719405)) (node (lf 14027432137) (lf 135253218738246) (lf 14027432137) (lf 14027432137)) (lf 16846332147) (lf 3277173))) (node (node (node (lf 43432789794827) (lf 1116992771199516707) (lf 43432789794827) (lf 43432789794827)) (node (lf 3825655861) (lf 9076473702282449567758) (lf 3825655861) (lf 3825655861)) (lf 14564270233) (lf 140204578660539)) (node (node (lf 10404369013426366930954) (lf 9297915701458217795608) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12819325111) (lf 1261594) (lf 12819325111) (lf 12819325111)) (lf 14967070879) (lf 3277083)) (node (node (lf 12282306727) (lf 7895963154052764991516) (lf 12282306727) (lf 12282306727)) (node (lf 128656686547147) (lf 1622086) (lf 128656686547147) (lf 128656686547147)) (lf 1925227) (lf 3359055)) (node (node (lf 1378131176279400482) (lf 9150485872852442087464) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 133055269994707) (lf 9224480053213180903534) (lf 133055269994707) (lf 133055269994707)) (lf 1675407238955171892) (lf 3244411))) (node (node (node (lf 97316511015053) (lf 1117010363385823267) (lf 97316511015053) (lf 97316511015053)) (node (lf 9150418326558640242840) (lf 127552879132686) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 138003542139035) (lf 69827243729007)) (node (node (lf 12684861595) (lf 9150368770466037219352) (lf 12684861595) (lf 12684861595)) (node (lf 1564849) (lf 6567788577942053109796) (lf 1564849) (lf 1564849)) (lf 122060556402896) (lf 3227943)) (node (node (lf 128105521160359) (lf 7822176178857304195102) (lf 128105521160359) (lf 128105521160359)) (node (lf 61028197556239) (lf 127556905664586) (lf 61028197556239) (lf 61028197556239)) (lf 1639378441197944876) (lf 3539287)) (node (node (lf 11363716799950966136868) (lf 7600959373956556062766) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 1098999269854716114) (lf 9298276040563618382004) (lf 927820693310562320))))) (node (node (node (node (node (lf 548875) (lf 927825091357073432) (lf 548875) (lf 548875)) (node (lf 12148170917) (lf 9150485876150976970798) (lf 12148170917) (lf 12148170917)) (lf 65426781003847) (lf 69827109511255)) (node (node (lf 114361021636748) (lf 1144046255204073539) (lf 114361021636748) (lf 114361021636748)) (node (lf 67623924949019) (lf 97866064740366) (lf 67623924949019) (lf 67623924949019)) (lf 122610245001371) (lf 140204578889967)) (node (node (lf 990895282651873420) (lf 7896017195049270280216) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 581699) (lf 111061680865316) (lf 581699) (lf 581699)) (lf 1925351) (lf 3391789)) (node (node (lf 1044936279962468516) (lf 6862972508620426952734) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 100949364644899552838074382) (lf 130855977467986) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 69826438094895) (lf 3375457))) (node (node (node (lf 2751668241) (lf 963857187447791646) (lf 2751668241) (lf 2751668241)) (node (lf 65424633258007) (lf 9150485882748046737466) (lf 65424633258007) (lf 65424633258007)) (lf 122609976631447) (lf 2039929)) (node (node (lf 1252047979033067543) (lf 6198817661073102192664) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1548349) (lf 84672461881366) (lf 1548349) (lf 1548349)) (lf 6241820749) (lf 3252619)) (node (node (lf 999903581552427150) (lf 7822320290746845429784) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1646665) (lf 108862791794726) (lf 1646665) (lf 1646665)) (lf 16577781927) (lf 3424567)) (node (node (lf 11142112670088899641358) (lf 6715398561528040243240) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 8781650092016033906830) (lf 9002902918560800620594) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1974385) (lf 3342697))) (node (node (node (lf 112160656195725) (lf 927837185984978990) (lf 112160656195725) (lf 112160656195725)) (node (lf 135801968418983) (lf 111060070252556) (lf 135801968418983) (lf 135801968418983)) (lf 5973385289) (lf 68727732002875)) (node (node (lf 14564139161) (lf 6420223625954293252120) (lf 14564139161) (lf 14564139161)) (node (lf 12685058205) (lf 108861718052886) (lf 12685058205) (lf 12685058205)) (lf 1826911) (lf 3211535)) (node (node (lf 125356406538405) (lf 8043744270026546003992) (lf 125356406538405) (lf 125356406538405)) (node (lf 58829979607051) (lf 137450094542886) (lf 58829979607051) (lf 58829979607051)) (lf 128108474212521) (lf 3293511)) (node (node (lf 11879702673) (lf 9371765736944066543656) (lf 11879702673) (lf 11879702673)) (node (lf 16174948497) (lf 135253487173706) (lf 16174948497) (lf 16174948497)) (lf 16577880243) (lf 3277175))) (node (node (node (lf 9961593105864873598986) (lf 1116994970222878778) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 8120639513) (lf 8560027918612425900046) (lf 8120639513) (lf 8120639513)) (lf 50033349713947) (lf 2072701)) (node (node (lf 102265185861787) (lf 7895981166252251250712) (lf 102265185861787) (lf 102265185861787)) (node (lf 12819292319) (lf 135250265948186) (lf 12819292319) (lf 12819292319)) (lf 14966972575) (lf 3490077)) (node (node (lf 2751782949) (lf 9297933718055750565916) (lf 2751782949) (lf 2751782949)) (node (lf 5167996941) (lf 1998964) (lf 5167996941) (lf 5167996941)) (lf 7449960523) (lf 3195219)) (node (node (lf 133603213615283) (lf 8043744278822639026216) (lf 133603213615283) (lf 133603213615283)) (lf 64327672045651) (lf 139104933028053) (lf 3473789)))) (node (node (node (node (lf 2483134469) (lf 1116978477548199964) (lf 2483134469) (lf 2483134469)) (node (lf 134702591025317) (lf 7896107282434980642868) (lf 134702591025317) (lf 134702591025317)) (lf 65426780905495) (lf 1684415537923153974)) (node (node (lf 14295670941) (lf 1144050653250650179) (lf 14295670941) (lf 14295670941)) (node (lf 103916399648923) (lf 115458251046926) (lf 103916399648923) (lf 103916399648923)) (lf 138003407855771) (lf 140204310388959)) (node (node (lf 52228882882575) (lf 7600878297068635340824) (lf 52228882882575) (lf 52228882882575)) (node (lf 47834058006599) (lf 8560090981101837107236) (lf 47834058006599) (lf 47834058006599)) (lf 16443580645) (lf 3359023)) (node (node (lf 3020201997) (lf 7379535385880762466334) (lf 3020201997) (lf 3020201997)) (node (lf 131405666967751) (lf 135256305746036) (lf 131405666967751) (lf 131405666967751)) (lf 132507192090799) (lf 3490145))) (node (node (node (lf 1006739467) (lf 1116979577060089886) (lf 1006739467) (lf 1006739467)) (node (lf 93694038668630720082395158) (lf 78074720927756) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 135804116066455) (lf 13872496543862660726840)) (node (node (lf 12282175639) (lf 6715326495137909162008) (lf 12282175639) (lf 12282175639)) (node (lf 8389107771) (lf 91269531746326) (lf 8389107771) (lf 8389107771)) (lf 6241755165) (lf 3318163)) (node (node (lf 1351717) (lf 9150485864056349065240) (lf 1351717) (lf 1351717)) (node (lf 128107132035271) (lf 130853024677926) (lf 128107132035271) (lf 128107132035271)) (lf 66527500509225) (lf 3350935)) (node (node (lf 131404458746023) (lf 7600869298665473605672) (lf 131404458746023) (lf 131404458746023)) (node (lf 5436448841) (lf 9076707909254282559538) (lf 5436448841) (lf 5436448841)) (lf 132507192074417) (lf 3211631))) (node (node (node (lf 1171471) (lf 1080959575597277230) (lf 1171471) (lf 1171471)) (node (lf 135801968320663) (lf 97865930522636) (lf 135801968320663) (lf 135801968320663)) (lf 14564384969) (lf 13946297033705294348346)) (node (node (lf 50031738724379) (lf 7379454317788934766616) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091037) (lf 134150485868566) (lf 16980091037) (lf 16980091037)) (lf 6376054863) (lf 3277079)) (node (node (lf 10846928735012546469922) (lf 6198817663272125448220) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 99740291233317385788735498) (lf 1458226) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 136904835670185) (lf 3162443)) (node (node (lf 16174686381) (lf 7896044225443127574568) (lf 16174686381) (lf 16174686381)) (node (lf 1522266157712302146) (lf 135254024044626) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 2007157) (lf 3408249))) (node (node (node (lf 11745353871) (lf 1117002666804314147) (lf 11745353871) (lf 11745353871)) (node (lf 16711622839) (lf 9224110705267177717774) (lf 16711622839) (lf 16711622839)) (lf 104576584825608357357961242) (lf 139105067245757)) (node (node (lf 1286173) (lf 7379481339386699038744) (lf 1286173) (lf 1286173)) (node (lf 17114325151) (lf 8781451904489196240922) (lf 17114325151) (lf 17114325151)) (lf 1585318752055656528) (lf 3195173)) (node (node (lf 3825541159) (lf 9150485866255372320796) (lf 3825541159) (lf 3825541159)) (node (lf 120960239378634) (lf 115462009143366) (lf 120960239378634) (lf 120960239378634)) (lf 16846250187) (lf 3342675)) (node (node (lf 133053390684339) (lf 7822320301741961707564) (lf 133053390684339) (lf 133053390684339)) (lf 1531287651155116117) (lf 136905641074869) (lf 3441023)))) (node (node (node (node (lf 1368215) (lf 810734798842003486) (lf 1368215) (lf 1368215)) (node (lf 16443154597) (lf 7896107283534492270646) (lf 16443154597) (lf 16443154597)) (lf 103367511432038389123694614) (lf 136905775308983)) (node (node (lf 14228553884) (lf 7600743184681767469072) (lf 14228553884) (lf 14228553884)) (node (lf 138001528610995) (lf 135249460641806) (lf 138001528610995) (lf 138001528610995)) (lf 9224371956933029675162) (lf 1148555360443547838)) (node (node (lf 122606218076311) (lf 9150404799263056248856) (lf 122606218076311) (lf 122606218076311)) (node (lf 1468220762757849154) (lf 130852890460196) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 16040927463) (lf 3277107)) (node (node (lf 846773498580074636) (lf 7822320294045380313118) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 131406606491851) (lf 115460666966066) (lf 131406606491851) (lf 131406606491851)) (lf 131407411798191) (lf 3195235))) (node (node (node (lf 5033385995) (lf 1116985074618007587) (lf 5033385995) (lf 5033385995)) (node (lf 101717107957927) (lf 90169349013516) (lf 101717107957927) (lf 101717107957927)) (lf 9076770979996205891734) (lf 136905641238713)) (node (node (lf 14429708439) (lf 7600770210677578252312) (lf 14429708439) (lf 14429708439)) (node (lf 4094009373) (lf 137449020801046) (lf 4094009373) (lf 4094009373)) (lf 16980353243) (lf 3449251)) (node (node (lf 10773132748219717271556) (lf 7822347312344609701912) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 127557845983430) (lf 97867675353126) (lf 127557845983430) (lf 127557845983430)) (lf 132506789404873) (lf 3473729)) (node (node (lf 1071961176731410574) (lf 9150395800859894513704) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14027448521) (lf 127556637229126) (lf 14027448521) (lf 14027448521)) (lf 1085498367650955440) (lf 3457393))) (node (node (node (lf 43432789811215) (lf 1116991671687872547) (lf 43432789811215) (lf 43432789811215)) (node (lf 9076653869361651826838) (lf 82472901722126) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16711885013) (lf 139105067032763)) (node (node (lf 50031738707979) (lf 7895963151853741735960) (lf 50031738707979) (lf 50031738707979)) (node (lf 8523341879) (lf 9076536759274302636058) (lf 8523341879) (lf 8523341879)) (lf 14967070935) (lf 3490073)) (node (node (lf 100617059377319) (lf 6715371533333206204444) (lf 100617059377319) (lf 100617059377319)) (node (lf 129207314800843) (lf 130853829984306) (lf 129207314800843) (lf 129207314800843)) (lf 9150634525732254580904) (lf 3342667)) (node (node (lf 1466419) (lf 7822320299542938452008) (lf 1466419) (lf 1466419)) (node (lf 133605361361107) (lf 137455463252086) (lf 133605361361107) (lf 133605361361107)) (lf 68727329169461) (lf 3187075))) (node (node (node (lf 1140973581) (lf 1144027563506122819) (lf 1140973581) (lf 1140973581)) (node (lf 12416524441) (lf 97866064740366) (lf 12416524441) (lf 12416524441)) (lf 121510733439131) (lf 139104999932092)) (node (node (lf 10478164998020038606860) (lf 7895990173451506008088) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1441185969646010416) (lf 134150754304026) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 1810649) (lf 3326245)) (node (node (lf 101716168335525) (lf 6862945487022662680606) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535523106831) (lf 135253218738246) (lf 44535523106831) (lf 44535523106831)) (lf 8389238829) (lf 3359063)) (node (node (lf 64325524299827) (lf 7896044228741662457902) (lf 64325524299827) (lf 64325524299827)) (lf 14832804051) (lf 134705544077493) (lf 756683904920084496)))) (node (node (node (node (lf 1677860869) (lf 900806791725080606) (lf 1677860869) (lf 1677860869)) (node (lf 31339772698647) (lf 9371873831031705026614) (lf 31339772698647) (lf 31339772698647)) (lf 135804250415303) (lf 9372063017957968232630)) (node (node (lf 47832447000599) (lf 6198808653873847435288) (lf 47832447000599) (lf 47832447000599)) (node (lf 1126004373065261234) (lf 9076842997451894620174) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 1810525) (lf 3187075)) (node (node (lf 855771350710796430) (lf 7600896311467144855576) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 127008023109831) (lf 9224443983734231646244) (lf 127008023109831) (lf 127008023109831)) (lf 16577847527) (lf 3391797)) (node (node (lf 103365704188044) (lf 9298059819944828796958) (lf 103365704188044) (lf 103365704188044)) (node (lf 8191291231262545068174) (lf 135251876560946) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 8855513644349823500462) (lf 3342691))) (node (node (node (lf 112710479126669) (lf 1144008871808360492) (lf 112710479126669) (lf 112710479126669)) (node (lf 105015642841255) (lf 91268860657676) (lf 105015642841255) (lf 105015642841255)) (lf 5973401685) (lf 1121530463204868280)) (node (node (lf 3825410071) (lf 8855148807692109463576) (lf 3825410071) (lf 3825410071)) (node (lf 12685107373) (lf 7748434234160559046678) (lf 12685107373) (lf 12685107373)) (lf 14832803997) (lf 3383707)) (node (node (lf 125906229502117) (lf 9150512885654113337368) (lf 125906229502117) (lf 125906229502117)) (node (lf 43435877294091) (lf 111061815083046) (lf 43435877294091) (lf 43435877294091)) (lf 132506789388489) (lf 3162439)) (node (node (lf 7583703087) (lf 7822239234749645635624) (lf 7583703087) (lf 7583703087)) (node (lf 16174948557) (lf 137452242026566) (lf 16174948557) (lf 16174948557)) (lf 16443662547) (lf 3309941))) (node (node (node (lf 43433863536651) (lf 1135007169977540662) (lf 43433863536651) (lf 43433863536651)) (node (lf 3825655849) (lf 84671925010446) (lf 3825655849) (lf 3825655849)) (lf 16711884953) (lf 9372081034555501134042)) (node (node (lf 10404369013426501148682) (lf 9371702677753190219800) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12819325103) (lf 108861986488346) (lf 12819325103) (lf 12819325103)) (lf 14967038159) (lf 3375389)) (node (node (lf 15503532199) (lf 9150341751067296202780) (lf 15503532199) (lf 15503532199)) (node (lf 128657491853515) (lf 1654858) (lf 128657491853515) (lf 128657491853515)) (lf 909419) (lf 3408207)) (node (node (lf 1378133375302656034) (lf 9298059825442386935848) (lf 1378133375302656034) (lf 1378133375302656034)) (lf 133055538430163) (lf 136905641320629) (lf 3277179))) (node (node (node (lf 114908697059469) (lf 1135024762163740739) (lf 114908697059469) (lf 114908697059469)) (node (lf 1531963) (lf 130851414065166) (lf 1531963) (lf 1531963)) (lf 122610245066955) (lf 69827243728991)) (node (node (lf 14832345243) (lf 9371729699350954491928) (lf 14832345243) (lf 14832345243)) (node (lf 1548473) (lf 91270471270436) (lf 1548473) (lf 1548473)) (lf 194620672196642) (lf 3260711)) (node (node (lf 128104984289445) (lf 7895963155152276619294) (lf 128104984289445) (lf 128104984289445)) (node (lf 52232104501263) (lf 130855440597066) (lf 52232104501263) (lf 52232104501263)) (lf 1957999) (lf 3359067)) (node (node (lf 101716973740197) (lf 7822320302841473335342) (lf 101716973740197) (lf 101716973740197)) (lf 1761367) (lf 9150688575524852891828) (lf 1116971880478433296))))))
set_option maxRecDepth 524288 in
private def p21948 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2fcc10b813b060a0b443d4869f05111ea626086788d3f02644f5869f188a087461f89748d3f23743ae89de85130ab4005800500020a242b1872d069a1afc3a786df0d3e03e43d484b10af93106346859c987f13740904c3d987a2d7a61cc2e7187130f603a80ef008e013c01080230132032c085814f06da0dac592801b187a0bec1068c1702ee047c048851112f2031c19c4c3d829e13ac0278021003e008c04c80cb021603bc0ca8b25187a064c5f98217027604fc5b583050cf215bc330850d05de147419a897893d727ac4e1821d188930a661e8c2905f6083408f809104ee25da61ec29d0dfa0bec5f9813b187325e43ae88a698532fcc09d88cd0eba272260bc20d02ee051a5f9c091043e025a521c9890eba22aa3ecc20703dd1dde29181628ebb117406444eb829e03bc04c800d09d51bf6170811e89d72c945b58b030b96081c0f68097012208dc10f42298a4e149400e414f8216007c010800b029e08a42758a428df7305c37d46cf8ea61da2275c00309d508a60a78021003e042c20880ef0132002c00682288d9714142e38a3b040e025c04881470d5711641e7c277019108a6526822914690d2628f850c8453171c10381ed012e024411d821f88b203220a7c021003e042c208802300f201d402786cb029e06940d1805904520f3c1a4800b000a00042b484af069e0ab43a887550d461aac36687df014a028c10f8c39188a1afc32687eb080b1344342434983ae007c0778075000a0004367834906c6011a200c405080213ba367c0010ea21d5435186ab0d9a1b7437e43cf88c2119c2358021003e104401183cf0fb21d1435586cf014a028c1ff821b16d62d945b485cb0d4f1a1c28f8624879f2dac5b48b5d16c2172c1c1c42907c108a60d081d701de032c00686a7045219040228047031a0f3c3ec83830eee2d741aa83510eba2d945b48b030b4a171c0ca82070d220a840f743cf80021d043a286a30d561b6436780df01460ab41e74383808a2d741c1877797062c1c2e38195040e07bc0f68243054108a60eb80ef0eee1f64114804716ba1d745af835506a22dac5b28b690d0e16923ecc00506251dde00087410e8a1a8c35586d90d9e1bf606f80a3055a0a2461c86f98fda1cb2208c003045a1042353c46102960264353830d00391a9e5ae8b5f07072d941c184ed8ada0d82114cb5d16be08a437c44038ad614321c1cb5f04530e4c5b2414f8216007c010807b0006000411484a5029e054437e86ff0d4e1aac36486cf00ce029426583410805053e0108003029e1ea434f8382829f13b415d810b029d1d7629085251715053e006800b00f2008400f814f187a03bc03a8c3e8df30d842b78b6a89db08a4252800b00f2008400f810b029e03e43ae86e087071be40a8422980f2008400f810b029e1b2c001800104520e0c03386c90d4e1bf40a842298452075c001800102a21bec35186d901be0ab461c86bf0e5a158414443838042042c001800107060ab462043838042042c36580030002310400580790042007c0a78c390d7e1fac3bb872d043e08a4622822d03ae001400182890fb20e0c1c081510df61bfc35186ab0ece1b3c05282f70e661ad437080f909da12ac61447d9829e08a41168003188e19345f987d8988f13543424c419882037a61cc7311871311625882f701f21ccc3f186e0988716b417b87b70f721cda61ec2b703221c1c3aec6b50e6630e2365c10b003e00840018b4f09d7088c20844af800a000406f86dd0d561d541a7441181461b3c35586ff02a50f3e005822d18721cc439986bf0d6a1cb43bb87eb0dc203e427584ed094a12ac25784b10d0a0014000875d06260f3c14480df0db230f436d43cf8ac20f3c20886ca879f00141e7864d18771da43afc7c50fb91d76000873f0e821a7c35187a90db2037c61d8288880715842af8403070a1d743af86bf0d6a1e1c3c084ef080211b2201c409080611b4277877f0fda1e1a61fcc3f008d31065f986d8987f0d8c2be4c3d8d461a9c366876918520292365c57d014a1ea43eb86ca987715842be4c39843e08a417b4c378a26143261ac5c70a1930ce3f687769863171c3104b2183d207c42e385cb040e2c82617c7d70f5130b610b81489857303c0a847978f2e13fa614c3cf0821309e38f86b50e660bda0a7c003029e028c612c6ff18471ecc36747478f0a1d1a352c6a500111abe00486ad8d5e1ab2359c6b30e0530863818317183f1acc3a44c1b8616306a363c7db0d8d3056183837b182930763a387850e01306e18b83d118331d0460bc7db0ecd30562b18bf08ea71f143a9469d8d3a0022600c12b18011bde35986f698270c2c1e74bed80122fb409c4c09825630223b6c7850ed91e6e27f83cf0f3630463d9876a981f13fc37d87db0f2d303618583d103c2302e3b687850e3130260d28154980f1f6c3894c05825608945fcc4ff17f207820edc12b0446076a601cbe50e25076e0ed87130d461bec0a94c01844a07825ffc79b09fd1bb63eb86ec97fb2fec5fc84fe97f707e40ef46c58fae1b125fcc79b0e2f1ecc38b4bf78f8a1a925f8cbf1069d2fd65f8834c97e71a8c37d815097e32fa43a94bef97d61d425f6c6ed0fae1a725f5c7db0e812fa635387998f3213fa5f3c50b08560f825f2c7db0df52f8e095815497c3149c30e4bdf825a076a0eec12d03b9) (ReplayFast.packedGroup 6 0x1e3c46282f10436028c36686a30db2036c26683cb1176113c21fc4df09f90f2e21f83cb09de0fac3b8c7890fc61dc23c7c2d105d231aa39cc2d1000222c406c82dd05c61b6445788c50d46097436682f7014a1ce421f84d10d771aec3c784ee8eb30b7c63688b0895f129c62b82d108220034005807b00f2008400f80230196042c026840d0132000415488b101b20b7417182df0db222bc4628a430d46016436680a5087e134430684ef0f0e1e2435f86b50fd61d64342868106d2159423584ae98d3315c085801f001a002c03d80790042008c065804d081a104444e88b3114e026402784bf08aa31a413f8c6d1486016445b83b718be13f40ae84e505e131b616882e518d725444574c69801a002c03d80790042007c01180cb0216013420684111166115462b809911620b7c5218059116e319e1db8c6586360cca62bc10b003e0034005807b00f2008401180cb009a1034208889d18ae0b1c45988a70132013c18281c51486016445b8c63876e0c6c62f817b06693186279839e98bf0c6c00e4c578216007c006800b00f601e40108023019601342068411115a22cc453889d18ae0b2c16781031152230c2bb88b5077a317c51b833b0a8e052262fc43d089e116c22a88bb118222e413285d50952065a62bc079003e042c026800d001601ec01080230196103420888ad113a22cc4538099060a072c0e981c5115222fc5218059116e309e62b8c27020e130c26288b50aee230a613c105184d315e158800b001a000426384d909ca137c45e88c511760b6c2c18c5301461b3435186d901b2192c0c8868318721c12629c25d0c1a314617b8685189f1cc461cc7ed0fd5309e1db84fd17af115404a499f8db2264e3ed86cc88230034005807b00f2008400f80230196042c026840d0132013c08f812105ce0bac1778c3905a213cc27a84e309ce228445289510e12260c20888c700b2234a4c1c8ef00b22492208c2fd003e0034208818b0a76153c3118b0b12ef182430689488823007c0108207042e30f419d853b02f2188c592841104462e7a4a8c2a904ba076462748a591fe01644a148a191d60164487470991d2016448244eb91420164452440d8132013c064843d09e613dc22c845d08be114c09089791332265c4ce89510112262c2ea8265029e065c25384a91326267c1678305020e0b44021898305620a2661381fc832f0fbc3b886b50f121f3c277840d0c59053e0e58983056207f439086b70e120642026c10b0196026400f802100f2013c006804d0c82053c12d82fb05fe047c0cb88a704e209ac45688af09d60a844f5419785fe0bec13b8c53054225da0a7c04d029e042c04c8023003e008403d800b001a0a240cb88a717ae22cc005800d18a1311e06f87690db71f1436d4bd7803e0264144810b00460034005807500f600840268197114e311c58180ef163304ec022462b850e2d3a0cbc64101de0264064843d09ee116422e845f08a62f5c04b89791332265c4ce82f905fa12ac0cb818b0a522c642e783ef0ee21ad43c487cf09de10343154b198cea2c642e8899e832f265c32082170cea267c2e88b66809b042c0658099003e0084027800b001a01340cb82fb023e03bc62b830305fe09cc13b819d028228da62cc8bf078628d62a685b8832f0034005807b0042007c011814f009a02641448a350216065c45388b318a303bc0498a3708aa28fc0bc801b066d311e07780908bcb0a5c11f85cb03e1065e0778099019210f422c845d08a6025c4bc8999132e12ac0cb8983056e17920cbc2fd05f2065a51ac10b146930f62a7863e946b03bc5eb88a7012230f41098a34987b28f418281751469065e09d819697af03bc04c80c9188e10f422c845d08a6260c4cc8997056e12ac2f2c0f90dc21b8c35a86b70f121dcc20083ea89d70acc62843d58b861432144c0cb009e30f408f404d89d6042c0658099003e008403c804f001a013412d82fb05fe047c14e89eb055a314c453827104d622b462888ae809b0a24275814f01de042c06580990046007c0108075009e00341ea82f917ae30f445388b3012602442f2845518ba086402683bd09760cec1fe81790b922d1a61ec0cb1872033c61e4bd781de0324279845908ba048404b8979008a04ec62e85bd16390f5607780cb0132047c62c88a71166024c04885e508aa317402684bb077a0ff419d85c50b920f542a7825317ae22ec460860b115d317609d8c5b858a086262cc0ef188e0112144c4eb01de042c0658099003e008403c804f001a0a2417d82ff023e0a744f58c5318af229c62ac2710121314e156825b04e609dc136897312ea31460ec82d3189f309c0fd4c498a3a1432144c28901de042c04c8023003e008403a80450196013c6248c4d85f2312e17e81989893047c6238091114e0b140e58198988f032422c845d012e25e4622c2c503960c12144c0ef00ea0a240224c3d809e048417584f309ba139c06488f900b224ea61cc04f02420b8417584f309ce0324614c91f00b223b24f5c97704ee22c234fc6e705ee1aec39c4289987a0cf40c9819501de042c06580990046007c0108075009e011c34f8bf3051204ec61c83048d3f0bec106811f0122025c13b84bb12f20ef41b7428980ea03bc0238363009e008400f80230132032c08584eb032a30a406782ad187a064c0c680790016)) (q (ReplayFast.packedGroup 6 0x188c22a80928c470edc27e80eb0966024a275c8a1130630a427582ad01e21b8435a873305ee09842f3854f0316116c10b8c3c8bcf24fc02c88fc83cb000c04c8023003e008403c807b009e002c006811f024e13c427984f509ba138c27384e90bce038435181e511b2235c1e5808f11a9079616383050132013c0e289830c461c2c38281e50d9a1c3e114861a8e17153c19d4623838a30a445282c711421a7c4bb870701f61c2c30fc61f0a12188a385ca511476088c0ba8a408e0f07c459085c10b96192c322867512991a8e35188c911a6233402c853b118e232c0b0825104ae1b962e381ee814b1b9405246a38d4607143848c290a762284372870582ba0942372c1ef0b8e1b360ae82568d4703f418245e78132013c09384e909c6137427884c70006013400f802100f6002c17985e7113e237c46c88d7094a0f2c07988d50dbe1b8435f86b50efe1e242778401088611bc46d86410c96190c2f788cd11ba0af433a45e7801a002c03c801f0132013400182f30bce013c08f812709ba03aa34fc54f187a0ce431e85df0ca7149431245e7809e049c27382bd060a072c0e284eb0bce0adc07886e50d721c2c0c845e791c20164472454d8d7a1e4a179c00301210ae62f38674814b055c12840a39216240c29d891c8007042402680990046008403c807b009e002c00680a504b60bec181827304ee09b413d811f024e131c27984f509ba138c27384e90006038404580a3057214ec4e189c1079626fa15cc9cf13a20f2c4e640a3936a26c41e589b2800700840268023003e01e400580eb04fe028c4d689590566000c07840a384fe013400f802100f201ec027800b001a0ae4179800301e2258c4ae895512ae0b5c629857f036d000e00680030dc21b8c35a86b70e661c8417b854d03f6088405181e1180e1b322a6c9b905ae26aa179c2f30a9a258c4ae895712be182422181b1036e006c2bf83390d0a14a43f7862f0d6e1f422a6c2b3136a26dc4d984a50886132607983eb89de1b843f1878885730ae41f582b301e21b8437186b50d6e1ccc39082f703f608844e382db134d0fae4ad805912a50ae64d28059135d029604c80c9087a13cc27b845908ba117c2298121024e0b4417082e705de0ae4071808907d612bc26484a1014a283c4a88a16899328444a88a18895f28344a88a1487d728845118a250797128405242b985a20ae44e489dd13762564156826105eb1a7c07842b9812e0bf416882b912d225b44b7896b0c16098417a813b12ca0aac17b81910e661f8c38342f58306062c28e862316350ae617e82d1057203c437086e30dca1ad435b86b90e661e243b9870b05ea04ec1e584ab07d6064420089f0879706444f742f58306062c28e862300362c4458d840f05ee28ac1308a1685730bf417c82f5055a0aec15b8a211446289c51489ed0956065c09d85cf030608642f286748353127c25c84bf117a22e4052c4c90795013603d80790042007c085804d0352013c04c80cb05f6047c15c88a704f22304000800d04e222b413588af0a76036436c86a30d9a029422189eb113a0bfc12d84af0456173c2ea85d31172230c25f86750ca607b414e453b85a62542257c07b00f2008400f8023021601340d4804f0132032c17d811f0572229c13c88c104e222b4459889d05fe096c00082b1055222a406c83ed0db222d435186cd014a110c20888b90baa129c0cb441186060bec027845506d222ac02c88b7076e0c6c62f817d06710da60ac81b085730bfc12d80cb001a0004139827704da09ec4a7897512e62604045897d0baa112411582b1055225c406c83ed0db225ec35184a70d9a065c052422b83fa1c7c35a87330f9e0bdc115862c83530da462b82fd0216007c006800b00f601e401080230196013420684111166229c25788a9035222d42ba8c588353042c00f800d001601ec03c80210046032c026840d082222744538c5705fa0da425788a9011e22e416888b30132013c1de82b90a7622dc18d8c5f0296057c0ae81591486153413f82f10322139438283a50d7e15fc38781a88a9b000445880d905c61b6446286a30d9a02942688739077a0e7c1d28353066a15342ce453b85fa0b44459805914860b941768159115e23140c485290a9a153c45f88c10b02098462142b9801a002c03d80790042007c01180cb021601342068411113a0da462b82f90986229c17e84af1152023c45c88b30132013c00082ab057222c406c88c305ba0b8c16f86d9115e231452186a300b21b3445b80a518be0ffc30684d102be14ec39cc4d9117a12841e5453b877a13f422d86230f52085c58d44af821622cc04c804f0276060c0c5853b0a8e006c0ac8b111486016445b83b7066613cc227839f074a22ec2b68409081e143458985c516350fb62618043020d0da6006800b00f601e4010801f0046032c085804d081a1044459809918ae22b43ac8a4300b222dc1db82fd05f222744538369115228d461388be86d3315c17c810b003e0034005807b00f2008401180cb009a1034208889d18d222e43c78107093e12e426184c5117a22d446184af0bae1ce4324866d0fca1f9c35b86b90ee61d6c1f6846706d11e3e085801f08220034005807b00f2008401180cb009a103463488b91166026462b87591486016445b83b7113a00040828043116a129c257873904fe) (q (ReplayFast.packedGroup 6 0xbd224ac1c507db055c0d842f58a7622c4154c2c10609062e2a78c3d060a062c28982cb029103c604c84a501e2290a110c6810cda1fac3f687e081e32f5c07841a987da22d2078c8ad01e223041db82891176088415481a909f90aa613284c709b2139445e88c50c0e0b6c17a840d11620796154864b03c91036160837185ba0c1217ac2db04ca072c0e988a9117e0ac42c18c5085130edc18c8332844322b407888c104ca0edc45d8443044222e42ea81970796127c31188bc8443230445788bb0c160edc25f84fd09ca076e30f80ff855a2be2078c3b708b61c2a052c09901921d74044808b087a13cc27b84fb08be114c0788055021a03fc0e28229014a076c110825d04ca286a052c2e5014908860ed8221043908a616085748443254425782a914361754144421d9426028451141db9416028450740ff81fe27fc50089f3140e175413281970796129c50189fb06a2053c07d8370829f076c24a40f181320324229845f011602243ae80ef1332265c206898b133a175407e8265029e0f2c182899b05a203944c782a90511038e001804d0046007c01080790016038c12d80f1043a233c4bc895904e6043426489ac843b096c1388277120622cc2f388a281e3038c18182fb04b6000c0268099003e008403c804f0016003410e80f1114e227c02a810d00ae231c46982f5056623241348275119606dc050859911ae113c26f8319045210e2078c25b08ba09cc13680f1021a015c63382208d9b14440a346cb85fe0bec14e82a10c5b172c0f64221935e13244ad40f1929e25cc4ba82b301e21b8437186b50d6e1ccc39082f7044207ea2f3c10d09930acc17a44ab80b2015c455421d81c609dc62a40e38006013404c8023003e008403d800b01c60874467897912b20324087843d08b2275c25584c8843b038c0018099003e00843ae88a700ae0874469457585be0c12145c1c30339087604c875d0bcd038e0018023003e013c071828b043a22cc02a88ef038a039c1b4c2df06d1087610e828b01c6000c04c8023003e15d2311c4d909f915d604980e705be15d4252c4a50571087610e828b01c6000c011801f0c4618b4073469f89ae13f2316c1c5057a0c12311c099094a0ae42f3c0930aeb0edc22a8c6489d713641db84b506a213f41d1839f066206bc0c444a580b2015c521446f877a0c6c26c840186a20e7a179c2df05ca028a15cc8b700aa23ca145c04d15b908760718090830716a42c4411d8142243a079c8af00aa23aa071c003009a02640118075009e002c00680c909e613ec22c845d08be114c07980e305fa047404b821d01d2039c14a82dd0306187c5278a53044e286c50b86071439060e022804702760d440c1801b073d087607f82df01cd076e1ed83dd0b92126208ecad5013201d410e40e38132032422c8003009a008403a800b01c6025c6228045023a039c13f800b001a28dc0f9800b02ea081c52781db147d04760648459012e047418240e38192116403a80e281e7026403a80f305c6039c56a821d97e62c6451940f3819211640798097188a01140648459012e114c22f84f301d2039c32e82bd0d2e1a64302851f043a18840f1829e843b1b2c14f411d857a039a07fc0ff00b2015c4c440ff932a01544fe40f381921164071c097188a01145194003809a026400f802100f201ec027800b001a000c071825b05f6047c09384c709ba138c27384e901e6038407f88df11b2235c46682d50c960474137826911b6232430382a903cb1a040afcc4f05ed047646b83cb11aa232c29d808f119103fe18182fb009e09c413583690e12228429d8c2881e7026402782fb024e13a427184dd09e2131c17f8c55113e237c46c88d7094a0f2c07988d50dbe1b8435f86b50efe1e242778401088611bc46d86410c860ae446e40e380060264011801f0042013c0f282e705d6038c46788c700b2234c27383b706360e943bb801c81c708740f282ef05d60b9c17082fd05f20b4400180990046007c03c807b009e003408e84e70242038c0af8933123a23bc48580a31256192c26680ff051613f421e82f3125e182413087070d021fac35f87310f9a0bdc31682ab0b9e317447142f388ae114449383cb12510a2e26683b9076a24b449185830d061fac35f87b50b5a15d429488e30276062a0afc3b706360e7c1d2856d18be057c51a859c823b079417782eb05ce0b84001804d0046007c03c800d1142260c4528c290a761c2414584f309ea138c08e869f12ee187c57c428b803e000c0f282eb001a01e41708c2905ce228417788a50a761c24011898305fa087404c804f00160484071828b089e116c4bb861f05590a2e45288a1009e0a2c2f382290c120ab2114c61f045218742e2831d08650ab607d8a528517153c61e81890c7a17bc2ef85270c4a0c741ef8432843b079417782eb05ce0b841688003009a008c00f802100f2002c17988cf113e237c46688cb118e0ab402c80f111a61b7c37084e7076e1afc35a872d0e660bdc130821d11b60a2c22d864b0c8a13f446c84b711b90bce0f282ef05ce0b8417c82d10006013404c8023003e01e4027800b05e61b3427584e70c460482275c2eb05ce0b8417e82d109d51b364518933123a242c15680f10dbe1b8435f86b50e5a1ccc17b8261043a24bc14586410c96191449589310bd21a8e25b86748c47) (ReplayFast.packedGroup 6 0x264027826b014603fc086810f00ae0294485811d1249029613c826b04e2096c04c80a501e6062c0d482211226241c4a484490baa08ac15888e706060bfc17d81b102ee06620d4c44f0671062e135827106062414487853b06d2247a079c3ff014208844878901122e11242ea8197094e0ab4237890c814b09e41358271013212fc22a818b01e60edc19c84fd1226241c4a484e50c3e252c29d8609014a2482079c0f31271062e22a84bf04f209ac138809907fe02844878901122e0edc26484fd122a139430f891b0c0e079448480a5814a03ec51d831b02ee007207fc04f04d609c418188ad115e14ec1b489ea81e70c7407f40a584d609c436540a384d6022425580f30572028c02a80a111de23dc22782888147022425582b904d603cc13c827105fe096c04c88b3115a230429d89eb082222e422485d504560ac445480a3089e22ec1e58197117a129c07281a881470edc14484c9045222ea044c30305fe096c139827704da09ec051810f00ae02944d689bb13ba14ec4e4808b13ae11242ea822b056202244d040a584f609b413b827304b6117404580a5076e13240c58289136627a44f289e70892175425081fc831702844e189ab137e271425084490baa065a052c30305fe096c4f189af137a278422485d50a7608ac4e582b10112268a051c27b04da09dc139830305fe096c4b98975130214ec04589eb12fa11242ea822b056225c4044c6cb01f60672026c0e300060134011801f004201ec027800b001a028c04488a7119e015402b88c711a6029404c808f01e2113c0a7c8d70142232c0b08c5e814b232446783b7014a2354078843d09ee113c22d88d711b60f2c13285d511b2065c25388d106a20dba078c8d5076e132414488d90796235a052c8cf08aa233c1db84bf09fa137c46b80a111960b9405283050386050456a80fb146d0296165814101fa2b52044c099009e03243ae8089011610f427984f709f6117c2298979135a275c4ee89d900aa015c2ea826501420f2c4d489d5032e26ec4ed84a9094e0b944ef89d3059e0d4418283a3029e070c2cc81ab01f6050412b82511472170438740a381c6000c04c8023003e008403c807b009e002c00680a501e222cc02a805711de24940e280a3058e0c14172890b023b0284494832101ff056400e40a3838a0bcc18282f3038a0b041f680a281e30034005807b00f2008400f80230006038c052804d013203c4163818b023a113c22d81db038a0c1417682e50c3e0aa4489894b12ee03fa154c2ed05ca187c050891b122e181c07f41db80aa026402784a511ee028415480f2823b015c087810d009e04740ed4221922202844a2411d838a0b1c04c830505da0b7c1728221023a0ce44a1891f121e24fc3048261011e24dc22482f5127612e426b84fd077a0f0c49a893d094e13bc3c3849f0f15047616381c5060a0bb404c82df05ca088408e83b70992023c15689131292252c4908945128e11244bb82f4855b028448883cb122908862a78c3d0bde0ab431e85cf0bd20ce430289411286247c110893683b7015404c84a5051223dc04781db11e907f6277877107dd076e1db84c9079623e20c5c2c7009e062c0e28443115e07f4227845b060a22ec46082ed0c16076a0fec2af116e0ce40fe88ba855f110c45781c5058e0c1416882ed05be231445884d5095e0abc4608609011e22e4224849505ea22f425c869e85eb128432584ef05ea1a02157c54f187a17bc31e85cf0bd222e430288c304430abc32284a9044112be16381c5060a0bb44628443115e22ec30682ad03b5125626a83bd078622d445f84a70b0213bc34282f598721e1a156c1c50a9e30f42ef863d0312056c312418b80ea013c252818b09e613dc227845b08aa22ec45c83cb117a125415488c1117622bc30582ad05e912561638c6306090bd630f82f101ca2be2156c3b705ea0c6c156869107490bd61db82c7020e053c1a8831b00920e9409d869115ad062e1db8289031622ea154c31b02ba0072114c3cb117907f61db818b899222f41e5808f117103c6006800b00f601e4010801f0046000c07180a5009e03c4086810f00ae0bd40c5843d089e116c22a8495023a110c0e281fd122625244a2825d0baa14ec1158921054e15d20fec1c50142245c488826503fa17541e58305032e245425384eb1219047649c84430239062e0e28099095e0aa41db818b0672110c2a389130a7608a449045478142245c0fe830505da0b7c48d89090c0e079448a84c98972188a0fec265054e0b3c17b89190e66174c35a871f03f90aa60e28443121e132429d82a9123d132616f8951123d12be04c89050672125648380a11202110e172849486730edc26f8319086610e419c83a50b8a14642a385970a19062e1db81c50a9e30f40c582890c7a0ce42dd82ed05ca194a17ac0550132013c25288e905ea10f4227845b08aa23dc47e88f504ca17541e5819711f2129c23788f085eb0edc02a810f021a0bd447e828911ee028407984af088613f2257c4b9097e23e41e588f48887110c13284d909ca23e447f860703ca23b420681cb03a6238447d82b105ee1cc439a849f8d7e1adc3f587d10d0a16a431741e584ca079217ac3b70e1503c6006800b00f601e4010801f0046000c07180a5009a013c45680f1038a1d6424a88af01c6000c00f8079001a)))) (q (q (ReplayFast.packedGroup 6 0xf7a46fc04b008e073404248dd89ee04141fb88db812e024c13980c8854b15b41b6835c85470a8c17c82a491b3102c08582271319235601786ae8f7f1774609876d0f7d234e0b2814691a30e541b047e98b9a0f823b9c7970ca61dca119c48f01d103d63f4823301e90fbe09583ee919f05c40a848cd84460772464c6c700c9231e2338c12918b00dc1a748c397fe230638b81dc917f1bb409c48bd933e02a245dc12b181e3022224c67d089122e6246835e916b0fe41ee4703844e1c0a3c4c7890af912be11284ae916705a40a847a78d661e9a458c30917e922be10d81f303d91eae0b287aa8e6b1cd418b48ad8dee04e2455c747062506e600a801b037119462758650915306940a848a580661aba451c46507a122860958798913f032404a489d86a2124a3f6c223093d1bbe3778be502a51fae24a81528fcf041c16380948fcb12cc24c47e38b961f623f0c2cb03391f7e00d81b48fbb115422683248fb7172424783de8faf100418947d3864e15523e8c6270c211f3e27a84348f9b101c18b45a18b4207723e3c40b07991f1611281528f8708b40a947bd891e1e1a3ddc2c503860c123dcc6650cc212dc3c847b78ad606bc62047b5844a07723d9c3bf0b711ec618483a28e63172c10187308f5f073c2da47ab83e6051a3d4c2250f03054c0b287808f4714ec37f47818f02051a3adc40b0eb51a0e203831482bf057c34147a1841207b2107c181041e062a3cfc3e308c2304a19cc3c106711e761ff83168f2b1c5c0d447938cca197c16186788f230b2433c425984de18ea12ac25905f609523c7c17102a51e361fb83de890311d424084fc8f17198c33c82f90d351e26617811c8f0f17241f0470780fa011214cc0fb0bce024c04b829305321c1a3c2c37b0f071d1c18b478183e607723bfc3bf0b691de61dc85b48eef1d1c18a47738b5214ca080c0e9020213f23b8c5bd0ed7143c2864765844e1cea3b1c3e318251d6e11680a8826b059c09a475986f20c5a3a6c00d0d5d1d2e03480ab024d1d161168be28e87264c05446bf97de0d3a277c6bf09dd1d06228863a8e7b11841e8473b83f2077239cc167074514be308852f02a51cde19583148e6b30641e647338e320772398c29103dd1c9e14987268e5f16f42b586650cc61a3433783048e5b083c0bb818a8e570f04042472785320c12392c45f01291c8628281488e3f07cc0a0471b85ce049a388c40708162aaa387c1d30b711c2e0b98135801a04d2384c1a10b4e167a383c27306091c1600681388e071e5c0ed86108dd715ac29086dc8dcf03ec02546e38b960a6c0f746e18bae077a36ec5bd186d1b5e1bd8316895703ec04b44498616112215cc4ab057104d6094813486230c1c1884315860e0c5209cc129027104de0948136826704a4099434b86120d2a1a6c30906990d3e184834e8da71e443b246d18f221baa004c72f00111b2e397871a8d931cbc36946c38f0a1b42360c7850d851afe3dc87628d7b1ee438846b98fa61de235bc7d30e951ad63e987268d631f8c3c046ad8fda1dfa354c7b30f791a863d986dc8d031f143d546538fb61e8a325c7d70f75188e3eb87a089ff1e7427f44ef8f1a13ba301c78b09dd17f63c484ee85ef1cdc17b40098d620022266c6a1001111b62668643094611b21e6c30b07990f4618583d08beb04b45fd41df825a077a0a9c12b02a505460958150862f0c1c18b42f389b20bca2f8c2bf051509c61388c5c8bd30dd42cf454d85ee13bc2a6873a8bcf03ec07545e18e620bda1d3c2f70e7a1cea1d0c1a5164d06ee1d384f5074106d60da82fd0375019e01980668bbf00d460a43ed8aca0fb2011c3070045174e2df850c8b9f2fac37740238256008a2d1c12d181916865f587128b33103c18b45978c5218422adc48d06c1156618383170a8f18443a2853b8f661f1a275c7b30fbd078609681e086270c1c18944d58abe2ffa264c307062e1624254874288db11b434087830f221fc2257c30718422f8a254c7c50f6112965f487dc893f04b45fc415582aa125600486ad0e0111be27f80090d5a1e72224c65118760f42208c307062e100600487410fb61a821f7cc0f02a50fb633e858a87d71f6c3d743cb8f3e13fa1d1c12b1855019e085806700122fdc36443698bc217c42864339839a020a19bc4db0d350cd61e381d501090c6e19a84fb066d0bd6167867685e70ed420042b1877a12d427e42af8bea12f433a42ad888a0274060404380860b2c14542a98b7e0fe41ef40238046054a144c5170aa509962dd850f04b7146428642338f221b9a115c5bb0a1908a6290859a84431f5411986bd0e5507f63f6872483cb1e4436b40b3816603220edc7db0f8506a63548008832f144c2fd418b8a26051a0a7c513185904763ca84fe821f1ae43db410d8ab614042ac40ff8f721d3207cc6030a0a17f2079c50f0bf214242a840f1802e0322071c46107fe0f82052c0110191028e2d185070b4102262e5829b03e101ee1e880090ed61ecc35440798a3e166a026c7d70d81008e3818c1f0629008627284fc803f0fac07c40038046007c010807900f6013c005800d0006038c026825b0112028c45388cf00aa015c46388d3014a2354078843d089e116c46b88db01420f2c46588d904d223242ea8197094e11bc46840a5876e026425f845509fa137c0a740a38112) (q (ReplayFast.packedGroup 6 0x286e2af8b889433073c2dc4a1789b6125a50ac1890281284e3808be29423157c23744218c661082507c49106c1283611186ef82ce1bbc09b4a0b806611ba503c3f107b1229618388a49347101c112815313461c023a1c7430e25280e3a4876f1341108621088f29403086c05449fd881227f44f549ff961e05c457e45a38abe2d92068c7670b46264c06880a893fb30641e849f38ae214ca4f8c55f16e527be123862093db102418b49eb88120c524f4c4f109ee10ca4f3c4d90fc9279601b8a5e93c703ec04949e1930213f41c4835c93bf059c09b49dd89f212ec46f4049839e075402449db86c20d7426b84b5092d1cae1c8898080970114395804a93b30b140cc42c784320b1c04949d784ea18fa4eac27308a603224e9c2bd12d9270e16382c513860c0416382c5010a01124e8c24702c51efe23287be939f158c53d49cd87820dba327c6690c9d1bc609c857d0d021bc24e5c5cf062526e628285011371272660583cc938f1d2418a49c586de237a4e1c04b078201124c0c36b130126fe2b38a7e887f0d843b4843e937b1a1c32f410587ee041404b48c1883613f2379c13711821bca4ddc4b70ce126e6343861c936f141428086210c3a114c2708432936b09140f6497b8d0e25ea4d9c24703d926c627283a4935f0b7415047f78fee18824d6c55f14fd26ae25984bb06bd26a600c8a568a7f140c28083310a7e13f426d859a883b10741f983dc817b02f404a49a789160f7a4d2c38b06d60d724d1c7470eda268618b873d86ea1cf41b0499f845a26760b381528f0f122c472878706c1266e22b83dc9333264c05348cd83f223324cbc8e3079526562b48a84931b15842b18a9a931711942b4879a9313189c310497b8a0a140c4bd835e9307086c33d862493030db427e497d838e01124bdc36d11e925e63ee83fc92ef03243ae897388a60c924b8c5611509230e09688c28307157c0c14703825a1c0a03dc12d00f524c601a893092df04a45fe4537839214da2f1c5e30f211dce2af877292a304b44a948e18a26238226ac12909a91d36094874c91c70c1c4a8443b84d610ea1a4c56b069119b600b88e28b330c1c2cc4187896219b20c2c1870606061203cc56b00f123ae26b88ea92031444480446b806e11aa481c511120523962b788e48d4f170c35348f38b8623ca3dbc5230f6d258e2e687d8929b0b8c4b145ef88ae17ba473c2ef1299109e17784268b6f116c2db427b84f6239a490c2e312411646260859092db17340f8496b8b9a07ba17ac4c505e9020e1dd808292d30b3425e8676893b0bf4181825089371274278849a92cb103c18a42498b8e09240f645ad838606c20dfc1bf0b59258e32e895f89b61a624aecc0302a5256e32585dc8f13068403943838b8a0e0a36fc39b09d91ab62e0820b03dd192635686de8c07128c32484708be715843c444af880e12ba2f1c5f30bc5105630186b9082925662f5863e926b091c2e381ed0b8e091c2b58687126a148c30e827512b20a5c4ae895b0bda14324aec2750a46058c0d5830492b7148c12385c70d0e187435384510c7e15ac2a2850c92b3091c2e381f0926b0a4449a82c903d5255e14781ee8db7135c21940db8db6036a25cc4b9020d17be13a85ef0c7d021e0e6808692ab11641fe4953806600224a8c12b0011253e0cf8469188d1da61af83b506c11c5638a876903be304c0f983e3012d253627486969297156c24689498a160f8247ac56f0f25238616e8149120e062a3c3c3b50b9223842e4878711ea0f7a4a3c55f023925161f9841d07b5250e14b824303e12506260867083071e6425481828f370c2c3cd493f82f21552224c40b089101e63438078927b07cc13f81de8893159422447bf8cd21efa49dcc1d062524e62e2850c8f1319a43c4466d857619b249bc5c103d91e563ca81e0926b172c14886609267081c366419f88d20f420cdc19b0602067a498c37b082110ee18182ff04d206740a04437887613cc21b442789d2049a05cc5cd017207c437e82e1024a109c49840b98b9a0b9c05c8125126313741f0492f8326065418242af85920aba496c52707a924ae2b6839b06b90136026802c925310241e6492781f6039a492c12d169d248e17784e902491fee25b86768fef0ba434c47f380ee1fcc3fd802b0fed097612e826110ad248626d865d0d2d247e1748696923b166c2d281c90b71242e26b890a923719a42ee4919889a10e248bc145058a051a48ac01b0635244e30e86251223114431f490f89ca1a62446c85d10fa183444647a58c521e9429a46cf88ca1b3a212c42507c1243624587869217113c158490986fa0d3a367c34f0d9e0f42483c26b120902e617380b909c6049a482c1cb057e0c12481c1790a3a155a480c179028923fe2048c1a91fb17341ee48fb8a660c4c3d2c7470f4923e6271812091ef02a418b86c90e9123d6226843e91e7147c343861a91e3172c0f7446b8ad211ac1a748ef86122fc23f5c12b04461faa476c4510c7923ae22683d3086923a62b585170ee11e9e21685c507b916de13c8c3c8b230b3433b458f82e214d43d381528a6f23a42c7850d0a6e16442db458f8b1e16d2474c53f0b71239e22f863e8bc7178c164850d0ad619da472c48b06bd0d262e1834891c713e427b84f10026006c21c84330b8a238446f84b9097e0f7a470c4b50976) (ReplayFast.packedGroup 6 0x24940f988f1098a222415a8231025204b4404809504c607ec39181e50182009c1d9823702ee09f21d9c925059607a442e82c101360c14170882c8597249411f82ca804f05d40e8802685970b2c49240c1897e23c405983c9018210f41fe423182562c920dfc245019105ee2e682e118a1043e52086cc816704ac0598b24817f081c62740b3924a2d842e68129025a04ac0598c5d0fe614a428e891102f205ec00b8aa913a60c14168823f189e25b4171829505c20b7c0098ad314c6042c4018819102620cc05f809f104a082c3048b0b04621874394854f0a96043c40e88290766160c0df46098c0a1d0430449d3922205ec4928c5d016608144b58c4f081a02424cdc4610551245612389d31485244663989250a3a245462e85111882051448b8147060a1eec0e789d102c615544888552922b08fc4cd896c9223116c12c47f396c231cc4928c5702ea31dc0e189d1039a0bf462e892f122202cc0098c41122a1fca4e8c52713a11fce3f98a4c8287081c0a147f39496009c3148a7d0fe6292263bc925040e31da526ca830fe62932525ca4b0fe62a02013c8090ffe009c41b4c7798ae05d40a04c5798ae2494627896b18ba1034059809098eb05740a049118b9a23b452185ef0412244447e499b85be058a476c63d11da266a339c6730ff60fd433b4c7382522c0a304c92502520b8c14a82e10c122b4a34dc69b066e13843f44c5d924a08dc62e40b3924a02cc11b8273189d0916229845907b902ce4928c73048a087c4928c73016623f2639c925189e173400b89d5011a0f72638c5c717c231644ebc45113ad31160a38c3d8a0a07b24d9c5c713652906482814891e324942e08c3c898b131416786788d63113425e84fc8ceb0b2433a45fd852223c2238c5fd0d6211c20e3c1c7014500fe01f8c4485970b2c18247e191aa2902390c1cb0fc10b2e20682cb0e4107460e681d1028130ee0f18c67011e03aa1fac3f5187502ce13680b286e309a41b84c6f86161aba297c1db17ca2fac20382250a5e1a0a11dc23b040207b2636c091012a12fc08340b388a602ca635c4b309b613f2634c1ab02f6058a304c10b103220b4304883298cf17341ef4c2d935630b2124c2070491319625a83510931318e0ff823b189d31761008c4e98b3171c12385270c49175e2eb85d110ad315e103892498ab169405185170b71314e0738c5185ce07c2627c5cd03d91c8639081ee988f171c2e58694988b130c0834c418b82082461ec1ed11c207ba61dc5bf07bd30e60ee871317d6259261bc1790d990eee02383bb00da237a617c5090a0e0d7c1ef83e1097630b6226843e937b15ac4de47d786561f5a615c4b3089a1a7a614c7250bfd309e14f82e101d130865b281a51649307e10b818a983701c40764c0781f6012a590c1650d990f662e483d8894b0c2c25243b7876e2c82510c3091441289e01a8a2694a30c245284537878614da600c01513851e1e2b7878697d3143c6034a438b8a26ca4d2c56d1349278607d87dd08ba024a4b9c9e1090e1caa22ec45d12e50ac619882b0941f09cc10c49e18e5611ec4f040bd814e02f40ee479581f602423a1c4910bcd05560e582cd0339035e15f829c81ab04b40aa40d3806629c2068c3c30f5d01ee204822300f6034406b80d30e8501ee1118409025a06a403d80d50f2902f60f980bc939304b45f448ff8a3a15bc3b847d3831a1bc23d4c0c909ee041a086c25104d604322c4c46109d90d162c483448df31acc3d44347880e1be21a2cbeb17ca0c4c3e98150868310241a08345068e23fa1a0c12d08220d0403d48d38ade290a3dac56f141d035661180d50151034620480d107a10f5628c83d48df327241e687670ede2f9436588d30f690a3637c828c8f03088c3c048d383e6076446949c9880e27246004c19889a188260ac147029205dc4974c0f877e302a606c5571817074c2da422b8ada147c1154c078b7618c42fc464f8ac2193a601c56d0b692ec638088a8918b159c2b48bb088cf119c4624bfd83a202125fdc4e10d252fe62b48ab68fa705943e945898b4e16225fbc10b034a26125fac22518112fc65c2856516fd1e56096879493cb00d44f24bef89c21a62529c56b14a52f5e019810b17ae06a25f4c469050e037e019810b01be06a2487c90f0c352f5e61180a8971315bc1b04b2189f213d41de849706b52c6601a8a70961f16ec5874b138ade0f52587c6310bfd2bf6318861a95f3172c20149698c6205242ff89690bf52b5e4c084fd08f60d6a469c8d302a52a6e0968c0f15352b56171869a955713041b94a9b8446230c3d58152947715bc51d4a0b8256282a3e8c7d10bfd294e2e4850c82ab088c0aa4495825205a424a479584461e52510c567079512062b18a2087b313f424083f507b1125624a88a894a3159c27f4a4389220d7a520c70102a528fe166866094771cac242847913c1037e35080de8e570d84395835e85cb0b940d84a398446302251ac55f165d13be277838494670a1c5bc490f8c420ba44874a2b84de18fa514c2e10245289e1bd86bf0dad0d0e204830708de13fc3a3876d13da0d0c1e84a2586820f42511c4f3024d1d0e3a181e09443157c5bf4067860e0dec033477581fe1dd2200c307080227aa2a3c54712c91e761ba879c943b1a1c332408383a2020a252c12d08d20a1c2b084a50c9d))) (q (ReplayFast.packedGroup 6 0x199c60887170ad6170c34382210cc2118413f86e11825118e23184d107a10d962b185ab06ca15e2348c3e307b513a627184e88be310fc1f045a185de0d721cec39d124915d610589368ab3101c2ac83170e6a17542d0424b8d22092c489427184e2058a2a3c27b136d0b3660b82cc8807042c4c8433785ba0b9c07342eb8aea0bac07342cd982a084c1824291925e31d2127c227187107ae12786a6838b149c0bb823d02c506ce614889e82b718a420782270a8d055e2e485170805050e12b8175060904ae095815705da03040d58305057e15d40ac8140825707ac095850102b6050a095c1eb05da311c06081b30d322fbc34a84f3048e27bc480812b0c7d06ce1768157036607140b08a4082af0bb40ab8c470fb1055e17680c103560c1410181ef05da03040d5830504061414148815703d10a4606081ab060a080c0a341eb85da03040e18305059a24bc2f887bb188e07ac1238157066e1a5448b85030cc506ce14883050366030611b80c0949b13ec6304909806a159c48445b58b7223a42da4371857a0dc2525c4d9076a13f222dc45b0c7529061038c4494430c2c20840bd98461c5c05e4a1d8a223122483c2dd0292241c0a34a1388ae3062508c51915f927fe17c83010361235e28f88d69243158415a84eb0c9d1a3e281850106ba0d843d984b50b362484347865d092d23062e283df07ba11cc46049e78066042c204894e93a7138c273894a831307140d882fb031116c611e824b125d01e6343856b00f224742d887b2939709dc0c447ef8656272c38546b98d721fba4e3c1710f1e14d410d8627132d0b1e1638094938303a427480ea937b167c4538228936b02dc11949b3844a163a4cbc5050a0210b4310498b86020c0c10c469d86f222ac34e46a38a0a123435183e092ff0fcc27e497580fe011a4acc3f90fb51f9e3f38092920b275404946a38a0a140c2468c2d07bd0eee229809285df03ec1dd40a185de028233ac1d304d60c12167c6a30cea0b3c04b48d78d0e15ac2ce48cb8ade241245ac0b50e3506de17c8301036d229e176869686230c1c18841d58b7e22d20e3c1d5038d049626e812489d30b8409340a189d2048a04fc4bb077a13f204dc09f0136235c05088ca8137026c04e89c0813f25fc453809f12e9254e5b885a916e510962e284248aeb0af42ba44c588ca1312328c651056918061e98600928f27fc0b38173167124c65cc892986562e4a492c38f09f92446184846e920b11e41af48f1891e022461d86e291df2f8c61280a89177159445d48eb8b8615ac50e48d587ba279c1f048bf8ac2158c5c248b1806a0dec36748a5983a0c5a44cc9a508f213f22a1c4b30a0213f463584d90c4a2224192826f0a862562043c041010d22362b384fe91070c1c441431180121d2418848898a4a186a441c009140521f63ff89ec90f3157c13e486f8b9a0fe4105860090bb158413e4857881208c241bc4090fe520ce20587f2905b22fc3a74829821619f441a40db8216036c1d946cf8ad21b3a412c6f70595207644c8025112520660fc86f290272f9413c478986ea1e22407c25d142520265f284109007145c57c47f386161fca3ffcbeb04f11fce3ff83d08fc30c1c3f0473384ba1cca3cbc797026d17d62fa800d0fe51ffe004876e8fe7097438c47e18012271a3ebc1790f4314740b1458f8c52163a3cdc5970a7714ec15a479986f60c4a3cbc25d0de9009e01387e08ee7009c46a4729804e31ba392c0270fad1c8e01389968e3b009c4c54711804e2882357c02717ad1a960138a108d3b009c5284343804e0d0a304c02712a517ce0138bec80cf009c03345df804e2292200c0270801175e01385f288df009c2374583804e24c22a7c0270f35152e01389468307009c0c144ff804e23ba266c0270ee5131601388b08823009c26643cb804e1a721d9c0270d4906a601381a88597009c1e542b5804e2ffa08ec02702390ace013879884fb009c27f4279804e1e5a12ec0270d5d002601380088463009c208422f804e177a06fc02701bd08862e189bc843f03141fd809283fb088431740c7818e02520fdc5c703d9079613c81cb031104b617182a0825717043d041298eda24a2060c17703fe3112013c925004e0304639820711e2043c31c863b03021b32087c4570e49030663989250b8e08ec10388f10dca07b416e80b304f618fc22b8094804f04ac0138b24816714440874027804e31cc4928207136630dc4788b6916ce18a45b14027924a04a4095802710ae081c57d80b3002e249410380c1101204ac0948afb124a07944ea8527186103060948aa910ba04ac57d8925013620b400981e5084e171c5f040b3924a215c103812902562bec12381e4804f07cc013880f0566030404b8091016603c6057826d043d02ce095812915f607cc0598925025a07b431681e910ba14142e38b3504ba051c0a48b3303f609dc482871d05a20b8c14a81fd045e223456c809911d611a444140c1804e07cc49282310182025c048845901e108c649281f313660792013c1f3124a08c44d9802703cb04a458580b30792005c00d84370e2221f2013c92503e608c406088f1098a22244d98027011621e42eb8b8f03ca05d40e88837028e1ffc2828029136a1d7443741e581660f2449282cb03d20b0418282e30036223400b8436818308dc61e8c16804f) (q (ReplayFast.packedGroup 6 0x253c3b3800f04fe0c744c98b03040e28040f4400387261a3456e801514f200cc558810b0562001c5b58469079215b427689db045230fc20f8b69066a102c419800311351a3615883930a4215b400a84ed06ba118423d868d06e60ef419283ff14f22914005802f0fe51a3629083930ada27844b94659924a25dc0b98b428c33186448f462b955e05c456640bd87c602f21dbc2b10792001c1c985210ada0c941db84ed06ba12d41b94533840e07ea24bc1f1057a07b2114c3930ada0d7425a801b000e148400a89db092e0c9426d85a5045216bc2a482e50c3d12e646787090a650cee27984d706760c9220fc007072614842b6859f0452308c453435988fe30e2158cb61072615b41ae8007072614842b68359064a0ef4276847f0562027c46082c7858e24721acc007072614842b6842908461064276869f077e26f218ecb6b0c562b72163c8a70d2e167c17e87b2830b08b43a287a30c25036e27e837309ae0d62003c3930ada001c1ae40978016003451b4007872614843f38a3b09e62e2400d856d002a025c17d8303000e06c4192859f05621eca04bc0db000f1f9c51d841f063a0e4c3da80971802148400c86e10972024c01f80ef002a2e2461f84610f0e001c0c28ab115ba29e4001810b103906165588b6910662d8206dc3930f6a148404b80190dc21f9c25c8015171230fc51d84f300361e1c4d2856d064a0c9c158891d00f21a3432e865904ae14340f88184800f00040038ab115ba036c53c4185858e085c0c2409b928e026a0c2cb61169e061444f88d892ef059c492489f95622c0c0b3809a858f0b1c09e889e8a6705c4299489f92ee2e6459b889f157125de4bb88d9135726ac5b348d994e62abc56d88d9168926ae5b489b316c525de5cb8bcd179e2d044d98bc88fcf14841c9809700321b843da84b9171211e43f346e184e625da22eca2d031e298a04bc3930a42025c17f84b9012a117400c80c8897314841c987dd0ada12e204bc3930a4215b404b87dd097300643c38b8906ba26ac24283fd0dc210d44748078812f0e4c3da856d012a025c22e8a3b020e12e4261835898470e4c26d84ec82eb05d40bb8304842b05d40bb8513182a0854182466f8b7a19bc2fd46d7880e1b5a5f8c56317e12f664d5845509f928a62d7859c81f30fe407c4143828605024abc45711f918463e4861091ef275c2e7c5cf0e6d23be184803504b923b61ff81d481f314141ef850f03de195c07c48e3880e1cd43b6819e8c6b08144ab461792da30ec4b54537880e280a130c10b081202a20fec26103f9141e2b4856717b103e62e683dd189e03e4137861711d90ce6229869e838b0f0434f404180820ce20bec50702fa140c31a85530a16071429b89028e9b00cc3a6458986ea1622407c50504da09cc0f645d38a26174a0d4c3f90a29017e039801114520384023405b860e016c47780a911ee308c02f81a880b70c1c02d8749062e018402e880e80b71acc471805b17c5183e28285030f2514ee314853b0c1d314634386a7069217b430e4c498bfa0c1410082390c59311e1cc84fc988b0e5c27e495d844a2572233c56308cd30f623086de92bb257439d4bd784462f5a607c557181e1542606cc0d0aa130866108a78920b241404b4c3988e613f24afc63114221884174895e986707e44eb46ef801a1bba144c5af051130c622a8c6a8937126c15082a305ba313a614c1ef120e07ea612c3c30665275e0b9800d026d17b62f689d6859f12dc16742eb85fa0baa2a1c5050a85036e01980da8e4b0c1c3924c1d87f630a2370c3930dc11afe2b386be8fff0c1c3ff45ab860e16aa3ecc5c50fb101e628f8078828709ac0a144c58ad2131260cc24718e101ee183807a93930c2c4e4443189ea10c207ac2bb01e90c3e267830e90f30c1c43c4899890a2262063c20d018d2ffe14a8c52927f147449f4385870a292a508c5bb1421269e2e489a691c3085c47044d989b231925fec51d18d12c3e2878b0e8caf0b0c32b4a4b896a292a04fc455013d1c8e18387228a7f0cbc29f4bef8c6216ec28785f905922c3a5f6c3c517f92f5e1138b44886710cc61540a7804a029a56ac18f0269138626f84e10b490ee61dc85a4889b1a1c489443189f610cc1268430877711341dd44b187361ed20c3c98b17e503d60c384b101e917863118530851b0a342f0489785be27fc14e489589c22b52449c2df0f751a7e25a869e85730ae444b889300c222523ffc3810aca1ffc18b4b398a4a10a419247778eee1cd258ac48309f91afe1bc86bf0eb12c2e62785cd0fd223f43ec86250a3217ba147c687025903f607e828f01cd241648283dc95fb0e441c484fd08ae2302569c3bf0f5d29462e283e093df0cac4558734926f13d42b68936936f03ec0224991891a22e41ad850b07220e241ef83e11382113425f84fc913b0c1c23746d598661b5216bc60d05ad0e1627984f711390c3e18783ab070924de1cb891c924b2c540b88afe913f05c404d440583f2047432585da85af0b5c20246578cae1fea219c4f509f610ca43ec7e3040e241c31647d992da188430f851f1299060e0d281828f070c2c43e4735860e09f20f2c217029e307c0f285fe8bfb08142fe44038cd2100a370c56d0a420c9404f835c8d33122c15446018b7e195c300469585f60bfc100829e8b5721e41c087828af3) (ReplayFast.packedGroup 6 0x1a4c54b867d10a9013e0cd8083000a0a94486894b009e021c18e82a3019d016603080590fe9033e185830710362104430806101432a3400d80ce810f013c0cd8083000a0a94486894b010e0a8c18e809912460c1c435884110c202842c3885b05ce049400c83e11772142428585a481430c2c183886b1082218443185870c1a133c16b86b9082d021e027800501060a944a58923121a0c241858c3f0242047c37e84f105a20be4173831d10b621ac43288630c1a11b433b8868809f066c0418005054a24344a5804f010e01cc00880a0810f020c00282a5121a252c18383c1002200540098af1177e2e4c5638087167a0a1c11181e10e262f940a9878f02ca059c5db8b110a220512050c309060e0284151831d108221ac430886305b6161c26783870da61fc434282d70c0a181c42d886705ce09bc129419b876e005407bc01b06160ac40da40cd8d6e1d82045c1d316a1020e07b84e709ca0e5c263808306a200141838bb9060e0c2c5da8a51177a022c486867d177d022e183830b176a0f6c4428881106a022c40880e9019a2bc2045c30b060e023c04588591016098c04e8445055a1b5420940f781060c1c1858bb506a20ed4002890d14a20f841ed8bbf177a16fc25d8bbb0ce213f4334845710fe222c305860710be186444840db8a4a171457e890e81070a941c88351076a00140418351054a00141f983da819f0ac4610408389fa010e25d83da800b0c2c1db82b116ca00140e480430cfa2daa021c3b706162d842148b68800b0c1c0028b5d03920c2c158869f17f5001606d81c906160c1c41f85911122001444383bf1432073c5698c030562145c5df8bb50cd22eec014c5bf0ed500160e480db107e1644448830b060e00a45df8bb50cd22eec15481c901b620fc2c88891060e00a45df866b0cd20c2c5da800510720d4448583d310ee21c443d83ad0a5a111c196877507d100a606d883f000a20e4021890b10e2005402080291001010e02180db107e001441c88d1008220041b08319005221c2021c30b056200140e480db107e140c1a9835510ee2214265804301062d92021c8850b2222441848043038620440cd8039019e21ac16f81b8819f0aec25180cf0c06192407b419b8336245c14540db876e036c191830b16c2291421182f48647140c0c68005031e051458140db86160edc15881c901b6063c5b58b6516c22c0c2148bfb16d20c8c33e85d316ce19a44a0889081b70edc06d830b16c2291417ac4191301061633e818483a728cc56f41c58a160f7a041c581038900161858b61000a0edc2158ab0800b0edc185869f16d207245b5809908e2020c0e982f5000a10e427884f509ae300c21f40058132020c17a843703a611c40e4830709ee13ec22784511816300c2dc85170a820ea428685bf0b9a2eec5c9822700090ea604c8307167a08b428683070b7e17343388bbb04aa19a442f42f583a611c40e4830b05622fec60587790efe13d427d83c7003610d400a81b513221a62041c0830549036e27884f509e6135c26f872b01b507162c2885481070edc0e4853d17f60264238841901060714246835707a60d541ac8015075223e43ef847917da0f3c00d8c2110aa210c42388051092211433f867d0896129c26041c58a16108c04c81c905ea071220fc39513210bd600d8015138206d461082f510aa21343218852838b026423881c50712005447c87df08f20f041ad41c58846106423884fd002a026447c81c907ea0f7c34686b1083e19f43348890810714f41db8423083207245fd809908e200540e2838909fa0d6439580830aae1f7c22e45578ba222e222ec47106b213f41fa81c917f6026447c868d083e19f42ab8835100221545b18c2100aa05e422e819b107d107e04c88f915ea2a4c334810b083e1ac441841c588e2005420c80990ab623e43ef847906c207141ae44798c2a11e433e88870b0a21da23ccaf508f22a4a34cc8f91842185642387f910aa205433e80571525174626189c08a7b11c4277c003076d1306184830709dd07260e4847088f3042c41087f500b22052217c42f0f2507263848699061615bc1588479039217242118429091623d4217c8950f15072623c870906160ac434c8bcb179a13043da8af30e8a2f3c292842f162600544bc8acb11f22a3c08585d1105e208430a88350b02161c4158815039214f42d947458e1200543a28605061613043da8af308f215bc3848a8f0f1a2b2c47c810b105e114451d87cf01b51e3600c87088e8b0c2c26087b515e61a645e684790e1218a45e4851b002a25e454785d100322b2a2e8c099021623e441185d50ba2205c3c8883089830c843844479861611e42e48b6088f315bc38484790982197c185866308d20a92260c4c111951c26185830716de1e1c183830916d911a615884688d3311c434c82a48dc3146c3b845578cfa155c3468ace8d3f10a45b0468d95ee2f4c5ea8829152918e6151884088eb172423a878c8aaf14a43148639111d11c61848b5e88d310a444a441f98ce269c151831d10350ede1838b5c8727128423842a586162d82002c307000a155c481816510322c42114c5631221001e43c83811155000e00c868d05620f2400383930a4215b4558800304522694152891d142e13b2114cadd002a29e401982b1000e2dac0858469076e29141ff83d10fe6))))) (q (q (q (ReplayFast.packedGroup 6 0x172c2b781670ba62da428c823b0c060c141a885a30d0e06b451446098b02181e0088ab08c07172c4a14581969e29e40198580884325ec21088988beb059c4d145f3844a11122f6c18f07d501e6495839b00f117ae4668b668baf147c62845d38a6e1acc3e145d18b662da20c1c3810305173e2d184128b0300340b385808b67147c2664587800611a22c2cb5d002a000c53c803308d1105e5b28a79082e2d8a234cb6508d229e21e3c6ed078d160639484710e0207cc0a9821b0c5910460198410882f00cc20b43d980660ab218fc509091616042b783610ed20c7c1c883d88b0310645034479800a059c5d8442f934e24342e4848b0ade0e0c211842e88d300340b38479115110be21784bd0cc611a432f402382d20cac47b88af004515de38e8ae88677101c2978225067605ea161c86f05521ab416187fa8aaf0aa42ab81d484b318ec12c827503d9156e11382b68aaf0ffc23086be8a97089c1c645458f0a1cd22a0c40b114514f600683868a7707e415b452d8b9e1c2a269c56309a62b9a295c4a70eb113be01a838689ab0ffc39b40f9841603e2269cae108ae2b92267c3dd0bd623ca266cbe517d61a1c2b5815302a2086c0d086a70f3a1692260cc330dee0b2a25cc27917d61cda256c32b138d129e5f58278894706940dc449f89b6018224ac5c703a623f2185c21b06150e8e195869c869f0d3c3a983a2810710a42e2838311aa020c1ee447984ba1c02041c0830fc90016002874c88e300143cb446f800a14ea0c1c005030511b6002873888bb00144094457800a1e6a202c005080911560028920889f0014328444b800a22ea222c0050e6510f6002885c886f00142fa4027800a009a21ac0050ee5037e00280de81ab001406a4341800a0d02215c0050fd9107e0028a9a882f001424a4415800a1aba209c0051415104600286a487df001430443eb800a17ca1f4c00512a10f2e00285d6878f00142a543c3800a1faa1dbc00509a90ece00284cc875f001438143ad800a22821d5c00508210ea600283ca874700141d942cb800a0b2a15ac00505690476002811c85670014159427d800a09f213cc00504f10976002825c80130014004438d800a127a1c4c00518090e1e002846e86af143c1ea83f9055219545f4434587d60d121a9c17105b50d4600282cb0dee059c006830f115e04da19dc76714490cd6002896e865b00140fc822511850c8e0b482da864308940fc81690de50c660b3822505b50c3e0b382da861707cc37743098812088c011426f83f209ba183c40706561e9439b42f9800a209456a42f585fe2fca16dc00507dd096e288825a85af144413342d18fd223f44b68b0b09b6253434387e48593099432d8a10857700340fc8227081e1d9412786f30e2600ac4cc42b7800a230a157c7d711262402133c20704cd0ab6002880918110a9e21481d4854b05e4499426f801a2832133cc4f120e25aa131c3f1024909161ba84b883a7147c34388f308ae01820e4c35f0ed22aaa0e2c56116f1070e17e8301053d06f615e829e837300141d141b78b261a4a0cdc22302f722940a940f7850e297a068c5c507be30b4528409d865624ec46740878a8a17b2002c309000a2d7a030c61b1456189202bc5250b8a186c6188a50800b0c2c5b08005076e0054472805706160edc1588061097a021c0db8676810f015c1578005076e028407b896b189e0b0c4d74061800a0edc050808701ee018404383b706160ac400280a100ae214c068838907220c844258845095a1fa405c847306ae0d6440a80db17b210f422b845909a61a4c4218851100a027442a40f780c20c7431c40d180ae001406883d306b50346030808710a60edc18582b1000a018442280f7109e03442bb883a81ef001403085731089034606881cf064a146c2d9408781ee0eda02bc3b706160ac400a87df06160edc1588005014223940bd847f002a066c0dc8357003204840308845108e205442985770ae620ec42787af078e0f0c3fc8057010d06e603086570ff606dc164884112d60c720cdc00506ba00140bd83b7014223941c48359083223f418e800511ca05ec18583b705620e241ac80a1002a106447e806105461f7c420417b800a07141af41258b8a230423f83de8247252445c40ff8716311204ec607013a0ebc20a40cf850e077a066c38d188d028624688b906b62f9c20f406188e2028403083b6814300541db408389ea0cea030c4ef0036308202cc455089e23f202ac56d06ba0d7c1c58358809f1424285859e800b00142384043876a12ec4bf403f896a010a002c00501060a9402787e908fe23f401f894b033601541e083f306b10156039801102f6048a01fc30b060e033c05080cf009e001404182a5129602e43f4847f11fa027c2e6830b060e0164439882110da134c16c805508821ff41e0804106b220f41228457037a201c43a809d04ce104c3be83a7054e0adc01f880c80b3033c027800501060a944a580b90fd211fc47e809f00b201841e08827103e0d6422b882f019a0cd441540cd8756110418483070b0a14ac18780cd0659033e027800501060a944a580b90fd211fc47e809f0b9a066c486830b060e211c42588151086134c22083ab010e015c3fc83c106b2091422b880510a20274209877b01fe0cb42958335109d021e1858307151a2a641588b391526) (q (ReplayFast.packedGroup 6 0x16e02b85250a361484114805b021a026c0b48a6d14d229ac5378167044a11ba0b4c6b30dee08a40b4813703f21f14551410d953e299c54e85070659016e2928521021a016c27781678ace15a458f405b806a05a402d83870ad22f741908bda821b146c290850709dd028e46284ee81371c4416585691541015e02b801914ae2fe4277405784520cf419284290b8a015c04d8bf10146043410d86210c4e13bc5448a8b14ca04740b485a90bc1043611484ef15120c8c53240a3867a026c5f880570452088c051822905960b6c35981670f1e299a051c2230145026e02b83250b8a10a404c822902961454286810d0436088c310862504f6109c2ca8b390b6e026a086c0570452043419e88bf16aa0b6c0b48b00821b0cf42c3898d09a1015e1148057044612fc5434057864a08a419e805717e20434156830f14c90ab61928057021a08a401a82ad1735043619e8bf1013208a40518387067a00c401b8add08520e0c01f848306622ce41778a2e814700d447782ad0e322f4c39d8b1680af08a404c814b0b8a0434286842907060f74259805718be0e742c686330aa1015e1c185c508520f7459c832f1862015c3128549093a0b94051410d885217141c183dd09660ef462f839d0c66284c44482e90b2604321dec3830b8a10a41ee84b309290c961148325044608b45ac4325867a22fc27784d114ed00fe01f836f077a0ed419244e9806200d45164457952e115c54a43b9806a29e20d4c1a9085223f41c185250b9a0fcc030865b129a30d43f18514835310a447e85250ad62be41dc86dd0351139647e85cd047607541f9863f0fee018226ac227082911be33e846e89a30adc54081f914c512fe277856916b5083e2e281d307b906ce28885bf042e083c1fc81b28453006c58c822881b7000c06d43f58a32257a161c5bb07e90136017804c81f303e416141d38b86074a23bc5c30bad11a62e38c288497149c12542eb85f60baa223cc2b0a8510ce3ec87e880a30f240284123891a048a0dbc4e5036d0f4e1e984328537144449f40b5853602d211dc5c7047500ee097803a87eb14444b441e58a260792125c2fb04950d3e4cd834e86630cbc19883c389fa11dc1ed84bf13810e4e23b83f486ff167c453859a85ab13d44e2415f844a0adc1c6845708de0b6c0fb81f505aa13440b6815e86ef00ec583433b89aa075204ec09d173509be0188a488467159c5b2409d86922e7a01dc23300760cec4ac809d00222d9c1378ab08687159c295433b801a00ec007809d16c22d7c00a8b5d06760d0c303433b8682181a04ec233013a2d3a119c00d15ba003c5af8037045103d6203840915a100ee006803a80f70ddc1bf8447072500ee53c800f00f62b7429f803b16be00d407a8b6302d20f0c55880fb00322d7411984e916c108ce01a805b0e460eac5b2833b0ba103d6007807b15ba14fc01d8b5f01f603d41198b6081eb00d4477800907561c643a4846916ba1b5c07a4469803211a455888e90bd513a64da87bc87d703ec119c48f0f7a08cc2f380b709d10ea6255879f0bcd00ee007803b0b0e291a01dc02f0a7e003c03d864100762d7a07acb6908d2059c2d9403b87521b1400487ad0ac60d9c0c7857d07d600ec0fc80f48a7f003429f45818ad6170c3438a3f061514fe2c08a770a7e161e01a82288b0301ec04e8adc894f129c36b453f801e01ec56e809d16a512de1bc888c8963296452e845714b5128e15481d501f21ab41058600892b14fc59c44218e8e1cda1dcc42909290e562b586870a3e0ee446b43458df61f0a185c6870b8615ac4758661096e19e203dc00d00f5066e1c081a5068901ee007807b033629ea158c9cf070d066e00789cf006e0e1a03dc00f16be00cc114405b8ace128a028c56f05621b84217404d801601dc1958171004701341d4400f8f0e2d84581800f00461ed41ba830b00a212c40088ab1072a2d92028c7b506ea15bc05a805114f22ac45a784090446066c501807b00b5014605a87b506ea29e45a78167001a16042108b6300a21c92210c42111d22da44ae8b668b03052c61085a303710c2e01187b50616008c2c380b516ba29e45a780030b02173e2d1845c8b0f00645ae458595be000c571455995da000c57744cd8c4e187a007c00f16050e562af8782801f003c01187b5072a0a6c1ba8b4f02ce00445588409033512161128558872b003c01187b506170e545ae429b89221ed414d8c1a813b1b8c185808880a30cac04e831300a2013439f400f948a008c46987b50922121400783a5805e29e20e4c72516c5003e00783750462101c1da830d0ade0dcc0e484f1074a08845b440b589221ed42b780b5099916065588a3916c913362e5829b01da139433240ed81120a6c38d80ec8047008c56e448594f229145ae802f0b0d02d62488089053602d40764421869215bc1328420882f2c140018b088733006455441ad8e6a04c63b68747080e2682011c023160503362b780cd06ba0d842428980819b0e6406689811195008e3c3802316c101ee3658130804715bc2c2802300f6181c0d6407b80f6088c2048a030d661b2c0a98131826207720d6c0230b0a00342b784cd02ce268c53c841716d200cc28f81ac899b00342b785f516d229e428c803302ce173c0d6c4cd0755008e2c286090b022d3c20485cb035a008c5b141ad8bfa) (ReplayFast.packedGroup 6 0x26dc0348926823f002c03b88c90755043600580a0820f0e043e6410382e20c1a06dc32b01b503de13e876d08121e0c2c483d081df15b44d280d104c60d6206ec35907e6049206dc2450625028e1c0878281430cac3f0409f8656001a013c225004d020e1b384c4804f009c3d5844480af1b2c37c4001802a0002028c78f17a1010e0188a3c807f00c4522403d82e206e2000c001007a00fc021800300ad000600d803d00860a9c0004043803200fc04f800314fe027c53b809f0142010c0288a57007e020c54280ef14e10286050809f0086297a050c09f14ee027c01f800314fe027c02880a1050e15940518a5d07122952051c2870196028c0778a748143027c01e8a8480a3027c0a58050813f027c00c8ab0813f02640218add0132010c04f852508521714050803f000600f400d810b036a0a8c610831d130d0286491811f05ce189204fcb69007e000c01e801b0132027c021c03f091a028406d894b07b60e4402140db807e1a8c050848d0002106421189811382130c21f850b07be023c107409f9842026412a81b50546027c18e88e711f227e44fa860d13ed03560178a30807b00f401f40838852243201ec03d0105027e0da8c210c0a0f14213408380060f24217403d807e15bc000831f0db90096106830480030094531803d0002009404180dd000629fc2e6810281070094028c01b14e100960008051001e009401e800301062c6c02bc52508520e0c06a80568107000402880250732003c58e830d0106105a028c02500362bfa012c03d0b9a0004012809f00a2035400c825b02be036c0018ab702062ad206dc00301b62b9c2088b8a81b708b4001830d01b6020c07b858481b72ba41ec8b8c813f035428d80190006173424680a10d46006c63387e90832108c4e0809f181e023c30b82590c6e07b414a825681ab014428d8429070623f423980db16721f7406a405788fe1392012c01b004a00040018c2116d62c945b28b631166159422e400180022c1c00d8001007a015c2e68b29117e0d4202bc01b00ad040e2b2835080af00ec594403d807a000c01f403d807a015c5ab40f780660974380899e80af00f453b803d160200f400d802516b6015c59b40d5865e0d6201ec01b007e009418680d5082e298c5868afb007a0e6206ac0d516c903be2b280f7085503b638b82b481ab006c01280d5150a159400c8a7104f22f9452b82231339015e2b2805681ab03742b2801b0032035402b8aae81ab037401f80d5091a0e0c00d8b6901062c9206ac01b001a006406a8aaf08f22a9a06acc2115ba2c9401980d481bb00945b540d988b6154a051c5650a95020e116844a80af0694236403f80022d7a01ec223089500963c3800100360ddc59f4001864a0cf40b3803d0a42000400c8267004a14446318319070500f61928167067a0004051802580360a9a000c32511e2059c192800100321cc42e6820708ea07b4083843b17e5000619285cd00ae0cf406e85210032237400d803f01f2059c133820712c60ab4281851103da09fc14b85fd11e2086c12b81430172203c2d6809501220fcc077803d073a169432e87e907fe00044e78447096100060f6821b05720364012800109a500965688acf159a00942c740018002020a06cc001155a2b6c041c10b117a036201fc32501ba148400c88dd067a10a41c183c311fa07541f9839d167203b4041832f007e237c047810309361b92076c42911fa04340e940dd864a0cf400d8167040e0414076832512c6173410381ed05ba086c13f82670032015c6208001054e095c34d88f10c1e203c230809101de115c24a80dd14c1125653986d917ca11be6108be288af000422b86a101ba2b7222bc75512122d9207cc4a301f1111e54b8a73152208b422b4427973e2bac5cd8b37045a2fda1e2cadd17ae042c4c2432580322d3c0b3801b0ac62ac41928b248787171421483dd07e60e0c00c833d01f6120c1e1842705de011c1e28b38884f10a4292803e877b08941c7c2db0f560ada198c00d15fd0cb60058a4e864b088c20f851106430b6c0b88b62856316fc0f2c3f903c9096e00d8b248453002c52241a9801a2aa20b3c05702bf003458140ed8352028a02bc5871352161c04c815f00ae059c01b8a5f091e1ef421180ec82cf0cf42c382b08287081c0a181ec80af057c02b822902960cf40b380a3054d059e0af809900ae0cf4290832100ae0c940afc25b00ae057c0b3832c82bf057c12d832d8b0e26fc1c384e907d627920afc58704b62a1c02b852114a61444375857f0c8208a42c3856315062a040af8a7c84b7161c4ca858700ae08a412d8a8704460b6c0b88a7c84b7144420f8a768353310416b81a882cf17242b5825b02cd028e16b80a2864b08a40a582a78b9a099c103896300320a9a190cc6307060b5c18cc083040e258c174c0e517e50b9621e8b6a855b099c2e6820712c60a9e0f682dd04ae0bfc40782a10f2a10ea107c1470e4205220b4c20d0d99015e02b82290b0e00ec53141678a42294c2e48429099e083a086c52114a610a41c183bd11fa0e3c1f98446814710a41c185250106120c272409b8ad22daa02bc05b14c6016c19e80570b9a26341a8822880b70cf445f84ee80af015c153805b14ee12fc02dc58714c608a400c856300b60c6452e405b8452088c187405780b62a1c02b85210146))) (q (ReplayFast.packedGroup 6 0x37c2ef87c104fe25ac0f985f7171e1774323827c806b008c02d80b9001a2b7401980348173008c02d801703d61e1c05c8ab30b9a069a05cc0b9025b103c5b440b9817200342c140b98f0e2d7a015c02b03f900d62e684150436313c4b6849703e609fc150847101be0b7c0b28461185e058a015c02300b6099405c83ff025a026401a802a8173091c4b687e9129a316201ac05b03d62d7c01a8b6500461afc230825e8057016c000812d0376008c1328a4303e6091c04c81eb01722b74168803302160ffc4ea81b516fe0dec00688b7062200ac23841b5801a06d2096c02300b6099404c81eb025a123412f412d848e1e1c4b68915025a31641ff8b650ffe2daa132cb6903d6103c2d58b64810f091c4b68935122a290c2e6802f06b60a8414781af18b22f8404389d084bf319c521808f884a023c4e041eb863e016a06ecbfd04760c12051c3b11885016e5b08a7901460cbc06e81eb0046016c49a801716be0dec55884090d9e2daa0f5c0a3065e003400b805b03d60dec42b8ab083d72f0c1e18ac881bb003419780a3002e03d406e8583178d037602d8a2117d61b5c5af40a396c229e4006802301ba091c00b85c7065e028c49a81fb03e2125c0f9823b04fe2dac558840913ce23dc56e8b63052a06b65fe83048147008c00b832f035a09145b280a3156106b600b80b504662d941e18ab081bb057c197802301ba07ac2b68b6900a606b20f5c0b50466005c07a856d11050376197802303d6091406e41eb816a07ac11981b516c908ce0198adc83d7101c5b441d397f22aca0e4c561156d049e26e812681a31a1c2e480d107bd008e0118b0283830b842f341a78ac6038a0cfc409033d04e631e866e819f15bc44c835f06c20e5c4c0405b806a2d7a016c56316bd00a62af8b86804700345a78a79004600a4197802d019e016a071c37b006a151407184fe826f0d0c07184b6819f0dec01a895901360d3a02dc023005a00a419780cf00b5041e31885bf0bf22fbc33940cf8b7e033c0838b5e823f0cac5e04107805e2d92067c8ed0ffd016e4ac8b6a805f1a8c1ad402d865e00b402d8b61006a0e1c01a83ab17d61b5c1a0858307fe08cc5b481eb156100b60178b5f00460cbc0298107019e2d842b6811f04ca00b208fc56d035a2da2083c0cf16c2014c06e802d0a4e09f43a3810707022d92083c6310a1e16ec18b831307fe0c9c1fa890f03a500b613e87470d8200b45b140dd84fa1d1c06e83c5171503760838b64819f0e1c029c56116d500be1978023005200bc0678b7b070e09f43a386c1005a2df402988e916fd014e1c08783067500b60b9832b005a014c18940cf80460cbc01488ff0f6a0dd44f78b62805f2d7c47f87b506ea2d8c3f78173065615c447d4023805e008c014832f019e2a02068c221097a183a067ca7b03f2032c4e7811d066a0adc37682d3043604e409b818d03820aac12f80d101ba13041c38a7f14fa033c27440dd83f20adc08e86ed026e097c19a813905560704169827917d60acc254814b06f22a141d382f709821f5435e83430626069c220858b063218bc322840481a31904146402f8046161c5af402380520cbc0178a7916ce1234011828516d2059c21280fb1381008e0fc802306ea0e042768b64805f00bc53c40cf97fa301a017cb61065e00bc5b3814b019e15b45b280dd16d5033e0178b6701a22dac01481f90cd2158400b85a101f60d8c0c387d3009500be014832f03922d9a011ca45005e047c011844508e206840678b628393234c3da84910ade1da418680d106da07245b48285857607f600b8ab0839315bc496897b1362183a068c1f901a2291206ec6690ac207e41c080070b560ddc3c18335056e10142208407050a07f2068c02f0bd9033e10d81650f41019e06e80d0805300a45a740238656008a014c00d14f20cbc0148add00ce033c1f4875703920c945af41c980662d7c1bd839916ca23a40e443998066155a067c32f0052033c56e433b802e2aca192c39916d5033e1f4875716be0dec2338b6080cf0cbc0148add0bbe1c6437a803316ce07e439d8471043605945af8c3316c614740b180170342019c558402995ba033c019832f00521e1c5b3831d086d00a61f48749064a2d942b6802906762d8a1adc5230ada1432192c03311da06d2067cadd065e2d8400b80cf16ce0fa43a48ab10812272439b832516d5033e2ef8719006607e421b80cf04fe00cc5588b6b06b6102441b8b69036a11844758b64878b041c5b443c38702215a1d9c55f04a90e76195817307650e661bd846a85c303a4170825c8723278c50784aa870716fc1fc890486ef0f1c4eb436781d2274c4e042f58332276417a41878606061a011c173005e008a03bc4ab08b21e52011c07700450d6e20584d480531474014433389221ed407484e713810cbe00d8b5c864b23fc5b1431f80022d7218cc37907d909162af8244860f184c0ed8278857323dc5be42ad978a2f045e384070b2d0a9e150826385822fca12ec29f057a0bd212cc2b50e2e0a1c0f08983089d095620482b50f06304439e40d981b21552122c561171908c61118352845b13dc2798492823f00bc08f420f899a176a0e9cc0f06b5048e63389190fd102de24680fb128a03a44e980b71302048a0dac381046106961998c0c82cf10b4528414387a610e427180e8824b) (q (ReplayFast.packedGroup 6 0x2743de83ff062e2d7c1bc8b64813b2b745af8b65006e04da024c04916c1014608c89268093014402485cb040e21f40f6851104360cf40168320809301245a7405180a200540288049169e172c10380790b46000c016407983da086c0a582cb0d662d7c001846e80a305ec02480790296027428285130a222d3c10387e303da1b8c14b821b00a2168c016839b00221a3c181825680a3140c0a5827d059609e435981db030a00440a980510c5604c42058bbb0b2e2eda0bdc04900f202740c08b4f16ba2da42038505040e07b410d87e3052e17f42d185110a0614040a58197003a31240c9814102ca062433a85e902f5065e288804c830302745a787e3052e06020c2c2ad17650606282820703da086c13e814b05b605940a08181125e08e400e4181825208a4394409d90fa2d3a03cc181013a144403c850305961acc0c28533040e17f4124823b0c06086c371830517e6054c0b2814103261ea4636418597262e540088184813b18140aa8b93172a15bc04e801107662ae20c2c255157106060a58b4f049200720aac20708d1033e1148b69075608942f98be50f1e054c0f98b2116c5012602480cf067a00b40968511067a00b40a6c41f156104b65b18231156101265af8049019e04b209cc229070d04b600180150296308455882230b9e2f8a094c3a51489033e00c8048819b24bc0a2402784522da40138a7880b7088c02d81528017110c05c40098016002205cc5c30a3e1132024c0b9009216f4289814f183e085c0e580cd025204b44f8822b183a033a094c0cd0092144c05c814d0251033e067819d05fe04e20a6cc1f02ca053c0c682170a2616f45b882790566194c340814d0b4e254c46b822b03421ec45b6414d8af614c43338627032d033602485bd042e02e40668513005a168c11580d796c2035c5b440cd983e059428980cc81af144c0d240cd84f2035c0cd80cc80932d740a68049017200b45b48b6116ce2d8c06b8225080e1214389876703ba07842cb83cd07a20dd40fa81f70f921f2c25083e509961ed43a386b315ba1a0c3e28283065205b42a6414d8172012406b827881eb03d41e840d796d22d842978b6280932d7402480b901ae01e62d180790059043e2af8ab481af012405c827905962f9436580d70b6605540a6801117c6086c23b89b90d4e151c04a810f13d20ff20aac1550359035e0c0856f0022035a0c0cb6516be0e8c5b140d796ca2d841d98ab080932d7405c81d7029606042808503030a035c2d18687034e235c1ca85a500c216e44bd82f30091069e4ff830b112e0b7c07d85ad12fa06c2030c6870b860e542d28a4d073e137c03040d7830a060428085c30172075c13c82cb17ca1b2c0d386870b6605940a68be3043611dc4dc8913028209ec17d85810f2a035a0d3c0b902d1061605c804d96c629e40268a44829b05940d0814d11ae0e540ee8a190e3d060605c834902d32d8c53c818316c9055613c82cb0b661b2c0b2893d028d033613c814b037216cc61040b9830a060460f8217029e144405c80cd034e05a2066c5bd0ade1dc429c85ff0bf60fec0668154834f085c2de851116c22da40d2c225068e101c02b83e30f961f420c2c1810a2202e447481848173307c0bf82170b7a02e42888519161e18c40d283fb11e619bc34383050c3a093447086db0e5d06962de8519161e18c41fd866f060a1a24508861d086206920c0cb5d034e06020d6c6870b8615ac3dc85810291069e28b851116c22d9c0d381bb005a2c4c0d641bb871e09e408e82b5043608943258b690b861a1c2d985790c3a0594313814703e6176a0d3c5170ad614440d38b13036a2da20d3ca7916ce2d7c1bd848516d214441a44181834e06020d6c56f002203d450186b30d96015c3c08ad0834f14440d381ac836b015c29b41ad96d2168c1de41a78a22146458984810337107c30341818a2206042b783d5030b06144f88128830b06144d683bd150506165b2838102962d845b48c21095d0606288818109020ef45b4418189022d7428c851104f229e40cd8b6482d304a4096c56316d904a61de8b768247064c4978727022a249a06fc4e10871037610d843d0eda19a42b0845507a219340ec83ff0cf6083a059c207052a02ca041c51f04f2194c5f28beb16fa2db40b8835306561cdc06d853504360ffc2858988806300c404140d58b760fd2068c001024502ce05c80b2806700cc06a40b9830205a2047c0130009021e27882d480f7102c0c2405b82521c0201ac4090e8e1b0c3b689ed13d609841e6807b07a100be19589b280570d242b5851f0916269c06883690441008e39a840f084100165818a790046016c002824712da2454521802b005e0a5401a83ff11fa10cc13a81ad0bdd00d60f5802300b600ac0028915148607cc043824712da00bc14a8035002e24d445f8a2708c2023c6334035848e037415c402f8046016c0158005048e25b452181f3126a24541508add035e00cc4e8816502be11c2002c02300b600ac00b81eb0b9a0014478802f006a074c0718ab2806b07ac096803503d61514011802b000a016c2e6802f16bd00d6011802b000a016c2e6802f11e222fa002c005002e02e45528033001a07241c34005817200d456e88bf000a09f201ac0b9005607ac011805b0b9a0d6c006803507fe103c47e87e915ce2e441f1846107de) (ReplayFast.packedGroup 6 0x2e634385c3017224bc0a083710f71036e289872d042a033206bc5c305fa06bc3db824b072a16d206ac32b02b5003e004800e819f146449c40bd8d1624da051c08f15f50276004803b1605024e5b080a3012602f401d8b6a812702f4320851f014602745b480930a422d740298279064614bc10d8575169d02f603d80a281670024582803b16f1028e2918b248127148c592852116ba2d9c049809d8a2e2d8a049c51f16d2040c5b0408387f2143c1ab810680f70024581407981f602dc246836680df03ec008838280bf01a403f8b1501d100be11d85c5091a00bc31a80fb0fd2179c212830501d2106c03e806f00e2260402f40338ada00ca036cadd082629e2033c5170a2205fc14485af08b6155202dcb8100ae2e1200fc01f0849015e334856112b6047201ec511100500be2e68243052a07c2010c42d0b7e03541f04009801200844b18207189e0b741338511005e052c02b80390079015e004800116ba00bc004802104ce258c1038c4f05ba052c288843b00ae0a8435188bf060a074410d800100b62fcc07280e1003a1fa41ff82cb04f21acc5f58be30f120c5a02dc011025200bc004802104ce258c1038c4f05ba052c288843b00ae0a84351809c80af0c0415f8a14809b144c026405580022d42026c04d07f2085c60f85bf183a0f3c04a4033934a019a010cb4f004200bc0294021804200cc2888130806705340088021969e01b403c805700aa083418182fb0a221414281850100120004017814b0362016c12288bf0066269408285b9003a167c2ce841d004101e602b851100120004017805b00f101565a780570a220024000802f00b601b402a88bf00f30c74165827907120e34359865304462ac45b18b5d095a2da2036c02f00ae002400085110a0614044b882cb04f21acc5f5865315222a3406d816880ab016c02b85110a2614142818009000200bc0a58033003a107431f806d048a269402a835906da17c2036c05b00ae0024017831d07120e3410d899716d100ce02980330271016e02b8009005e1a8c53c88bf00022d7428280e316bd015e5a78009005e052c02b82b1000229e45b18b5d0656060c4d58b650b8a147c28680530ada038c0414057805e002402b8053005e016c56e831d005e2dac004841f07122ac45b4842d02ce14642e2846104b1016e53c8b67005e2dac0048529083e0b2c1598ab10d661b2c340805b16d208945fa87c517c605940b7816b0346051c0a281f3031a2f7c33483cb0502028c2bd405b80022d742e2816701c612345af4057836601361fc821703aa02c404a404986f60df45dc4027809231b200fc4f309ae127a004cb61003e002419e8027002a00bc0018245009a055402b814b18422da45588b6b00f62d9202bc019004d0136103850500f1009e5b08b5d003e00240138c41005e2d9c5b4810316c6014c4998165005e2dac10388e305b62b7410d80b303d1009e017814b0492009c00e403d80620a82013c2070dca08ec01382e9040e1b94299823b04860a9a013c011040e11a437285330476140c1218bf306c21da41af82c1081a01b426183730542064c4db401f96c22d3c017801f183e059410b8009007a2ac411181530e021bfc3b6871703c209fc18e83a9004e00545ae8409017a016a01ec2170a260024017801100322d7401e8b6901ae142c0da403d8a2608ac1618168804f29e4289814b148a04a41148027086a08ac3808c2102a1007e5a7802f003e014c0a5804d0a02140c2888b63059609f408e803d025a1acc3a386230022006461080db16b9013604d802f16d62d9c15a82cb071e129435484eb00ae2b745b4817b08c2037201cc30105fe084c0ca8a14803f002400f8b63005e05c401c824500062d74026832b00220c24558403982e208a41c382db0252088c303401f8a2200bc029841f1562004409481388013007c6208b61005e007c0a78009117e00e415a8c11183e072c10b814b16be272c3ca809507c6231c2bb4039969e00bc00f8009042e0b0c45f8513007200bc10b82c3183e05942898b6b16d21194112815300ae1bfc3b78717182607841f184ab063900e61de8b8280132d845af801f001200e460f814f0396085c0a5871d07c6272c04a4009969e2d7c00f803908ca085c522803f0012033c3b78763161d00e60178b6a8063081c28281ed01f61e54057880f17e5007e049801f16c2081c28281ef04fe00bc5af8b6716d6119422a401f812600c45b0802f117e2d7c2888039005e04bc5b18b6716d62d3c33483ad08ca0b9425286810ebe193c2a7864d0eda2b741b2827f05020f8c1f383e508c603ec2f383a90d76007c167813d027e1c344b3896102da06420bdc0fb184e179a04dc213032a0522049cb5f16c200bc5b5846516ce00c422a8b61005e2dac232809b04fe024c1038155028e05240f48b6902ca064c0ca826b02f60c141208ab0812709fc5b0802f169e0c7420f854f01f6249c55883e30156024a018c02f16be2d84522803116d505ee1a28540813b2d7c04d813880931ea45f9402f80921e1c0168049005e099c13c8be5040e313c10d85110f1e2d8a017c09d169e2d7c017802d00921724071851114f204c6008812c805f00bc04ec31f009100be024809d02ae052c2e481e5169e012404e834916d2055c5b1802f16cd0276024800116ba120413c8beb0b92)))) (q (q (ReplayFast.packedGroup 6 0x1245468137152501e6087875300b60ee4081406f936e0f043734057800a148c01780fb032a00c417d8337035e09c45f9404b8956278c13987db005e03ec02b89b70dce02341e0892701d20ce40de82bd03aa0bf41c8804b00c300240098b2480af00bc02b801300c2018e0048b2480af12ac4f1827301f6015c0028017027624bc482833705d614240b140578fb600bc25582c502f611844f18001003a02c40ea839100122ca4538822f164d00c614f80e0805f018c5af8031091a00bc633403180c62d7c01885c1010100c601884ab0f2a026422c84f109f20db41778ad6806302d407d8031015a01a40228047031a0d8c03c403183e602d40378031160602bc2f3892709ba22d40f885c716ce042407186c916d62d845b480570eb60f8c55880cb8156278a057c06f03ce0522040c20b010102b6493829501f603a407e8201060a05c4383807d070a224c0394099895625543ca40898112278a046c0ab01f626dc034804b01920bf4511408987c6015c59a408189561e5407881ec80f32d9c1e58b6a80eb2c0c071815f115901be0378b2480c70cf403c810100c501965958b3516662cbc2248aac80c70194031879501f618d45ff807503d901e603280630f2a03ec2e68c4f0c6a2ffc03ac26d06090196031879501f60c0c03a8065189d01d619e810100c607b4181879501f601960578bf280c70cf407d8201040a01e40328bff060a018c0b840658b96079c0b64063867a018c27b817680c70204046806301f603a407d816a80c70d8c19e8079010211845258089098e137426d892703c60cf403c8081011a01bc0b481f30062075c07d80cb11b602640088019005a2c0c08187510e9e1b1c3768063008a0634382406394e20cf40168075038e036c031806505b2044406e8b2b0dd21b440a886b50fe212dc11a8685143d022625a8493015a022203cc081011a01e2040c205040203ec0c085cd17fe0c140b8836313c60fdc478806f02d2082c59881f3067a00c41b78081008a06341988afb168e19a4098418193c606041028031097605cc373418193c60cf41058205040203ec08083fd17fe13ec182817f86de05c20b9c171033105be59587bf166905a619e80fb02d2040431a8bff02de0804105830502e205cc4f184bb07fa05de27d836e82e705a419e816f011a040431a80fb17fe08041828171015a02240bb84f7096a05ca0bbc0fb06de13d427d849302e705ac07440ad811a03ec0f185e7124e12d4056836f09f6236a0b8c0fb02e105be07d810117fe18d40f6879504da0c140b78171808e0734373416f81f604040b780e90dc612ac259849309ea0dba0b7c1ed0f2a09b42558459015a0322080c0fb0b9617040b681e7052a12ac3ca845907fa13c427c84b3097604043a5804682db03ec2f3892709ba124c27b84b313c605ae05588da82d300c40a1c5cd02922c0a03cc4ab11fa02c44ea406f8062023a017c3f301f600042468079016e1fa4017814280c312ac4f1827300de0e4462d82bd024900e6030817b0a2200e2036c0fb066e094413682690f2900a601480c88007000c0364165800612e20adc0030ab50556001830681ef000c07b4153800614f20a8c003094d0536001830e8297000c17c414980060d420a0c0030f0504fe001842a8273000c391413180061bc2096c003056d04ae00184fe824f000c1d7411d80060ad2087c0030565043600184c8820f000c1a5410380060d32076c003071903ae001853a81cf000c07640e380060b2a018c0fb040e00c40a38795029209dc4978295066e07a2070c0eb024e039a06ec3a11695036e06d8b4906fa2d2a06dc38106f62d32060c0030eed02e610182090b8e030460c80b903e1008e00180228183030412385c703f60abc0f840d9800609e206bc0fb09561e5422c83fd09e213e423d810101562702069c00302390346001827c80b30364068890300b23092068c74112ae18ea059c0030b9a02ca05fc0bf000902f61958a90817304ac171817513a102ce00483511605028e001889c80c3026c0bd405380060e1a01ec013025100d60598b26805b2c64594402b950e1e645ca402984e609dc0a3400380a600ac014855d0026001450e80030b92014a001cb610b4600b40018b5d0b4600a40168013000a157450e80530b8600f4320833d14f22d3c5b48061064e240c31381fd080e089c01a861080c3005c61b8ab103e6093a014c029014627c400d80a3005a00a4030800f1469028e016802900062d72030c02d048a000c0e2402980a600a400b802b805a003c5924029805a1e1c016800f0052023c592402996c600a4558840916c100a65b0802b0052168c558832b0aba1b744fe846101460434195802d169e2d9c0308a44814700b419589fd08c21b7c2ae86dd02522d3c5b3806182b62da44bd8b128057024c2d14029805a00ac28087870126286c0878029065610244f5873f0c4621f41958b0302e627cc296402b805600b405a800f01461cc459285e5004f05d40608a41040e0a44013402b805a02d4007800d00c22cb45568ad90abe0cac59780bd00562cac20089fd187a034a015c02b09160342030c12f011d002e29180050b86287406b80db00c206ac00580170171002e0028177001502e62e18a1d01ae036c343852301720bfc11e830b0d4e187414e866d08a219e4110848f0db5) (q (ReplayFast.packedGroup 6 0xe4c2df8001007e143c28b80830872114402085e30bf100fe04b800116ba014401f80a080a309bc0a94031809a023a002c04d00a200140184051802600c2025c07b15f500c658180f915ba2c945a78ab1007600c45b5404983f2246a00ec01d0625011e1b88906808b2af45d68baf00462e8a012c02502c501062df83f10bfe11441ee40398606019a018c287027d00be55f8001157500b61968052804b086c096401d97d6036200cc02f003226dc0378025003a00c43ca802d124e070c042803905f6029201cc031003226dc07d802d00de00bc012892703860214008825c8063011400c806f003a1b9c25a84fd090e0dba00ec019003a00bc03b80410062278c1fd80388063011c4938019006201da023c041004a006403b802f00ae06f2020c025003201dc022801d005e010409289e30d2a0af41fd8218808b009401780748083117c03b8049003a023c01780fb0776004403680190e0e07cc012806f0dce26dc2308385045a0d54092806b04fe06f41718c550c3e038c37b80410096277c5814041811e0192012c01900de1b9c01284b5016900e64c58c06804b03ec0748025005b006403786e7136e12ac3ca8077097613f408d8117010a0c0c064402581f603a400c8025005a278c018c273011900b62f3829301f603a400c806f0dce007401784bb005a08641fd84fd06de139c3da402d80320c0c603402581f603a400c8069136d006600e8c4d005e03ec012801901c20afc14f8333003203ec012802f0092007404780e104fe0afc14f809d00820d8c594802d006211844e084f100720dba020c039004a03ec46f4039804a012400e808f005e03ec00c80e1057e0a7c04e827f09ea27042308491165200b4018836302e500c6081875316461c545954019804a00c400c89c3008d006600e8039003a023c02881f3006200942d6818d005e03ec10c8305043e05c40e781171302006407d804109fa2774065404186c600745818049011e13e41da8045013a01045948a71001a2c6406d882d020d0116024802f00890146018804781561e52022c49302f500e6181819880630074047802f124e0afc14f809d1649009600880fb006203a4017892704ba11f42488049004a00e427d807f11b6011c1fe83b504221eec039403181f600c402f8044806300740478031160600ec59240418ad60102022c069008d0106049859e807300740bf89d88063046c024801d011e00bc01282c503e6063407d817b092601a40238591130201e44ec83fb0422073c4f1875d08be03cc07186f700b62c0a012c01d01f600445f9830305fe066200ec049005e03ec00e80250bce03a408c811304ba00c40c9892f053208343ca80770d56062c1fe80690976011a018c0250bce03ec00e80e9023200bc089825d052601243738707029e017c182820d013100960188025007213c4020836f0dcd010601c84dd124e12242798031003a0024024802f01f6065414f82fb0026004459488db17e60f8c0f9821702de2cc201cc01d01f600e427b84b30022236a01cc0390dce0074020807d004a00c4024849309fa01dc106872700a224ba01cc025006200e2020c025006203ec0238039896a0dba012c01d009203ec27c84fb00fe011c00883b511b600941fe87950d56307a018c01d01f600e4243803106d625d2018c03100730074009802f01f603a401c80710f6900c600e8013005e002407d8461092211ec27e807703e6085c59880410062011a020c01d0026002403b821716621244017804903e611841c28025006301a4493827f0101009607d8045003a0834497811905d601ca00ec049005e03ec0438041008a011c0ca817b003a12d427a836b0925007607d8041008e00bc0438045032a05ec25a819306de121c4c083bb003a03140128795124e0dc405d401d81f60104022802f010e06540bd80890092118400e803105f60cdc5f9813b05d6058c29380d10eda2d8407a8b5c8113002412d4041810e012401780fb015a0f04020814f016200e425a8099042602dc0448019015d02de0568087005e02c401c84b5139902c605683c1010e00bc07d808505fa0c0400b8030811302b4020814f0782021c024802f01f6035c1098089002e02be01882fd01090226056802f010e01040a7804901ae084c0bd8487130207cc0048b31003a031404440ad801205c404284f509f602b400b8b248103043c071875f0d96077c040408781f6021c05784f709f6237c05889c1016b12441b740b181f602bc27d88df09ee002401780c50f2a07cc00b836f0e8609fc07381df166d02be04380fb015a02bc09186e700de13f425d84b513c6023407440af818608343ca40ad809203ec46d89c109660ff410b8c1f0f2a09dc5f9408781f6122407484e70f6a021a040c64f1675017e27b84bb11b5012601780fb00921e1c24680b70381012e5a7813f0351012607d804b07ee0fcc024805f008a004c00883f9005e03ec0318079830e0bd203ac5e7057a05ea024c04900c601d2012c0ab022a00943ca407580960fcc1fb80fb0092021c27e806f031a000400e83eb00f21e540f9807480f300bc0558927057e312c14f405b8cb204ca02bc2fd180d012600b800507d6012c1fc83f307ee0f8c01780fb010e270427e846107ae01bc0ca805700620bec5f981f300f2012402d83b902550126000805b067e) (ReplayFast.packedGroup 5 0x9c28283dd08e611fc0068523006e0fcc07f4037801a15b41ae82c7077e0dfa013c48d08fe00342b6801f011e01344dd852306b6009c00b8005182e00cc17e8035006e013c3d9835c806f000426c81b7063624c45028a090ae627ea01ac00d0ada16942ce838b0b7100ce006856d002e007c291869704a616942ce816307161c3a013c159004300340d581af011e051448b82cd0515007e00685230b9a00fc00b801f046e00840478161037e00340008963040e099c04880950a0603941f980df0fd10086047801f046e08fc00b820712d6098c013401f802602fa006c03d001a00dc4b68c4f00662c940598036801b0084006801f008200d4591401f803e2c0c10d814c8083007c0a180351649007e01e851104ce00d4010800d003d00d601a8037804200345a74035846e00fc047803d0a3a0004288817918820162019c08f03fe0aba010c001004200dc01e82d7011e00860008b2700122c14010803300820152010c02100aa17140008b270012010a010c001164e0024582803516e600143d38021076e0f8c5ba86a9009100860b3842d007a0b24010403d807a0c7a019c00900022ddc0198b04807b01145818b6300c200f2025c03f002e00145a7404596c60e745b2404382922c12020c5cd029100fe1238a430172023a01bc00716a100ce112814c8063001c02a4025800200dc022401f80122c8a006c00b14f2007c006815f027208cc00c8128803f0024006c0071649002e0088004800f005c002c31f006200340478013000a05e401b89010b621f5c28880cf02fa03340d78a790b8a149c176862507fe068400383270536169c5b283810219001e0038b64800b2d8c01b8031007e00cc01f80370b8a003401880050496023c005809b182e05d4066400b806200dc01f800503ae003418f808f0b8a092c29380130002140c005801f03e604f41068213060a06ac012401f8b8a0064293801f0026041424c8a5101a20ffc3a38315062e02f41bd811e800b03bc002403f801a0c7c009803d94f2027c5b240379562003418f808f00622da4113840f006e056c0f98c15028e05740ac80e302aa03b4364867b04fe02a408482f0806f003418f803700262ac45b4808f0a22144c207822700a603645f589930b3202a402e8a8101aa2a4201bc31f15622da4207822701b22fac4c980a7062900c61148031007a0032018c0a3063d003e085898e801b2c94006800f1562075c018831d027d00c61118009091a2c0c07582a916cd0036558803f00c6012c018800d00a6010c01b801915b100fe5588b290063088c0a6807a800b0134018804b000a0aa424181d507fe00641fc804d16be))) (q (ReplayFast.packedGroup 4 0xe040a04003800600045b04003825e023c08e8c11164a00ec0978b6b000a2b740af8003002a00445ae819f15610016592801902962912000c001000e002c003818f000a001c52280190466054a002c00514f1002e07186f70269001e58180090001001600080091606002c5a785cd02920006592804b003e023c026800d000214440ab8179002600e40038017122e008433987d7059a006402382e7000a2ae4575831d14f22e842018b9c800f007c0098007025200b2000c01f0002005c0028b93003e003c3c38013002e001400e8024801f005c00f808f009a0014007800100462eac5d48ba7174a18a433480d30c96176c2ec81f307c60f7c1ed80950a0a114c0144023803e023c0268005001e2d6400280d10056009c0118ac280571d1c0028001158224c44b24027800a034c32580d10c52009c56281650cd20ffc34885d8804f1d1c00280011252259200ec01f01a21d1c000833d126200aa007c01f08c2003c0098017004a00741178a78803b007c018400f803a0ffc246847f000e000418d801f002624c400b812101820a8c006857f00020f24045802f14f2003c2ac401d803e1234151847308fe0034009808f0a4600041e480270342005c01b800502420dd407f893106360fcc063803305fa00d448f801d011600bc10e898e804f) (q (ReplayFast.packedGroup 2 0xcac0018b0300122c9406c8beb13d607f2003c00301122c0a002cb630006001403d8b24800b0014047851116ca004c53c800716d2006c1a4801716ba2dac5588409116203dc5af4007811e05e460f8007169e2d9c0fe80d10eda102c11381270f8e17540964007854a023a002c0171562006c5ae801314f2) (ReplayFast.packedGroup 0 0x22d840038b5d000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21948 : (runProg 6 (evenMask 217) (s21948,get4 s21948 0) p21948).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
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
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h4 h9 h21 h34 h50 h51 h57 h67 h74 h85 h98 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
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
  have u68 := (R u4 Z141 4)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u16 := (R (R (R (R Z6453 u21 21) u34 34) u85 85) u98 98)
  have u80 := (R (R (R (R Z6454 u21 21) u34 34) u85 85) u98 98)
  have u64 := (R (R (R (R Z6455 u21 21) u34 34) u85 85) u98 98)
  have u128 := (R (R (R (R Z6456 u21 21) u34 34) u85 85) u98 98)
  have u54 := (R (R (R (R (R Z7647 u21 21) u34 34) u85 85) u98 98) u118 118)
  have good : Claims4 f s21948 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4047,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u74 Z1336 74),Z5545,(R u74 Z1336 74),(R u74 Z1336 74)⟩,Z2193,Z2997⟩,⟨⟨Z395,Z4691,Z395,Z395⟩,⟨Z1473,(R (R Z7115 u21 21) u85 85),Z1473,Z1473⟩,Z2333,(R Z3234 u64 64)⟩,⟨⟨Z706,Z4979,Z706,Z706⟩,⟨(R u96 Z1649 96),(R (R Z7501 u21 21) u85 85),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u113 Z2506 113),Z3505⟩,⟨⟨Z1030,Z5205,Z1030,Z1030⟩,⟨Z1996,(R (R Z7664 u21 21) u85 85),Z1996,Z1996⟩,Z2795,Z3735⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4223,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1372,Z5710,Z1372,Z1372⟩,Z2225,Z3049⟩,⟨⟨Z531,Z4907,Z531,Z531⟩,⟨(R Z1516 u85 85),Z7169,(R Z1516 u85 85),(R Z1516 u85 85)⟩,(R u48 Z2349 48),Z3319⟩,⟨⟨(R Z772 u80 80),Z5006,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u67 Z1809 67),Z7566,(R u67 Z1809 67),(R u67 Z1809 67)⟩,(R u113 Z2613 113),Z3566⟩,⟨⟨Z1148,Z5317,Z1148,Z1148⟩,⟨Z2026,(R (R Z7696 u34 34) u98 98),Z2026,Z2026⟩,Z2837,Z3793⟩⟩,⟨⟨⟨Z289,Z4379,Z289,Z289⟩,⟨Z1398,Z6969,Z1398,Z1398⟩,(R u48 Z2247 48),Z3105⟩,⟨⟨(R (R Z588 u10 10) u16 16),Z4934,(R (R Z588 u10 10) u16 16),(R (R Z588 u10 10) u16 16)⟩,⟨(R u96 Z1548 96),Z7347,(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2388 112),Z3351⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5034,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1885,(R (R Z7590 u34 34) u98 98),Z1885,Z1885⟩,Z2667,Z3644⟩,⟨⟨(R u32 Z1212 32),Z5357,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2071 112),(R (R Z7742 u34 34) u98 98),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u113 Z2928 113),Z3849⟩⟩,⟨⟨⟨Z320,Z4523,Z320,Z320⟩,⟨(R u32 Z1420 32),(R (R Z7072 u34 34) u98 98),(R u32 Z1420 32),(R u32 Z1420 32)⟩,Z2295,Z3153⟩,⟨⟨Z647,Z4952,Z647,Z647⟩,⟨(R u96 Z1601 96),(R (R Z7428 u21 21) u85 85),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2433 112),Z3452⟩,⟨⟨(R u67 Z979 67),Z5086,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R (R (R Z7645 u21 21) u34 34) u85 85) u98 98),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,(R u54 (R u49 Z2686 49) 54),Z3683⟩,⟨⟨(R (R Z1280 u9 9) u57 57),Z5390,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,(R (R Z2135 u73 73) u97 97),Z2978,Z3873⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),Z4109,(R (R (R u1 Z18 1) u3 3) u9 9),(R (R (R u1 Z18 1) u3 3) u9 9)⟩,⟨Z1342,Z5549,Z1342,Z1342⟩,Z2204,Z3006⟩,⟨⟨(R u74 Z497 74),Z4721,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R Z1488 u21 21),Z7122,(R Z1488 u21 21),(R Z1488 u21 21)⟩,Z2337,Z3250⟩,⟨⟨Z724,Z4991,Z724,Z724⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7508 u21 21) u85 85),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2512 113),Z3530⟩,⟨⟨(R Z1040 u68 68),Z5225,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z2004,(R (R Z7674 u21 21) u85 85),Z2004,Z2004⟩,(R Z2810 u51 51),Z3759⟩⟩,⟨⟨⟨(R u4 Z160 4),Z4237,(R u4 Z160 4),(R u4 Z160 4)⟩,⟨Z1377,Z5715,Z1377,Z1377⟩,Z2229,Z3054⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4922,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1520 32),(R (R Z7308 u21 21) u85 85),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u48 Z2360 48),Z3323⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5015,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1824,(R (R Z7570 u21 21) u85 85),Z1824,Z1824⟩,Z2628,Z3577⟩,⟨⟨(R Z1170 u21 21),Z5330,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2030,Z7703,Z2030,Z2030⟩,(R u54 Z2841 54),Z3810⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4395,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1402,(R (R Z6976 u21 21) u85 85),Z1402,Z1402⟩,(R u48 Z2254 48),Z3115⟩,⟨⟨(R (R Z616 u68 68) u80 80),Z4939,(R (R Z616 u68 68) u80 80),(R (R Z616 u68 68) u80 80)⟩,⟨(R u96 Z1558 96),(R (R Z7354 u34 34) u98 98),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u48 Z2402 48),Z3385⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5044,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1893,Z7597,Z1893,Z1893⟩,Z2671,Z3651⟩,⟨⟨(R u96 Z1236 96),Z5363,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2083,(R (R Z7748 u34 34) u98 98),Z2083,Z2083⟩,(R u113 Z2936 113),Z3856⟩⟩,⟨⟨⟨(R u67 Z331 67),Z4547,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨(R u96 Z1440 96),Z7091,(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2314,(R u54 Z3163 54)⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4966,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1605 96),(R (R Z7433 u21 21) u85 85),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2437 112),Z3463⟩,⟨⟨Z993,Z5128,Z993,Z993⟩,⟨(R Z1946 u34 34),(R (R (R (R Z7650 u21 21) u34 34) u85 85) u98 98),(R Z1946 u34 34),(R Z1946 u34 34)⟩,(R u49 Z2698 49),Z3701⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z5405,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,(R Z2157 u34 34),Z2985,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4187,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨(R u74 Z1349 74),Z5612,(R u74 Z1349 74),(R u74 Z1349 74)⟩,Z2210,(R (R Z3023 u51 51) u57 57)⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4731,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1499,(R (R Z7131 u34 34) u98 98),Z1499,Z1499⟩,Z2341,Z3255⟩,⟨⟨(R Z747 u16 16),Z4995,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1787 u3 3),(R (R Z7522 u34 34) u98 98),(R Z1787 u3 3),(R Z1787 u3 3)⟩,(R u113 Z2552 113),Z3540⟩,⟨⟨(R Z1116 u21 21),Z5266,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z2014,(R (R Z7687 u21 21) u85 85),Z2014,Z2014⟩,Z2820,Z3763⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4247,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1382,(R (R Z6934 u21 21) u85 85),Z1382,Z1382⟩,Z2236,Z3080⟩,⟨⟨(R u67 Z547 67),Z4926,(R u67 Z547 67),(R u67 Z547 67)⟩,⟨(R u32 Z1530 32),(R (R (R (R Z7333 u21 21) u34 34) u85 85) u98 98),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u48 Z2364 48),Z3327⟩,⟨⟨Z897,Z5019,Z897,Z897⟩,⟨Z1852,(R (R Z7575 u21 21) u85 85),Z1852,Z1852⟩,(R (R Z2650 u50 50) u51 51),Z3614⟩,⟨⟨(R Z1195 u85 85),Z5345,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u48 Z2044 48),Z7729,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z2876,Z3821⟩⟩,⟨⟨⟨Z303,Z4411,Z303,Z303⟩,⟨Z1407,Z6990,Z1407,Z1407⟩,(R u112 Z2274 112),(R Z3131 u57 57)⟩,⟨⟨Z632,Z4943,Z632,Z632⟩,⟨Z1572,(R (R Z7360 u34 34) u98 98),Z1572,Z1572⟩,(R u48 Z2407 48),Z3428⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5063,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1899,(R (R Z7634 u21 21) u85 85),Z1899,Z1899⟩,Z2675,Z3663⟩,⟨⟨(R u96 Z1244 96),Z5368,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R Z7757 u34 34) u98 98),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,Z2958,Z3860⟩⟩,⟨⟨⟨(R u67 Z344 67),Z4587,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨(R u96 Z1450 96),(R (R Z7095 u21 21) u85 85),(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2319,(R (R Z3205 u118 118) u128 128)⟩,⟨⟨(R (R Z692 u10 10) u16 16),Z4970,(R (R Z692 u10 10) u16 16),(R (R Z692 u10 10) u16 16)⟩,⟨Z1624,(R (R Z7444 u34 34) u98 98),Z1624,Z1624⟩,(R u112 Z2472 112),Z3491⟩,⟨⟨(R u4 Z999 4),Z5193,(R u4 Z999 4),(R u4 Z999 4)⟩,⟨(R Z1974 u118 118),(R (R Z7654 u21 21) u85 85),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u54 Z2738 54),Z3708⟩,⟨⟨(R (R Z1306 u73 73) u81 81),Z5467,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,Z2165,Z2989,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4205,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨Z1355,Z5667,Z1355,Z1355⟩,Z2217,Z3038⟩,⟨⟨Z512,Z4774,Z512,Z512⟩,⟨Z1508,(R (R Z7136 u34 34) u98 98),Z1508,Z1508⟩,Z2345,(R Z3261 u128 128)⟩,⟨⟨Z764,Z5000,Z764,Z764⟩,⟨Z1796,(R (R Z7528 u34 34) u98 98),Z1796,Z1796⟩,(R u113 Z2603 113),Z3560⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z5271,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z2018,(R (R Z7691 u34 34) u98 98),Z2018,Z2018⟩,Z2833,Z3769⟩⟩,⟨⟨⟨Z247,Z4311,Z247,Z247⟩,⟨Z1389,Z6956,Z1389,Z1389⟩,Z2240,(R Z3099 u128 128)⟩,⟨⟨Z557,Z4930,Z557,Z557⟩,⟨(R u32 Z1534 32),(R (R Z7343 u34 34) u98 98),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2378 112),Z3335⟩,⟨⟨(R Z908 u50 50),Z5030,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R Z1869 u68 68),Z7582,(R Z1869 u68 68),(R Z1869 u68 68)⟩,Z2663,Z3618⟩,⟨⟨Z1199,Z5351,Z1199,Z1199⟩,⟨(R u112 Z2064 112),(R (R Z7737 u34 34) u98 98),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R (R Z2892 u118 118) u128 128),Z3830⟩⟩,⟨⟨⟨Z310,Z4467,Z310,Z310⟩,⟨Z1412,Z7062,Z1412,Z1412⟩,(R u112 Z2281 112),Z3143⟩,⟨⟨(R Z639 u9 9),Z4947,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1580 32),(R (R Z7411 u21 21) u85 85),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u112 Z2429 112),Z3443⟩,⟨⟨(R u67 Z968 67),Z5078,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨(R Z1918 u97 97),(R (R Z7641 u21 21) u85 85),(R Z1918 u97 97),(R Z1918 u97 97)⟩,Z2679,Z3672⟩,⟨⟨Z1255,Z5376,Z1255,Z1255⟩,⟨(R Z2130 u97 97),Z7839,(R Z2130 u97 97),(R Z2130 u97 97)⟩,(R (R Z2967 u50 50) u57 57),Z3867⟩⟩,⟨⟨⟨(R u4 Z359 4),Z4661,(R u4 Z359 4),(R u4 Z359 4)⟩,⟨(R u96 Z1457 96),(R (R (R (R Z7108 u21 21) u34 34) u85 85) u98 98),(R u96 Z1457 96),(R u96 Z1457 96)⟩,Z2329,(R (R Z3210 u118 118) u128 128)⟩,⟨⟨(R (R Z697 u10 10) u16 16),Z4974,(R (R Z697 u10 10) u16 16),(R (R Z697 u10 10) u16 16)⟩,⟨(R u96 Z1643 96),(R (R Z7451 u34 34) u98 98),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u112 Z2478 112),Z3498⟩,⟨⟨Z1019,Z5198,Z1019,Z1019⟩,⟨Z1989,(R (R Z7659 u21 21) u85 85),Z1989,Z1989⟩,(R u54 (R Z2755 u50 50) 54),Z3719⟩,⟨⟨Z1316,Z5541,Z1316,Z1316⟩,(R u74 Z2172 74),Z2993,Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4053,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1338,Z5546,Z1338,Z1338⟩,Z2198,Z2998⟩,⟨⟨(R Z403 u80 80),Z4697,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1478,(R (R Z7116 u21 21) u85 85),Z1478,Z1478⟩,Z2334,(R Z3235 u64 64)⟩,⟨⟨(R u74 Z714 74),Z4981,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1652 96),(R (R (R (R Z7502 u21 21) u34 34) u85 85) u98 98),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u113 Z2507 113),Z3506⟩,⟨⟨(R Z1036 u68 68),Z5212,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1997,(R (R Z7665 u21 21) u85 85),Z1997,Z1997⟩,Z2796,Z3739⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4227,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1374,Z5711,Z1374,Z1374⟩,Z2226,Z3050⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4911,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R Z1517 u85 85),Z7170,(R Z1517 u85 85),(R Z1517 u85 85)⟩,(R u48 Z2351 48),Z3320⟩,⟨⟨(R Z773 u80 80),Z5012,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u67 Z1811 67),(R (R Z7567 u21 21) u85 85),(R u67 Z1811 67),(R u67 Z1811 67)⟩,(R u113 Z2614 113),Z3569⟩,⟨⟨Z1165,Z5319,Z1165,Z1165⟩,⟨Z2027,Z7697,Z2027,Z2027⟩,Z2838,Z3794⟩⟩,⟨⟨⟨Z293,Z4383,Z293,Z293⟩,⟨Z1399,(R (R Z6971 u21 21) u85 85),Z1399,Z1399⟩,(R u48 Z2248 48),Z3108⟩,⟨⟨(R u74 Z594 74),Z4935,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u96 Z1549 96),Z7350,(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2389 112),Z3357⟩,⟨⟨(R Z931 u81 81),Z5035,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1886,(R (R Z7591 u34 34) u98 98),Z1886,Z1886⟩,Z2668,Z3645⟩,⟨⟨(R u96 Z1229 96),Z5358,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2073 112),(R (R Z7744 u34 34) u98 98),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u113 Z2930 113),Z3852⟩⟩,⟨⟨⟨(R Z322 u3 3),Z4531,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u32 Z1425 32),(R (R Z7083 u21 21) u85 85),(R u32 Z1425 32),(R u32 Z1425 32)⟩,Z2306,Z3156⟩,⟨⟨Z648,Z4956,Z648,Z648⟩,⟨(R u96 Z1602 96),(R (R Z7430 u21 21) u85 85),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u112 Z2434 112),Z3454⟩,⟨⟨(R Z984 u81 81),Z5087,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1924,(R (R (R (R Z7646 u21 21) u34 34) u85 85) u98 98),Z1924,Z1924⟩,(R u54 (R u49 Z2687 49) 54),Z3684⟩,⟨⟨Z1281,Z5394,Z1281,Z1281⟩,Z2136,Z2979,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4119,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u74 Z1343 74),Z5588,(R u74 Z1343 74),(R u74 Z1343 74)⟩,Z2205,Z3009⟩,⟨⟨(R u74 Z498 74),Z4723,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1489,Z7124,Z1489,Z1489⟩,Z2338,Z3251⟩,⟨⟨Z735,Z4992,Z735,Z735⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7510 u21 21) u85 85),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2515 113),Z3531⟩,⟨⟨(R Z1041 u68 68),Z5237,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z2006,(R (R Z7683 u21 21) u85 85),Z2006,Z2006⟩,(R Z2813 u51 51),Z3760⟩⟩,⟨⟨⟨(R u4 Z161 4),Z4239,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨Z1379,Z5776,Z1379,Z1379⟩,Z2230,(R Z3073 u64 64)⟩,⟨⟨(R u67 Z543 67),Z4923,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨(R u32 Z1521 32),Z7311,(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u48 Z2361 48),Z3324⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5016,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u4 Z1828 4),(R (R Z7571 u21 21) u85 85),(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2645,Z3579⟩,⟨⟨Z1181,Z5340,Z1181,Z1181⟩,⟨(R u48 Z2035 48),Z7704,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u54 Z2852 54),Z3813⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4399,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1404,(R (R Z6979 u21 21) u85 85),Z1404,Z1404⟩,(R u48 Z2260 48),Z3121⟩,⟨⟨Z618,Z4940,Z618,Z618⟩,⟨(R u96 Z1559 96),(R (R Z7355 u34 34) u98 98),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u48 Z2403 48),Z3422⟩,⟨⟨Z936,Z5046,Z936,Z936⟩,⟨Z1894,Z7601,Z1894,Z1894⟩,Z2672,Z3654⟩,⟨⟨(R u96 Z1238 96),Z5365,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2084,(R (R Z7750 u34 34) u98 98),Z2084,Z2084⟩,(R u113 Z2937 113),Z3857⟩⟩,⟨⟨⟨(R u67 Z332 67),Z4551,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨(R u96 Z1444 96),Z7092,(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2315,(R u54 Z3166 54)⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4967,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1606 96),(R (R Z7434 u34 34) u98 98),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u48 Z2456 48),Z3465⟩,⟨⟨(R u4 Z995 4),Z5138,(R u4 Z995 4),(R u4 Z995 4)⟩,⟨Z1954,(R (R (R (R Z7651 u21 21) u34 34) u85 85) u98 98),Z1954,Z1954⟩,(R u113 Z2718 113),Z3703⟩,⟨⟨(R Z1302 u81 81),Z5410,(R Z1302 u81 81),(R Z1302 u81 81)⟩,(R (R Z2158 u10 10) u34 34),Z2986,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4197,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨(R u74 Z1350 74),Z5653,(R u74 Z1350 74),(R u74 Z1350 74)⟩,Z2211,(R (R Z3025 u51 51) u57 57)⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4734,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1502,(R (R Z7133 u34 34) u98 98),Z1502,Z1502⟩,Z2342,(R Z3258 u128 128)⟩,⟨⟨Z761,Z4996,Z761,Z761⟩,⟨(R (R Z1788 u3 3) u51 51),(R (R Z7524 u34 34) u98 98),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,(R u113 Z2557 113),Z3555⟩,⟨⟨Z1133,Z5268,Z1133,Z1133⟩,⟨Z2015,(R (R Z7688 u34 34) u98 98),Z2015,Z2015⟩,Z2821,Z3764⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4249,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1385,(R (R Z6936 u34 34) u98 98),Z1385,Z1385⟩,Z2237,Z3086⟩,⟨⟨Z548,Z4927,Z548,Z548⟩,⟨(R u32 Z1531 32),(R (R Z7335 u21 21) u85 85),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2375 112),Z3328⟩,⟨⟨(R Z905 u50 50),Z5020,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R (R Z1866 u68 68) u98 98),(R (R Z7576 u21 21) u85 85),(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,(R (R Z2651 u50 50) u51 51),Z3615⟩,⟨⟨(R Z1196 u85 85),Z5346,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u48 Z2047 48),(R (R Z7733 u34 34) u98 98),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R (R Z2888 u118 118) u128 128),Z3823⟩⟩,⟨⟨⟨Z304,Z4415,Z304,Z304⟩,⟨Z1409,(R (R Z6999 u34 34) u98 98),Z1409,Z1409⟩,(R u112 Z2275 112),Z3138⟩,⟨⟨Z633,Z4944,Z633,Z633⟩,⟨(R u32 Z1573 32),(R (R Z7399 u21 21) u85 85),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u48 Z2408 48),Z3430⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5074,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1900,(R (R Z7635 u21 21) u85 85),Z1900,Z1900⟩,Z2676,Z3665⟩,⟨⟨(R u96 Z1245 96),Z5373,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2110,(R (R Z7763 u34 34) u98 98),Z2110,Z2110⟩,Z2959,Z3861⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4627,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1451 96),(R (R Z7097 u34 34) u98 98),(R u96 Z1451 96),(R u96 Z1451 96)⟩,Z2326,(R (R Z3206 u118 118) u128 128)⟩,⟨⟨(R (R Z693 u10 10) u16 16),Z4971,(R (R Z693 u10 10) u16 16),(R (R Z693 u10 10) u16 16)⟩,⟨(R u32 Z1627 32),(R (R Z7446 u34 34) u98 98),(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u112 Z2473 112),Z3493⟩,⟨⟨(R u4 Z1005 4),Z5195,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨(R (R Z1976 u98 98) u118 118),(R (R Z7656 u21 21) u85 85),(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,(R u54 Z2748 54),Z3710⟩,⟨⟨Z1307,Z5511,Z1307,Z1307⟩,(R u74 Z2166 74),Z2990,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z4211,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨Z1360,Z5669,Z1360,Z1360⟩,Z2218,Z3046⟩,⟨⟨Z518,Z4778,Z518,Z518⟩,⟨Z1511,Z7151,Z1511,Z1511⟩,Z2346,(R Z3262 u128 128)⟩,⟨⟨Z765,Z5001,Z765,Z765⟩,⟨(R u67 Z1798 67),(R (R Z7529 u34 34) u98 98),(R u67 Z1798 67),(R u67 Z1798 67)⟩,(R u113 Z2604 113),Z3561⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z5272,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z2019,(R (R Z7693 u34 34) u98 98),Z2019,Z2019⟩,Z2834,Z3771⟩⟩,⟨⟨⟨Z272,Z4315,Z272,Z272⟩,⟨Z1390,Z6957,Z1390,Z1390⟩,Z2241,(R Z3101 u128 128)⟩,⟨⟨(R Z561 u73 73),Z4931,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u32 Z1535 32),Z7344,(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2385 112),Z3337⟩,⟨⟨Z920,Z5031,Z920,Z920⟩,⟨(R (R Z1870 u68 68) u98 98),Z7587,(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,Z2664,Z3619⟩,⟨⟨(R Z1200 u85 85),Z5353,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u112 Z2065 112),(R (R Z7738 u34 34) u98 98),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u113 Z2921 113),Z3842⟩⟩,⟨⟨⟨Z314,Z4471,Z314,Z314⟩,⟨Z1413,Z7065,Z1413,Z1413⟩,(R u112 Z2285 112),Z3145⟩,⟨⟨(R Z640 u9 9),Z4949,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1581 32),(R (R Z7413 u34 34) u98 98),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u112 Z2430 112),Z3445⟩,⟨⟨Z969,Z5080,Z969,Z969⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z7642 u21 21) u85 85),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,Z2680,Z3675⟩,⟨⟨(R Z1275 u9 9),Z5377,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R (R Z2131 u73 73) u97 97),Z7850,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,(R (R Z2968 u50 50) u57 57),Z3868⟩⟩,⟨⟨⟨(R u4 Z360 4),Z4671,(R u4 Z360 4),(R u4 Z360 4)⟩,⟨(R u96 Z1458 96),(R (R Z7110 u21 21) u85 85),(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2330,Z3211⟩,⟨⟨(R u74 Z702 74),Z4975,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1644 96),(R (R Z7489 u21 21) u85 85),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u112 Z2481 112),Z3500⟩,⟨⟨Z1022,Z5199,Z1022,Z1022⟩,⟨Z1990,(R (R Z7660 u21 21) u85 85),Z1990,Z1990⟩,(R u54 (R Z2756 u50 50) 54),Z3721⟩,⟨⟨(R Z1328 u10 10),Z5542,(R Z1328 u10 10),(R Z1328 u10 10)⟩,(R u74 Z2178 74),Z2994,Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4067,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u74 Z1339 74),Z5547,(R u74 Z1339 74),(R u74 Z1339 74)⟩,Z2202,Z2999⟩,⟨⟨(R (R Z404 u68 68) u80 80),Z4707,(R (R Z404 u68 68) u80 80),(R (R Z404 u68 68) u80 80)⟩,⟨Z1479,(R (R Z7117 u21 21) u85 85),Z1479,Z1479⟩,Z2335,(R Z3236 u64 64)⟩,⟨⟨(R u74 Z715 74),Z4983,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R Z7503 u21 21) u85 85),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,(R u113 Z2508 113),Z3527⟩,⟨⟨(R Z1038 u68 68),Z5223,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1998,(R (R Z7666 u21 21) u85 85),Z1998,Z1998⟩,Z2797,Z3756⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4229,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1375,Z5712,Z1375,Z1375⟩,Z2227,Z3051⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4913,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R Z1518 u85 85),(R (R Z7295 u21 21) u85 85),(R Z1518 u85 85),(R Z1518 u85 85)⟩,(R u48 Z2352 48),Z3321⟩,⟨⟨(R Z774 u80 80),Z5013,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1812 u97 97),(R (R (R (R Z7568 u21 21) u34 34) u85 85) u98 98),(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R u113 Z2615 113),Z3572⟩,⟨⟨Z1167,Z5327,Z1167,Z1167⟩,⟨Z2028,Z7699,Z2028,Z2028⟩,Z2839,Z3799⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4387,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1400,(R (R (R (R Z6972 u21 21) u34 34) u85 85) u98 98),Z1400,Z1400⟩,(R u48 Z2249 48),Z3109⟩,⟨⟨(R u74 Z595 74),Z4936,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u96 Z1556 96),Z7352,(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2390 112),Z3372⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5036,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1887,(R (R Z7595 u34 34) u98 98),Z1887,Z1887⟩,Z2669,Z3647⟩,⟨⟨(R u96 Z1232 96),Z5360,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2074 112),(R (R Z7745 u34 34) u98 98),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u113 Z2933 113),Z3854⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4535,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1426 32),Z7084,(R u32 Z1426 32),(R u32 Z1426 32)⟩,Z2312,Z3157⟩,⟨⟨Z654,Z4958,Z654,Z654⟩,⟨(R u96 Z1603 96),(R (R Z7431 u21 21) u85 85),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2435 112),Z3455⟩,⟨⟨Z989,Z5092,Z989,Z989⟩,⟨(R u54 Z1927 54),(R (R (R (R Z7648 u21 21) u34 34) u85 85) u98 98),(R u54 Z1927 54),(R u54 Z1927 54)⟩,(R u49 Z2692 49),Z3686⟩,⟨⟨Z1284,Z5397,Z1284,Z1284⟩,Z2139,Z2982,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4159,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u74 Z1347 74),Z5610,(R u74 Z1347 74),(R u74 Z1347 74)⟩,Z2208,Z3018⟩,⟨⟨(R u74 Z501 74),Z4725,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R Z1490 u21 21),(R (R Z7128 u34 34) u98 98),(R Z1490 u21 21),(R Z1490 u21 21)⟩,Z2339,Z3252⟩,⟨⟨Z741,Z4993,Z741,Z741⟩,⟨Z1765,(R (R Z7511 u21 21) u85 85),Z1765,Z1765⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3533⟩,⟨⟨Z1095,Z5252,Z1095,Z1095⟩,⟨Z2007,(R (R Z7684 u21 21) u85 85),Z2007,Z2007⟩,Z2816,Z3761⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z4241,(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨Z1380,(R (R Z6889 u21 21) u85 85),Z1380,Z1380⟩,Z2231,(R Z3075 u64 64)⟩,⟨⟨Z544,Z4924,Z544,Z544⟩,⟨(R u32 Z1522 32),(R (R Z7320 u21 21) u85 85),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u48 Z2362 48),Z3325⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5017,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1839 u34 34),(R (R Z7572 u21 21) u85 85),(R Z1839 u34 34),(R Z1839 u34 34)⟩,Z2647,Z3589⟩,⟨⟨Z1184,Z5342,Z1184,Z1184⟩,⟨(R u48 Z2038 48),Z7706,(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R Z2865 u64 64),Z3817⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4403,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1405,(R (R Z6980 u21 21) u85 85),Z1405,Z1405⟩,(R u112 Z2269 112),(R Z3126 u57 57)⟩,⟨⟨Z622,Z4941,Z622,Z622⟩,⟨(R u96 Z1560 96),(R (R Z7356 u34 34) u98 98),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u48 Z2404 48),Z3424⟩,⟨⟨Z941,Z5049,Z941,Z941⟩,⟨Z1896,Z7608,Z1896,Z1896⟩,Z2673,Z3656⟩,⟨⟨(R u96 Z1241 96),Z5366,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R Z7751 u34 34) u98 98),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,(R u113 Z2939 113),Z3858⟩⟩,⟨⟨⟨(R u67 Z333 67),Z4559,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨(R u96 Z1445 96),Z7093,(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2316,(R Z3181 u64 64)⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4968,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1607 96),Z7435,(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u48 Z2461 48),Z3488⟩,⟨⟨Z996,Z5151,Z996,Z996⟩,⟨Z1959,(R (R Z7652 u21 21) u85 85),Z1959,Z1959⟩,(R u113 Z2719 113),Z3704⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z5454,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,(R (R Z2161 u10 10) u34 34),Z2987,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z4199,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨Z1351,Z5665,Z1351,Z1351⟩,Z2212,Z3031⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4737,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1504,(R (R Z7134 u34 34) u98 98),Z1504,Z1504⟩,Z2343,(R Z3259 u128 128)⟩,⟨⟨Z762,Z4997,Z762,Z762⟩,⟨(R (R Z1789 u3 3) u51 51),(R (R Z7525 u34 34) u98 98),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,(R (R Z2574 u98 98) u118 118),Z3557⟩,⟨⟨Z1138,Z5269,Z1138,Z1138⟩,⟨Z2016,(R (R Z7689 u34 34) u98 98),Z2016,Z2016⟩,Z2827,Z3765⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4251,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1386,(R (R Z6947 u21 21) u85 85),Z1386,Z1386⟩,Z2238,Z3087⟩,⟨⟨(R u67 Z555 67),Z4928,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨(R u32 Z1532 32),(R (R Z7339 u21 21) u85 85),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2376 112),Z3331⟩,⟨⟨(R Z906 u50 50),Z5021,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R (R Z1867 u68 68) u98 98),(R (R Z7577 u21 21) u85 85),(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,(R (R Z2652 u50 50) u51 51),Z3616⟩,⟨⟨(R Z1197 u85 85),Z5347,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u112 Z2058 112),(R (R Z7734 u34 34) u98 98),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R (R Z2890 u118 118) u128 128),Z3826⟩⟩,⟨⟨⟨Z308,Z4419,Z308,Z308⟩,⟨Z1410,Z7055,Z1410,Z1410⟩,(R u112 Z2279 112),Z3139⟩,⟨⟨Z634,Z4945,Z634,Z634⟩,⟨(R u32 Z1576 32),(R (R Z7401 u34 34) u98 98),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u48 Z2409 48),Z3432⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5075,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1905,(R (R Z7637 u21 21) u85 85),Z1905,Z1905⟩,Z2677,Z3666⟩,⟨⟨(R u96 Z1247 96),Z5374,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2112,(R (R Z7767 u34 34) u98 98),Z2112,Z2112⟩,Z2962,Z3864⟩⟩,⟨⟨⟨Z353,Z4639,Z353,Z353⟩,⟨(R u96 Z1452 96),Z7105,(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2327,(R Z3207 u128 128)⟩,⟨⟨(R (R Z694 u10 10) u16 16),Z4972,(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,⟨(R u32 Z1632 32),(R (R Z7449 u34 34) u98 98),(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R u112 Z2474 112),Z3495⟩,⟨⟨Z1016,Z5196,Z1016,Z1016⟩,⟨Z1977,(R (R Z7657 u21 21) u85 85),Z1977,Z1977⟩,(R u54 Z2750 54),Z3712⟩,⟨⟨Z1311,Z5521,Z1311,Z1311⟩,Z2168,Z2991,Z3983⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u68 68),Z4213,(R (R u67 Z139 67) u68 68),(R (R u67 Z139 67) u68 68)⟩,⟨Z1363,Z5671,Z1363,Z1363⟩,Z2219,Z3047⟩,⟨⟨Z519,Z4904,Z519,Z519⟩,⟨(R Z1513 u85 85),Z7160,(R Z1513 u85 85),(R Z1513 u85 85)⟩,Z2347,Z3317⟩,⟨⟨Z766,Z5002,Z766,Z766⟩,⟨(R u67 Z1800 67),(R (R Z7530 u34 34) u98 98),(R u67 Z1800 67),(R u67 Z1800 67)⟩,(R u113 Z2605 113),Z3563⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5274,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2020,(R (R Z7694 u34 34) u98 98),Z2020,Z2020⟩,Z2835,Z3773⟩⟩,⟨⟨⟨Z287,Z4339,Z287,Z287⟩,⟨Z1395,(R (R Z6959 u21 21) u85 85),Z1395,Z1395⟩,Z2242,(R Z3103 u128 128)⟩,⟨⟨Z565,Z4932,Z565,Z565⟩,⟨(R u96 Z1546 96),Z7345,(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2386 112),Z3339⟩,⟨⟨Z924,Z5032,Z924,Z924⟩,⟨Z1871,(R (R Z7588 u34 34) u98 98),Z1871,Z1871⟩,Z2665,Z3620⟩,⟨⟨(R u32 Z1203 32),Z5355,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2067 112),(R (R Z7739 u34 34) u98 98),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u113 Z2924 113),Z3847⟩⟩,⟨⟨⟨Z315,Z4501,Z315,Z315⟩,⟨(R u32 Z1414 32),Z7066,(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u112 Z2286 112),Z3147⟩,⟨⟨(R Z643 u9 9),Z4950,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1599 96),(R (R (R (R Z7424 u21 21) u34 34) u85 85) u98 98),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u112 Z2431 112),Z3446⟩,⟨⟨(R u67 Z970 67),Z5082,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R (R (R Z7643 u21 21) u34 34) u85 85) u98 98),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,Z2681,Z3680⟩,⟨⟨(R (R Z1278 u9 9) u57 57),Z5379,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R (R Z2133 u73 73) u97 97),Z7851,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,(R (R Z2971 u50 50) u57 57),Z3869⟩⟩,⟨⟨⟨Z382,Z4681,Z382,Z382⟩,⟨Z1463,(R (R Z7112 u21 21) u85 85),Z1463,Z1463⟩,Z2331,Z3222⟩,⟨⟨(R u74 Z703 74),Z4976,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1645 96),Z7490,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3501⟩,⟨⟨Z1024,Z5201,Z1024,Z1024⟩,⟨Z1993,(R (R Z7661 u21 21) u85 85),Z1993,Z1993⟩,(R u54 (R Z2759 u50 50) 54),Z3724⟩,⟨⟨(R Z1333 u10 10),Z5543,(R Z1333 u10 10),(R Z1333 u10 10)⟩,(R Z2183 u98 98),Z2995,Z4019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4091,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u74 Z1341 74),Z5548,(R u74 Z1341 74),(R u74 Z1341 74)⟩,Z2203,Z3005⟩,⟨⟨(R (R Z405 u68 68) u80 80),Z4719,(R (R Z405 u68 68) u80 80),(R (R Z405 u68 68) u80 80)⟩,⟨Z1485,(R (R Z7118 u34 34) u98 98),Z1485,Z1485⟩,Z2336,Z3248⟩,⟨⟨(R Z721 u80 80),Z4985,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7504 u21 21) u85 85),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2511 113),Z3528⟩,⟨⟨(R Z1039 u68 68),Z5224,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z2003,(R (R Z7669 u21 21) u85 85),Z2003,Z2003⟩,Z2807,Z3758⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4231,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1376,Z5714,Z1376,Z1376⟩,Z2228,Z3052⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4921,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1519,(R (R Z7297 u34 34) u98 98),Z1519,Z1519⟩,(R u48 Z2359 48),Z3322⟩,⟨⟨(R Z775 u80 80),Z5014,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1818,(R (R Z7569 u21 21) u85 85),Z1818,Z1818⟩,(R u113 Z2616 113),Z3575⟩,⟨⟨(R Z1169 u21 21),Z5328,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z2029,Z7702,Z2029,Z2029⟩,Z2840,Z3800⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4391,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1401,(R (R Z6974 u21 21) u85 85),Z1401,Z1401⟩,(R u48 Z2253 48),Z3114⟩,⟨⟨(R u74 Z607 74),Z4938,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u96 Z1557 96),(R (R Z7353 u34 34) u98 98),(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2401,Z3384⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5042,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1891,(R (R Z7596 u34 34) u98 98),Z1891,Z1891⟩,Z2670,Z3649⟩,⟨⟨(R u96 Z1235 96),Z5362,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2076 112),(R (R Z7746 u34 34) u98 98),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u113 Z2934 113),Z3855⟩⟩,⟨⟨⟨(R Z326 u3 3),Z4543,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1432 32),Z7089,(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2313,Z3158⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4960,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1604 96),(R (R Z7432 u21 21) u85 85),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2436 112),Z3456⟩,⟨⟨(R u4 Z992 4),Z5100,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨(R u54 Z1934 54),(R (R (R (R Z7649 u21 21) u34 34) u85 85) u98 98),(R u54 Z1934 54),(R u54 Z1934 54)⟩,(R u49 Z2693 49),Z3699⟩,⟨⟨Z1287,Z5403,Z1287,Z1287⟩,Z2142,Z2984,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4177,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1348,Z5611,Z1348,Z1348⟩,Z2209,(R (R Z3021 u51 51) u57 57)⟩,⟨⟨(R u74 Z504 74),Z4727,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1498,(R (R Z7130 u34 34) u98 98),Z1498,Z1498⟩,Z2340,Z3254⟩,⟨⟨Z742,Z4994,Z742,Z742⟩,⟨Z1770,Z7516,Z1770,Z1770⟩,(R u113 Z2550 113),Z3536⟩,⟨⟨(R u54 Z1114 54),Z5258,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z2009,(R (R Z7685 u21 21) u85 85),Z2009,Z2009⟩,Z2817,Z3762⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4243,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1381,(R (R Z6891 u34 34) u98 98),Z1381,Z1381⟩,Z2235,(R Z3077 u64 64)⟩,⟨⟨(R u67 Z546 67),Z4925,(R u67 Z546 67),(R u67 Z546 67)⟩,⟨(R u32 Z1523 32),(R (R Z7322 u34 34) u98 98),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u48 Z2363 48),Z3326⟩,⟨⟨Z883,Z5018,Z883,Z883⟩,⟨Z1850,(R (R Z7574 u21 21) u85 85),Z1850,Z1850⟩,Z2648,Z3613⟩,⟨⟨Z1192,Z5344,Z1192,Z1192⟩,⟨(R u48 Z2041 48),Z7710,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z2873,Z3820⟩⟩,⟨⟨⟨Z300,Z4407,Z300,Z300⟩,⟨Z1406,(R (R Z6982 u34 34) u98 98),Z1406,Z1406⟩,(R u112 Z2273 112),(R Z3130 u57 57)⟩,⟨⟨Z628,Z4942,Z628,Z628⟩,⟨(R u96 Z1561 96),(R (R Z7359 u34 34) u98 98),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u48 Z2406 48),Z3427⟩,⟨⟨(R Z957 u3 3),Z5057,(R Z957 u3 3),(R Z957 u3 3)⟩,⟨Z1897,(R (R (R (R Z7633 u21 21) u34 34) u85 85) u98 98),Z1897,Z1897⟩,Z2674,Z3661⟩,⟨⟨(R u96 Z1242 96),Z5367,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R Z7752 u34 34) u98 98),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,Z2946,Z3859⟩⟩,⟨⟨⟨(R u67 Z343 67),Z4577,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨(R u96 Z1446 96),Z7094,(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2318,Z3191⟩,⟨⟨Z671,Z4969,Z671,Z671⟩,⟨(R u96 Z1608 96),Z7440,(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R (R u48 (R Z2471 u16 16) 48) u64 64),Z3489⟩,⟨⟨(R u4 Z997 4),Z5154,(R u4 Z997 4),(R u4 Z997 4)⟩,⟨(R (R Z1971 u98 98) u118 118),(R (R Z7653 u21 21) u85 85),(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,(R u113 Z2724 113),Z3706⟩,⟨⟨(R (R Z1305 u73 73) u81 81),Z5466,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,(R (R Z2162 u10 10) u34 34),Z2988,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4203,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨(R u74 Z1353 74),Z5666,(R u74 Z1353 74),(R u74 Z1353 74)⟩,Z2215,Z3035⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4743,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1505,(R (R Z7135 u34 34) u98 98),Z1505,Z1505⟩,Z2344,(R Z3260 u128 128)⟩,⟨⟨Z763,Z4999,Z763,Z763⟩,⟨(R (R Z1791 u3 3) u51 51),(R (R Z7527 u34 34) u98 98),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,(R u113 Z2602 113),Z3559⟩,⟨⟨(R Z1142 u85 85),Z5270,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2017,(R (R Z7690 u34 34) u98 98),Z2017,Z2017⟩,Z2829,Z3767⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4301,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1388,(R (R Z6949 u34 34) u98 98),Z1388,Z1388⟩,Z2239,Z3093⟩,⟨⟨(R u67 Z556 67),Z4929,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R u32 Z1533 32),(R (R Z7342 u21 21) u85 85),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2377 112),Z3333⟩,⟨⟨(R Z907 u50 50),Z5029,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R (R Z1868 u68 68) u98 98),(R (R Z7578 u34 34) u98 98),(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,Z2660,Z3617⟩,⟨⟨(R Z1198 u85 85),Z5349,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u112 Z2061 112),(R (R Z7735 u34 34) u98 98),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R Z2891 u128 128),Z3829⟩⟩,⟨⟨⟨Z309,Z4457,Z309,Z309⟩,⟨Z1411,(R (R Z7056 u21 21) u85 85),Z1411,Z1411⟩,(R u112 Z2280 112),Z3141⟩,⟨⟨Z638,Z4946,Z638,Z638⟩,⟨(R u32 Z1579 32),Z7409,(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u112 Z2428 112),Z3437⟩,⟨⟨Z967,Z5076,Z967,Z967⟩,⟨Z1911,(R (R Z7639 u21 21) u85 85),Z1911,Z1911⟩,Z2678,Z3670⟩,⟨⟨Z1254,Z5375,Z1254,Z1254⟩,⟨Z2115,(R (R Z7768 u34 34) u98 98),Z2115,Z2115⟩,Z2965,Z3866⟩⟩,⟨⟨⟨(R u4 Z354 4),Z4647,(R u4 Z354 4),(R u4 Z354 4)⟩,⟨(R u96 Z1456 96),(R (R Z7107 u21 21) u85 85),(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z2328,(R (R Z3208 u118 118) u128 128)⟩,⟨⟨(R Z695 u16 16),Z4973,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R Z7450 u34 34) u98 98),(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R u32 (R Z1642 u16 16) 32) u64 64)⟩,(R u112 Z2477 112),Z3496⟩,⟨⟨Z1017,Z5197,Z1017,Z1017⟩,⟨Z1984,(R (R Z7658 u21 21) u85 85),Z1984,Z1984⟩,(R u54 Z2754 54),Z3716⟩,⟨⟨Z1314,Z5536,Z1314,Z1314⟩,(R u74 Z2169 74),Z2992,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),Z4215,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1368,Z5686,Z1368,Z1368⟩,Z2223,Z3048⟩,⟨⟨Z522,Z4905,Z522,Z522⟩,⟨(R Z1514 u85 85),Z7161,(R Z1514 u85 85),(R Z1514 u85 85)⟩,Z2348,Z3318⟩,⟨⟨(R Z771 u80 80),Z5004,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1808,Z7563,Z1808,Z1808⟩,(R u113 Z2612 113),Z3564⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z5275,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z2025,(R (R Z7695 u34 34) u98 98),Z2025,Z2025⟩,Z2836,Z3774⟩⟩,⟨⟨⟨Z288,Z4367,Z288,Z288⟩,⟨Z1397,(R (R Z6961 u34 34) u98 98),Z1397,Z1397⟩,(R u48 Z2243 48),(R Z3104 u128 128)⟩,⟨⟨(R u4 Z573 4),Z4933,(R u4 Z573 4),(R u4 Z573 4)⟩,⟨(R u96 Z1547 96),Z7346,(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2387 112),Z3341⟩,⟨⟨Z927,Z5033,Z927,Z927⟩,⟨Z1875,(R (R Z7589 u34 34) u98 98),Z1875,Z1875⟩,Z2666,Z3642⟩,⟨⟨(R u32 Z1210 32),Z5356,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2070 112),(R (R Z7740 u34 34) u98 98),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u113 Z2927 113),Z3848⟩⟩,⟨⟨⟨Z316,Z4507,Z316,Z316⟩,⟨(R u32 Z1418 32),(R (R Z7070 u21 21) u85 85),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u112 Z2287 112),Z3152⟩,⟨⟨(R Z644 u9 9),Z4951,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1600 96),(R (R Z7425 u21 21) u85 85),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2432 112),Z3451⟩,⟨⟨(R u67 Z972 67),Z5085,(R u67 Z972 67),(R u67 Z972 67)⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R (R (R Z7644 u21 21) u34 34) u85 85) u98 98),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,(R u54 (R u49 Z2682 49) 54),Z3682⟩,⟨⟨(R (R Z1279 u9 9) u57 57),Z5380,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,(R (R Z2134 u73 73) u97 97),Z2976,Z3870⟩⟩,⟨⟨⟨Z383,Z4687,Z383,Z383⟩,⟨Z1466,(R (R Z7114 u21 21) u85 85),Z1466,Z1466⟩,Z2332,Z3223⟩,⟨⟨(R u74 Z704 74),Z4978,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1648 96),(R (R Z7491 u34 34) u98 98),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z3503⟩,⟨⟨Z1028,Z5202,Z1028,Z1028⟩,⟨Z1995,(R (R Z7663 u21 21) u85 85),Z1995,Z1995⟩,Z2787,Z3733⟩,⟨⟨Z1335,Z5544,Z1335,Z1335⟩,Z2189,Z2996,Z4037⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21948 ok21948)

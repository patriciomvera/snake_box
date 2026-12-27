import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s35352 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 981874339434151964) (lf 891820483057057834) (lf 1138821)) (node (lf 61026049810471) (lf 7527046288075924013086) (lf 61026049810471) (lf 61026049810471)) (node (lf 1062963875027648652) (lf 675616911396077580) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 135256306548920) (lf 115456103563284) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 1216014783430770703) (lf 1144009973803499566) (lf 1126034055449444402) (lf 1216014783430770703)) (node (lf 855785096552431766) (lf 88519813251080) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 134154915848388) (lf 891789699415851020) (lf 134154915848388) (lf 134154915848388)) (node (lf 3211535) (lf 7748515298953851863062) (lf 3211535) (lf 3211535))) (node (node (lf 963870386419859607) (lf 1144031964036055126) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1564735) (lf 134151224066084) (lf 1564735) (lf 1564735)) (node (lf 137453651968154) (lf 78068681359374) (lf 137453651968154) (lf 137453651968154)) (node (lf 3195211) (lf 1107970178647736346) (lf 3195211) (lf 3195211))) (node (node (lf 855771900802154638) (lf 7379409281792660979736) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 113263121064130) (lf 1098953083653881864) (lf 113263121064130) (lf 113263121064130)) (node (lf 7315497005) (lf 1098962979258581012) (lf 7315497005) (lf 7315497005)) (node (lf 3441023) (lf 945866977925742628) (lf 3441023) (lf 3441023)))) (node (node (node (lf 92918464454789) (lf 927831144039825438) (lf 1098989367538040874) (lf 92918464454789)) (node (lf 3288702993) (lf 7379535385880762466334) (lf 3288702993) (lf 3288702993)) (node (lf 114363102445710) (lf 8707538819708075819020) (lf 114363102445710) (lf 114363102445710)) (node (lf 138005018534075) (lf 7231817313704694988822) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 82209907356971112272592904) (lf 927848737836482614) (lf 9224317900536851087428) (lf 82209907356971112272592904)) (node (lf 1515703) (lf 1062926485121409036) (lf 1515703) (lf 1515703)) (node (lf 135804250415315) (lf 909805195020632078) (lf 135804250415315) (lf 135804250415315)) (node (lf 3440925) (lf 9076743922658138800150) (lf 3440925) (lf 3440925))) (node (node (lf 2080612379) (lf 9297843639466133225488) (lf 2080612379) (lf 2080612379)) (node (lf 12819292319) (lf 107762944950340) (lf 12819292319) (lf 12819292319)) (node (lf 6376054863) (lf 1107963581577969678) (lf 6376054863) (lf 6376054863)) (node (lf 3359063) (lf 8707809043382299934746) (lf 3359063) (lf 3359063))) (node (node (lf 1368103) (lf 6198817663272125448220) (lf 1368103) (lf 1368103)) (node (lf 14027399365) (lf 8707556831907562078216) (lf 14027399365) (lf 14027399365)) (node (lf 69826438094895) (lf 91262820859924) (lf 69826438094895) (lf 69826438094895)) (node (lf 837759150552727568) (lf 1126034055449444388) (lf 837759150552727568) (lf 837759150552727568)))) (node (node (node (lf 13624369291) (lf 918826693899681832) (lf 891820483057057842) (lf 13624369291)) (node (lf 32439284441139) (lf 7379481348182792060968) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027448465) (lf 1098955282677268492) (lf 14027448465) (lf 14027448465)) (node (lf 139105067180221) (lf 82470754353174) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 7674638256168252850312) (lf 1144016570873266234) (lf 1062958371093446726) (lf 7674638256168252850312)) (node (lf 94905178124558541550665754) (lf 10804936724) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973401673) (lf 6125012664882062114830) (lf 5973401673) (lf 5973401673)) (node (lf 3424553) (lf 945840589646364698) (lf 3424553) (lf 3424553))) (node (node (lf 120409073901723) (lf 7895918111459421437968) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564849) (lf 630578717038575624) (lf 1564849) (lf 1564849)) (node (lf 106390194915959185433296928) (lf 9224281842053018107918) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3244399) (lf 1098969576328445988) (lf 3244399) (lf 3244399))) (node (node (lf 11879653543) (lf 8043537106642709839900) (lf 11879653543) (lf 11879653543)) (node (lf 129207314784459) (lf 1098953083654062088) (lf 129207314784459) (lf 129207314784459)) (node (lf 16577880275) (lf 134148203560980) (lf 16577880275) (lf 16577880275)) (node (lf 878294296514854936) (lf 7748515307749944885286) (lf 878294296514854936) (lf 878294296514854936)))) (node (node (node (lf 112710479126669) (lf 981879287706239020) (lf 1062960569982206002) (lf 112710479126669)) (node (lf 134153036562613) (lf 8043618185729653817398) (lf 134153036562613) (lf 134153036562613)) (node (lf 1089990970819895490) (lf 1125976880844193804) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 140204578889919) (lf 1062931982679621654) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 46732801155093) (lf 1144026466477916236) (lf 9003074072938827055186) (lf 46732801155093)) (node (lf 4094074909) (lf 84664811528218) (lf 4094074909) (lf 4094074909)) (node (lf 67626206978131) (lf 891790796242845710) (lf 67626206978131) (lf 67626206978131)) (node (lf 3375425) (lf 882790193923702810) (lf 3375425) (lf 3375425))) (node (node (lf 846764701413228684) (lf 5829873772398985314328) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 117111747322053) (lf 7305550239107557474312) (lf 117111747322053) (lf 117111747322053)) (node (lf 565285) (lf 909809593067159572) (lf 565285) (lf 565285)) (node (lf 3449251) (lf 7382384676) (lf 3449251) (lf 3449251))) (node (node (lf 59926403964965) (lf 8043699236229295472668) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344827939109294114947084) (lf 891787500392595464) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1684415537855774774) (lf 1098986069003108372) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 1080953530968047640) (lf 9002956955159259398182) (lf 1080953530968047640) (lf 1080953530968047640))))) (node (node (node (node (lf 1597579) (lf 756694358199435294) (lf 107759522054186) (lf 1597579)) (node (lf 105015105872015) (lf 8855211861385427648542) (lf 105015105872015) (lf 105015105872015)) (node (lf 43435743043599) (lf 76968632680460) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727731871803) (lf 129749754937364) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 96217938927759) (lf 918833290969448500) (lf 891820485741428804) (lf 96217938927759)) (node (lf 9076653869361651826838) (lf 1125988426656464904) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426915254295) (lf 945832894944395276) (lf 65426915254295) (lf 65426915254295)) (node (lf 3408145) (lf 9076680872263355498518) (lf 3408145) (lf 3408145))) (node (node (lf 13745439023113) (lf 1135039058432458864) (lf 13745439023113) (lf 13745439023113)) (node (lf 8523341883) (lf 3355787297) (lf 8523341883) (lf 8523341883)) (node (lf 8389369947) (lf 1062927584633110542) (lf 8389369947) (lf 8389369947)) (node (lf 3342667) (lf 8707745992987516633114) (lf 3342667) (lf 3342667))) (node (node (lf 270361) (lf 7895918115857467949080) (lf 270361) (lf 270361)) (node (lf 40136939708425) (lf 6124994647185017716744) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104396091597) (lf 2818867220) (lf 139104396091597) (lf 139104396091597)) (node (lf 734170311808974864) (lf 1126010965704917028) (lf 734170311808974864) (lf 734170311808974864)))) (node (node (node (lf 110511187435657) (lf 963859941058854942) (lf 115456103563306) (lf 110511187435657)) (node (lf 7583703057) (lf 8043618172535514284062) (lf 7583703057) (lf 7583703057)) (node (lf 5436465225) (lf 693631311784656908) (lf 5436465225) (lf 5436465225)) (node (lf 9372081034555501002938) (lf 8707556839604143472662) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 79724190736521) (lf 1080963977066709046) (lf 9224434994127162933316) (lf 79724190736521)) (node (lf 12416524441) (lf 88520215789582) (lf 12416524441) (lf 12416524441)) (node (lf 135804250415255) (lf 5682272792713718054926) (lf 135804250415255) (lf 135804250415255)) (node (lf 3408159) (lf 1098960780236013590) (lf 3408159) (lf 3408159))) (node (node (lf 3959676955) (lf 7379400270195359711248) (lf 3959676955) (lf 3959676955)) (node (lf 17114325151) (lf 1062958370958917665) (lf 17114325151) (lf 17114325151)) (node (lf 6375989279) (lf 7748515294555805351950) (lf 6375989279) (lf 6375989279)) (node (lf 3440987) (lf 9224317877447106904090) (lf 3440987) (lf 3440987))) (node (node (lf 161631833538599) (lf 6715326497336932417564) (lf 161631833538599) (lf 161631833538599)) (node (lf 14027399305) (lf 74774172958728) (lf 14027399305) (lf 14027399305)) (node (lf 13577380161132323242032) (lf 945847186716147732) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 927831143100301328) (lf 891803990382428198) (lf 927831143100301328) (lf 927831143100301328)))) (node (node (node (lf 42334217707533) (lf 981877088682983464) (lf 107759522054194) (lf 42334217707533)) (node (lf 31339638579237) (lf 9297969755648862617644) (lf 31339638579237) (lf 31339638579237)) (node (lf 16174948553) (lf 7305658327697637818380) (lf 16174948553) (lf 16174948553)) (node (lf 139105000063164) (lf 747680004871340054) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 417813) (lf 954873083104755784) (lf 1107994367904038982) (lf 417813)) (node (lf 104466222637210) (lf 108862456250388) (lf 104466222637210) (lf 104466222637210)) (node (lf 5973286937) (lf 7305604285601620901902) (lf 5973286937) (lf 5973286937)) (node (lf 3244331) (lf 1107970178647621658) (lf 3244331) (lf 3244331))) (node (node (lf 981886983818403978) (lf 6420241635954756255760) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1548449) (lf 7231754255613330292744) (lf 1548449) (lf 1548449)) (node (lf 14497218720) (lf 1062927584767868942) (lf 14497218720) (lf 14497218720)) (node (lf 3342703) (lf 107756703268900) (lf 3342703) (lf 3342703))) (node (node (lf 11879653513) (lf 9297933718055750565916) (lf 11879653513) (lf 11879653513)) (node (lf 8634004080183119200394) (lf 891787497708077064) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8389566517) (lf 111055640870932) (lf 8389566517) (lf 8389566517)) (node (lf 878297595049787416) (lf 9076680881059448520742) (lf 878297595049787416) (lf 878297595049787416)))) (node (node (node (lf 6346382602072256233604) (lf 810743601377476654) (lf 1126010965704917042) (lf 6346382602072256233604)) (node (lf 30239992635415) (lf 8043735281518988918842) (lf 30239992635415) (lf 30239992635415)) (node (lf 46734814781461) (lf 945832893065084940) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114775742) (lf 1125982378402332694) (lf 17114775742) (lf 17114775742))) (node (node (lf 47830836387863) (lf 981897981551394894) (lf 9076897092324469669996) (lf 47830836387863)) (node (lf 8389107741) (lf 10804871204) (lf 8389107741) (lf 8389107741)) (node (lf 50033349713947) (lf 78072707842062) (lf 50033349713947) (lf 50033349713947)) (node (lf 3506497) (lf 1062934181702877210) (lf 3506497) (lf 3506497))) (node (node (lf 86440483642843358226989070) (lf 6641530511643681980440) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 954875284611965122) (lf 9224011622776840503304) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1646761) (lf 1098960780235292692) (lf 1646761) (lf 1646761)) (node (lf 3309947) (lf 891820483057057828) (lf 3309947) (lf 3309947))) (node (node (lf 130304812884109) (lf 8855419025868775440412) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912724082829) (lf 8707809033486695284744) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577650871) (lf 945864778902454292) (lf 16577650871) (lf 16577650871)) (node (lf 756694358065217564) (lf 1098969576329035814) (lf 756694358065217564) (lf 756694358065217564))))) (node (node (node (node (lf 13221601413) (lf 783715955963707422) (lf 945864778902454314) (lf 13221601413)) (node (lf 104465417232526) (lf 7379481342685233922078) (lf 104465417232526) (lf 104465417232526)) (node (lf 100949364644900102929432590) (lf 945832893064839180) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140204713140443) (lf 137447141654548) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 113811198828687) (lf 981883685752750132) (lf 909834884250943556) (lf 113811198828687)) (node (lf 3825655849) (lf 76974471151628) (lf 3825655849) (lf 3825655849)) (node (lf 65427317907527) (lf 9224434963340837355532) (lf 65427317907527) (lf 65427317907527)) (node (lf 3522833) (lf 9224263832052555104278) (lf 3522833) (lf 3522833))) (node (node (lf 101715094462601) (lf 5829855753602429288464) (lf 101715094462601) (lf 101715094462601)) (node (lf 4228243487) (lf 108862456250418) (lf 4228243487) (lf 4228243487)) (node (lf 6241820701) (lf 1125977980355821582) (lf 6241820701) (lf 6241820701)) (node (lf 3490125) (lf 9224254827052323602458) (lf 3490125) (lf 3490125))) (node (node (lf 1319065) (lf 6420223625954293252120) (lf 1319065) (lf 1319065)) (node (lf 114912455614661) (lf 7453160220494521352200) (lf 114912455614661) (lf 114912455614661)) (node (lf 1135039063399416012) (lf 111055640756244) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 878288798419763216) (lf 1108000964973576228) (lf 878288798419763216) (lf 878288798419763216)))) (node (node (node (lf 900812294115631236) (lf 1135014319085289502) (lf 129749754937386) (lf 900812294115631236)) (node (lf 16174686383) (lf 7600959365160463040542) (lf 16174686383) (lf 16174686383)) (node (lf 7583965261) (lf 747674506507878412) (lf 7583965261) (lf 7583965261)) (node (lf 2072701) (lf 747680004066017302) (lf 2072701) (lf 2072701))) (node (node (lf 114910844559503) (lf 918836589504331834) (lf 7748542346939895201862) (lf 114910844559503)) (node (lf 67624059232307) (lf 1062938032275816462) (lf 67624059232307) (lf 67624059232307)) (node (lf 135804116066455) (lf 675618012786769934) (lf 135804116066455) (lf 135804116066455)) (node (lf 3522847) (lf 9224470997635414523926) (lf 3522847) (lf 3522847))) (node (node (lf 87421711769739) (lf 6198817656675055681552) (lf 87421711769739) (lf 87421711769739)) (node (lf 499769) (lf 1098993765584617505) (lf 499769) (lf 499769)) (node (lf 778321) (lf 9076680867865308987406) (lf 778321) (lf 778321)) (node (lf 3375457) (lf 9224434971037418749978) (lf 3375457) (lf 3375457))) (node (node (lf 100067236438178) (lf 7600770212876601507868) (lf 100067236438178) (lf 100067236438178)) (node (lf 50033081294923) (lf 747672308289945608) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175177937) (lf 1125991174495322132) (lf 16175177937) (lf 16175177937)) (node (lf 1080953530431176720) (lf 882796790993535014) (lf 1080953530431176720) (lf 1080953530431176720)))) (node (node (node (lf 86321394720907) (lf 810742501865848876) (lf 909835981346619442) (lf 86321394720907)) (node (lf 64324987412501) (lf 6862999539014284247086) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728595) (lf 9076545758776975998988) (lf 1728595) (lf 1728595)) (node (lf 69827243663455) (lf 747680008897871894) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 679959) (lf 1135017068199903304) (lf 9003074068540780544074) (lf 679959)) (node (lf 137451571470490) (lf 129753177489428) (lf 137451571470490) (lf 137451571470490)) (node (lf 14564384921) (lf 693632415322816526) (lf 14564384921) (lf 14564384921)) (node (lf 3391797) (lf 7453232287984164061210) (lf 3391797) (lf 3391797))) (node (node (lf 51129237069837) (lf 9371720687753653223440) (lf 51129237069837) (lf 51129237069837)) (node (lf 855787295642878112) (lf 630578722004631560) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1990819) (lf 1125977980356378638) (lf 1990819) (lf 1990819)) (node (lf 3457393) (lf 134148203560996) (lf 3457393) (lf 3457393))) (node (node (lf 1342104577880981547) (lf 8043600157037493141532) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 51132458688581) (lf 74774173073416) (lf 51132458688581) (lf 51132458688581)) (node (lf 16980549813) (lf 134148203626516) (lf 16980549813) (lf 16980549813)) (node (lf 837759151089598488) (lf 8707755006783841157158) (lf 837759151089598488) (lf 837759151089598488)))) (node (node (node (lf 7527046286980775231620) (lf 918829992434565166) (lf 1108000964973576242) (lf 7527046286980775231620)) (node (lf 65424633159703) (lf 8855355999663247949896) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726248130400518164) (lf 1107962482066341900) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3219847) (lf 945838390623223830) (lf 3219847) (lf 3219847))) (node (node (lf 5838921751) (lf 963886879429279828) (lf 5838921751) (lf 5838921751)) (node (lf 16980091067) (lf 107762944606244) (lf 16980091067) (lf 16980091067)) (node (lf 104576584825608357357895706) (lf 7231871352502177021966) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3227975) (lf 1125984577425588250) (lf 3227975) (lf 3227975))) (node (node (lf 87421577519247) (lf 7600761203478323494936) (lf 87421577519247) (lf 87421577519247)) (node (lf 954875284410613892) (lf 747672307484491784) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16846250187) (lf 84665214124052) (lf 16846250187) (lf 16846250187)) (node (lf 3416479) (lf 1098986069003108388) (lf 3416479) (lf 3416479))) (node (node (lf 1062952877965025420) (lf 6862945487022662680606) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 130306155323589) (lf 1125974681821495304) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023669) (lf 1107994367903711252) (lf 2023669) (lf 2023669)) (node (lf 819744752848519196) (lf 108856349179946) (lf 819744752848519196) (lf 819744752848519196))))) (node (node (node (node (lf 40133852274697) (lf 837759151492251678) (lf 1126008766681628714) (lf 40133852274697)) (node (lf 3288719401) (lf 7600869293167915466782) (lf 3288719401) (lf 3288719401)) (node (lf 113813078204559) (lf 1107962482066096140) (lf 113813078204559) (lf 113813078204559)) (node (lf 139105067163835) (lf 693636808403271702) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 927837191354310794) (lf 837769597188259894) (lf 8707809066472044118084) (lf 927837191354310794)) (node (lf 3825541145) (lf 882782497342234636) (lf 3825541145) (lf 3825541145)) (node (lf 103366625961301253300994070) (lf 747675606019375118) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3490073) (lf 9224281846451064619030) (lf 3490073) (lf 3490073))) (node (node (lf 972878685320454294) (lf 6641512492847125954576) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12819325103) (lf 135247849472033) (lf 12819325103) (lf 12819325103)) (node (lf 6376087639) (lf 945833992576712718) (lf 6376087639) (lf 6376087639)) (node (lf 3293523) (lf 9076689881661633511450) (lf 3293523) (lf 3293523))) (node (node (lf 3020234789) (lf 7895981166252251250712) (lf 3020234789) (lf 3020234789)) (node (lf 14027399367) (lf 9076473698983914684424) (lf 14027399367) (lf 14027399367)) (node (lf 1135039063399170220) (lf 134148203511828) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 783715955024183312) (lf 1108015258624950308) (lf 783715955024183312) (lf 783715955024183312)))) (node (node (node (lf 10403029131) (lf 810740302842593320) (lf 135247849963562) (lf 10403029131)) (node (lf 11879653521) (lf 8043744273325080887326) (lf 11879653521) (lf 11879653521)) (node (lf 7583965201) (lf 909804095509135372) (lf 7583965201) (lf 7583965201)) (node (lf 114852675792889672121417788) (lf 891795194289356822) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 114910844559497) (lf 981886984287633466) (lf 9224281872839343685702) (lf 114910844559497)) (node (lf 32439015923739) (lf 88520752545812) (lf 32439015923739) (lf 32439015923739)) (node (lf 1108004270018969750) (lf 7748308128972945932302) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3260711) (lf 84665751076890) (lf 3260711) (lf 3260711))) (node (node (lf 120407060603019) (lf 6862900443329807499280) (lf 120407060603019) (lf 120407060603019)) (node (lf 401441) (lf 1108019659557224564) (lf 401441) (lf 401441)) (node (lf 761889) (lf 9002902898769591320590) (lf 761889) (lf 761889)) (node (lf 3490145) (lf 882796790993436708) (lf 3490145) (lf 3490145))) (node (node (lf 89462576903014139050622984) (lf 8855148809891132719132) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 181425459003467) (lf 9224119709167897591816) (lf 181425459003467) (lf 181425459003467)) (node (lf 16577896691) (lf 111055640805396) (lf 16577896691) (lf 16577896691)) (node (lf 878287699444989976) (lf 91266847490086) (lf 878287699444989976) (lf 878287699444989976)))) (node (node (node (lf 112711552835723) (lf 918828892922937388) (lf 1098987168514752562) (lf 112711552835723)) (node (lf 134153036562613) (lf 7822257255745224917044) (lf 134153036562613) (lf 134153036562613)) (node (lf 133605092925651) (lf 909804095509184524) (lf 133605092925651) (lf 133605092925651)) (node (lf 115457138711704186634747966) (lf 82466727870486) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 3556974613) (lf 963882481382768716) (lf 9076897073632771997770) (lf 3556974613)) (node (lf 4094124077) (lf 88520752709654) (lf 4094124077) (lf 4094124077)) (node (lf 1777865) (lf 747675606019506190) (lf 1777865) (lf 1777865)) (node (lf 3391803) (lf 9002758790178584969242) (lf 3391803) (lf 3391803))) (node (node (lf 85837127663781805736230924) (lf 8043618164838932889616) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1728707) (lf 639585916293333000) (lf 1728707) (lf 1728707)) (node (lf 892997) (lf 82466190835732) (lf 892997) (lf 892997)) (node (lf 3211639) (lf 108856349179940) (lf 3211639) (lf 3211639))) (node (node (lf 1417261) (lf 9297996768450533867548) (lf 1417261) (lf 1417261)) (node (lf 59928551710733) (lf 8707745983091911983112) (lf 59928551710733) (lf 59928551710733)) (node (lf 2023543) (lf 909834881834975252) (lf 2023543) (lf 2023543)) (node (lf 954852741401444376) (lf 7748542329347709157414) (lf 954852741401444376) (lf 954852741401444376)))) (node (node (node (lf 43432789811215) (lf 963865988708352046) (lf 1126029657402867762) (lf 43432789811215)) (node (lf 105015642742935) (lf 137449759055994) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704738771141) (lf 8707745985290935238668) (lf 134704738771141) (lf 134704738771141)) (node (lf 3547567) (lf 1107967979624480790) (lf 3547567) (lf 3547567))) (node (node (lf 118209782161559) (lf 1144030864524427348) (lf 118209782161559) (lf 118209782161559)) (node (lf 12684992669) (lf 115454224138273) (lf 12684992669) (lf 12684992669)) (node (lf 138003407790235) (lf 747675610851360782) (lf 138003407790235) (lf 138003407790235)) (node (lf 3424585) (lf 945840589646479386) (lf 3424585) (lf 3424585))) (node (node (lf 7010483411371519295630) (lf 6346391613663047041048) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 179225630408775) (lf 909801896485748744) (lf 179225630408775) (lf 179225630408775)) (node (lf 7584194605) (lf 909811792090447892) (lf 7584194605) (lf 7584194605)) (node (lf 3539325) (lf 945864778902454308) (lf 3539325) (lf 3539325))) (node (node (lf 26941189349415) (lf 8043537107742221467678) (lf 26941189349415) (lf 26941189349415)) (node (lf 1062963875027697860) (lf 639588116256112652) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2007257) (lf 111058056986644) (lf 2007257) (lf 2007257)) (node (lf 927831143905607708) (lf 7382384682) (lf 927831143905607708) (lf 927831143905607708)))))) (node (node (node (node (node (lf 1335429) (lf 1080953531236483100) (lf 909834881834975274) (lf 1335429)) (node (lf 61026049810447) (lf 7600833264370896437278) (lf 61026049810447) (lf 61026049810447)) (node (lf 1695823) (lf 693631310173995020) (lf 1695823) (lf 1695823)) (node (lf 2056315) (lf 1098993765584617492) (lf 2056315) (lf 2056315))) (node (node (lf 87420906365067) (lf 819754099167117364) (lf 7453376426261984362564) (lf 87420906365067)) (node (lf 1107989974287311014) (lf 74775448141832) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1761367) (lf 8707773006888699510796) (lf 1761367) (lf 1761367)) (node (lf 3244303) (lf 8707745990788493377558) (lf 3244303) (lf 3244303))) (node (node (lf 117659959230615) (lf 1080983768276009050) (lf 117659959230615) (lf 117659959230615)) (node (lf 4228341815) (lf 137447141048353) (lf 4228341815) (lf 4228341815)) (node (lf 1126020317460381850) (lf 882783596853936142) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3244363) (lf 1125984577425653786) (lf 3244363) (lf 3244363))) (node (node (lf 1318945) (lf 7526983234382605828120) (lf 1318945) (lf 1318945)) (node (lf 117661167575234) (lf 1107960283042840584) (lf 117661167575234) (lf 117661167575234)) (node (lf 68726792233005) (lf 1107970178647539732) (lf 68726792233005) (lf 68726792233005)) (node (lf 3473791) (lf 1062960569982205988) (lf 3473791) (lf 3473791)))) (node (node (node (lf 110510650499205) (lf 927848736225869854) (lf 1107996566926999594) (lf 110510650499205)) (node (lf 7583703085) (lf 7527109338470707314718) (lf 7583703085) (lf 7583703085)) (node (lf 113813011087502) (lf 9076473701182937939980) (lf 113813011087502) (lf 113813011087502)) (node (lf 138004481663163) (lf 7305604289999667413014) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 82209907429036952849072140) (lf 954863187500105782) (lf 1062957271581818948) (lf 82209907429036952849072140)) (node (lf 12416622761) (lf 1098966829160628236) (lf 12416622761) (lf 12416622761)) (node (lf 119311441748119) (lf 945833992576466958) (lf 119311441748119) (lf 119311441748119)) (node (lf 3473693) (lf 9224317875248083648534) (lf 3473693) (lf 3473693))) (node (node (lf 32437673631771) (lf 5829873768000938803216) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114325175) (lf 1098986069003108385) (lf 17114325175) (lf 17114325175)) (node (lf 8523604055) (lf 1125977980355887118) (lf 8523604055) (lf 8523604055)) (node (lf 3424599) (lf 945840591525789722) (lf 3424599) (lf 3424599))) (node (node (lf 30239724216359) (lf 6346391615862070296604) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912455598217) (lf 9224065665972369047560) (lf 114912455598217) (lf 114912455598217)) (node (lf 1648379043718479918) (lf 882796790993436692) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 878304191582781456) (lf 1126035154961088548) (lf 878304191582781456) (lf 878304191582781456)))) (node (node (node (lf 1155085) (lf 927833893154439208) (lf 909834881834975282) (lf 1155085)) (node (lf 3691421747) (lf 8043618178033072422952) (lf 3691421747) (lf 3691421747)) (node (lf 14027432137) (lf 1125976880844144652) (lf 14027432137) (lf 14027432137)) (node (lf 139104664527037) (lf 1098960780235407382) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 7674638256168252833928) (lf 918844286085726280) (lf 9003074066341757288518) (lf 7674638256168252833928)) (node (lf 94905178124558541550600218) (lf 107756703195156) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973401625) (lf 693632410759413774) (lf 5973401625) (lf 5973401625)) (node (lf 3506473) (lf 1062934181702828058) (lf 3506473) (lf 3506473))) (node (node (lf 837756402579759242) (lf 8043492064049366286352) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1564833) (lf 6124949611188743929864) (lf 1564833) (lf 1564833)) (node (lf 1777873) (lf 8707809036785230168078) (lf 1777873) (lf 1777873)) (node (lf 3260783) (lf 1107976775717404708) (lf 3260783) (lf 3260783))) (node (node (lf 101716168335497) (lf 6862963500321660567580) (lf 101716168335497) (lf 101716168335497)) (node (lf 129207314800843) (lf 1107960283043020808) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846315731) (lf 135247849406484) (lf 16846315731) (lf 16846315731)) (node (lf 774708756306296856) (lf 8707745999584586399782) (lf 774708756306296856) (lf 774708756306296856)))) (node (node (node (lf 112710479093893) (lf 1080958479508570156) (lf 111058056986674) (lf 112710479093893)) (node (lf 1499191) (lf 8043681238323460374586) (lf 1499191) (lf 1499191)) (node (lf 1089990970954113218) (lf 882782497342373900) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 17114808566) (lf 82470754402326) (lf 17114808566) (lf 17114808566))) (node (node (lf 46732801187861) (lf 954876381639639118) (lf 9224435001823744327762) (lf 46732801187861)) (node (lf 8389107765) (lf 88521021210650) (lf 8389107765) (lf 8389107765)) (node (lf 52232909905947) (lf 909805195020763150) (lf 52232909905947) (lf 52232909905947)) (node (lf 3408193) (lf 891797393312661530) (lf 3408193) (lf 3408193))) (node (node (lf 103364831715468) (lf 6198808653873847435288) (lf 103364831715468) (lf 103364831715468)) (node (lf 112713432342661) (lf 7453124191697502322696) (lf 112713432342661) (lf 112713432342661)) (node (lf 1974473) (lf 945838390622994452) (lf 1974473) (lf 1974473)) (node (lf 3187075) (lf 134148203626532) (lf 3187075) (lf 3187075))) (node (node (lf 59926403964941) (lf 9298077833243826683932) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827939109294114897932) (lf 9076689871766028861448) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577880279) (lf 1107993268392067092) (lf 16577880279) (lf 16577880279)) (node (lf 1134996726496591896) (lf 9076743931454231822374) (lf 1134996726496591896) (lf 1134996726496591896))))) (node (node (node (node (lf 106663500660868) (lf 878294296917508126) (lf 1098986069003108394) (lf 106663500660868)) (node (lf 855780697969049742) (lf 9297933719155262193694) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 61028197556239) (lf 76969169551372) (lf 61028197556239) (lf 61028197556239)) (node (lf 69827243499579) (lf 1099008059235991572) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 113810124972175) (lf 927840490224205876) (lf 9002902928456405270596) (lf 113810124972175)) (node (lf 1107989974220062870) (lf 639588115115261964) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 65426781003847) (lf 1062926485256241164) (lf 65426781003847) (lf 65426781003847)) (node (lf 3440913) (lf 7748524306153106620438) (lf 3440913) (lf 3440913))) (node (node (lf 84628054252200188107210772) (lf 1144046257687216240) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4228309039) (lf 10804936746) (lf 4228309039) (lf 4228309039)) (node (lf 6241869853) (lf 78072707891214) (lf 6241869853) (lf 6241869853)) (node (lf 3391821) (lf 882790196742488090) (lf 3391821) (lf 3391821))) (node (node (lf 270353) (lf 8043492068447412797464) (lf 270353) (lf 270353)) (node (lf 99135164195684672269221896) (lf 675614713715015688) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 139104396091565) (lf 3355738132) (lf 139104396091565) (lf 139104396091565)) (node (lf 878285499884830736) (lf 1062964968028782628) (lf 878285499884830736) (lf 878285499884830736)))) (node (node (node (lf 110512261243017) (lf 981874339568369694) (lf 1098993765584617514) (lf 110512261243017)) (node (lf 11879702701) (lf 8855274911780210950174) (lf 11879702701) (lf 11879702701)) (node (lf 7583965263) (lf 7748326142271943819276) (lf 7583965263) (lf 7583965263)) (node (lf 9372081034554964132026) (lf 693636813369327638) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 97316511015053) (lf 1135007172595253302) (lf 1098986069003452484) (lf 97316511015053)) (node (lf 1515689) (lf 78073982910478) (lf 1515689) (lf 1515689)) (node (lf 135804116164807) (lf 675618011847245838) (lf 135804116164807) (lf 135804116164807)) (node (lf 3440927) (lf 1107967979624972310) (lf 3440927) (lf 3440927))) (node (node (lf 6107160603) (lf 7600761199080276983824) (lf 6107160603) (lf 6107160603)) (node (lf 9371806279240076607646) (lf 1098987171535028294) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8523603999) (lf 8707745986390446866446) (lf 8523603999) (lf 8523603999)) (node (lf 3490139) (lf 1062934181837635610) (lf 3490139) (lf 3490139))) (node (node (lf 100617059377319) (lf 6862900449926877265948) (lf 100617059377319) (lf 100617059377319)) (node (lf 14564270217) (lf 1098953083654012936) (lf 14564270217) (lf 14564270217)) (node (lf 111225898279995991998988336) (lf 91266847391764) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 954852740864573456) (lf 909818389160345638) (lf 954852740864573456) (lf 954852740864573456)))) (node (node (node (lf 42334217805837) (lf 1080956280485314600) (lf 1098986069003108402) (lf 42334217805837)) (node (lf 33538661834789) (lf 8043618180232095678508) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027399313) (lf 7453232280287582666764) (lf 14027399313) (lf 14027399313)) (node (lf 139104597409980) (lf 7231871356900223533078) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 679957) (lf 963880282359513160) (lf 945866979804856394) (lf 679957)) (node (lf 137451705696443) (lf 111061479538708) (lf 137451705696443) (lf 137451705696443)) (node (lf 14564384981) (lf 7453178238191565750286) (lf 14564384981) (lf 14564384981)) (node (lf 3260715) (lf 1125984577425539098) (lf 3260715) (lf 3260715))) (node (node (lf 981886983952621706) (lf 7379472327789397770256) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1515697) (lf 7305541231908302716936) (lf 1515697) (lf 1515697)) (node (lf 1990891) (lf 9224434964440348983310) (lf 1990891) (lf 1990891)) (node (lf 3375473) (lf 108856349114404) (lf 3375473) (lf 3375473))) (node (node (lf 12416524425) (lf 7600842270470639566876) (lf 12416524425) (lf 12416524425)) (node (lf 8634058123378647646346) (lf 909801896485994504) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 68727329169461) (lf 115454224252948) (lf 68727329169461) (lf 68727329169461)) (node (lf 810737553325326360) (lf 9224254833649393369126) (lf 810737553325326360) (lf 810737553325326360)))) (node (node (node (lf 7526974222789667537028) (lf 819750800632234030) (lf 1062964968028782642) (lf 7526974222789667537028)) (node (lf 65424633258023) (lf 8855419042361449857082) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327135158293) (lf 1062926485121548300) (lf 64327135158293) (lf 64327135158293)) (node (lf 1056895) (lf 882787994900512790) (lf 1056895) (lf 1056895))) (node (node (lf 47832447000599) (lf 1080977171206242382) (lf 1126035154961088622) (lf 47832447000599)) (node (lf 12685107381) (lf 3355738145) (lf 12685107381) (lf 12685107381)) (node (lf 67626072694811) (lf 1098956382188896270) (lf 67626072694811) (lf 67626072694811)) (node (lf 3522881) (lf 84669777657882) (lf 3522881) (lf 3522881))) (node (node (lf 86441664369572614550798358) (lf 6862891440528599253016) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 7822338331541218279556) (lf 675614712372822024) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16107765928) (lf 1107967979624251412) (lf 16107765928) (lf 16107765928)) (node (lf 3342715) (lf 945863679390810148) (lf 3342715) (lf 3342715))) (node (node (lf 103365905588364) (lf 9298140883638609985564) (lf 103365905588364) (lf 103365905588364)) (node (lf 130305886871749) (lf 1062924286232985608) (lf 130305886871749) (lf 130305886871749)) (node (lf 140204310421719) (lf 1062958370958917652) (lf 140204310421719) (lf 140204310421719)) (node (lf 774708756574732316) (lf 1125991174495911974) (lf 774708756574732316) (lf 774708756574732316))))) (node (node (node (node (lf 107761535877253) (lf 878297595452440606) (lf 1062958370958917674) (lf 107761535877253)) (node (lf 104465350049934) (lf 8043564129339985739806) (lf 104465350049934) (lf 104465350049934)) (node (lf 114912858300615) (lf 1062926485121302540) (lf 114912858300615) (lf 114912858300615)) (node (lf 140204713140411) (lf 1108019656671526932) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 783713206245908618) (lf 1080962877555081268) (lf 9002920942854914785348) (lf 783713206245908618)) (node (lf 3825655833) (lf 76968230133772) (lf 3825655833) (lf 3825655833)) (node (lf 52232641372183) (lf 1107962482066833420) (lf 52232641372183) (lf 52232641372183)) (node (lf 3375385) (lf 7748542320551616135190) (lf 3375385) (lf 3375385))) (node (node (lf 119307280507017) (lf 6198790635077291409424) (lf 119307280507017) (lf 119307280507017)) (node (lf 8523341871) (lf 111061479538738) (lf 8523341871) (lf 8523341871)) (node (lf 8389369933) (lf 882783596854001678) (lf 8389369933) (lf 8389369933)) (node (lf 3359055) (lf 7453376403172240179226) (lf 3359055) (lf 3359055))) (node (node (lf 1319057) (lf 7379472332187444281368) (lf 1319057) (lf 1319057)) (node (lf 119310502125765) (lf 8707538817509052563464) (lf 119310502125765) (lf 119310502125765)) (node (lf 1135039063399415980) (lf 115454224138260) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 756694357259911184) (lf 1126015363751493668) (lf 756694357259911184) (lf 756694357259911184)))) (node (node (node (lf 900812294652502148) (lf 1144003926154002462) (lf 1099008059235991594) (lf 900812294652502148)) (node (lf 11879686313) (lf 8043681222930297585694) (lf 11879686313) (lf 11879686313)) (node (lf 5436448785) (lf 76969169682444) (lf 5436448785) (lf 5436448785)) (node (lf 114852675792889672658419804) (lf 82466190950422) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 97316510998665) (lf 927843788759089210) (lf 8707773038774536716358) (lf 97316510998665)) (node (lf 67624059232299) (lf 78072707817486) (lf 67624059232299) (lf 67624059232299)) (node (lf 1108004270019068102) (lf 7231799294908138962958) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3309861) (lf 9224480004834669281302) (lf 3309861) (lf 3309861))) (node (node (lf 102815008792731) (lf 6346391609265000529936) (lf 102815008792731) (lf 102815008792731)) (node (lf 499745) (lf 1126029660020228204) (lf 499745) (lf 499745)) (node (lf 778273) (lf 7748524301755060109326) (lf 778273) (lf 778273)) (node (lf 3408225) (lf 1107970178648227866) (lf 3408225) (lf 3408225))) (node (node (lf 1384489) (lf 7822131141761518780444) (lf 1384489) (lf 1384489)) (node (lf 1486237360290627659) (lf 7305658325498614562824) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16175177905) (lf 3355787284) (lf 16175177905) (lf 16175177905)) (node (lf 1134996725959720976) (lf 891803990382493734) (lf 1134996725959720976) (lf 1134996725959720976)))) (node (node (node (lf 95117487743115) (lf 819749701120606252) (lf 945864778902454322) (lf 95117487743115)) (node (lf 64324987297813) (lf 7600869301964008489006) (lf 64324987297813) (lf 64324987297813)) (node (lf 50033618231379) (lf 76969169731596) (lf 50033618231379) (lf 50033618231379)) (node (lf 69827243663423) (lf 9002758787979561713686) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 417819) (lf 1144024267454660680) (lf 9224434997425697816650) (lf 417819)) (node (lf 137451705688218) (lf 134148203487252) (lf 137451705688218) (lf 137451705688218)) (node (lf 14564368585) (lf 9002704740385986658318) (lf 14564368585) (lf 14564368585)) (node (lf 3359031) (lf 7748380193164053757978) (lf 3359031) (lf 3359031))) (node (node (lf 85835946946058649289785356) (lf 7379481334988652527632) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1614019) (lf 9076428662987640897544) (lf 1614019) (lf 1614019)) (node (lf 1597603) (lf 693636807732150292) (lf 1597603) (lf 1597603)) (node (lf 3482023) (lf 135247849406500) (lf 3482023) (lf 3482023))) (node (node (lf 163830319906859) (lf 7822257242551085383708) (lf 163830319906859) (lf 163830319906859)) (node (lf 59928551710789) (lf 1098953083654127624) (lf 59928551710789) (lf 59928551710789)) (node (lf 16443416757) (lf 135247849472020) (lf 16443416757) (lf 16443416757)) (node (lf 878304192119652376) (lf 891803993067012134) (lf 878304192119652376) (lf 878304192119652376)))) (node (node (node (lf 7527046286980976582788) (lf 927837191689322542) (lf 1126015363751493682) (lf 7527046286980976582788)) (node (lf 93696104730989123407855638) (lf 9298077857433082495048) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311307530437) (lf 1125976880844259340) (lf 119311307530437) (lf 119311307530437)) (node (lf 3350935) (lf 1062931982679687190) (lf 3350935) (lf 3350935))) (node (node (lf 47832447049751) (lf 981901277938794580) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685058221) (lf 108856349065249) (lf 12685058221) (lf 12685058221)) (node (lf 138003407855819) (lf 7305658328797149446158) (lf 138003407855819) (lf 138003407855819)) (node (lf 3260743) (lf 882790193923768346) (lf 3260743) (lf 3260743))) (node (node (lf 105014032031895) (lf 7895909108658213191704) (lf 105014032031895) (lf 105014032031895)) (node (lf 1630279) (lf 74770146295816) (lf 1630279) (lf 1630279)) (node (lf 137454793089226) (lf 84665750994964) (lf 137454793089226) (lf 137454793089226)) (node (lf 3441021) (lf 1107993268392067108) (lf 3441021) (lf 3441021))) (node (node (lf 129754989961356) (lf 7379454321087469649950) (lf 129754989961356) (lf 129754989961356)) (node (lf 114912724033677) (lf 639588115316588556) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577896665) (lf 1126008766681628692) (lf 16577896665) (lf 16577896665)) (node (lf 837759151358033948) (lf 111055640870954) (lf 837759151358033948) (lf 837759151358033948))))) (node (node (node (node (lf 40134926016521) (lf 878304192522305566) (lf 945866977925742634) (lf 40134926016521)) (node (lf 3288719377) (lf 7896017198347805163550) (lf 3288719377) (lf 3288719377)) (node (lf 114363102478534) (lf 675616912335618060) (lf 114363102478534) (lf 114363102478534)) (node (lf 139105067032763) (lf 6125012669280108625942) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1187857) (lf 900819991971561526) (lf 945863681269973060) (lf 1187857)) (node (lf 12416639157) (lf 882794047046451212) (lf 12416639157) (lf 12416639157)) (node (lf 103367511432038939215151126) (lf 78068681179150) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3522841) (lf 8707809041183276679190) (lf 3522841) (lf 3522841))) (node (node (lf 7969822190145161576584) (lf 6862873421732043227152) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12819325087) (lf 891820489163980868) (lf 12819325087) (lf 12819325087)) (node (lf 6376087631) (lf 1062927584633176078) (lf 6376087631) (lf 6376087631)) (node (lf 3375445) (lf 9224263834251578359834) (lf 3375445) (lf 3375445))) (node (node (lf 3557105701) (lf 8043555118842196099096) (lf 3557105701) (lf 3557105701)) (node (lf 114912455614601) (lf 9224047651573859532808) (lf 114912455614601) (lf 114912455614601)) (node (lf 69826572574799) (lf 135247849357332) (lf 69826572574799) (lf 69826572574799)) (node (lf 878297594512916496) (lf 1126029657402867748) (lf 878297594512916496) (lf 878297594512916496)))) (node (node (node (lf 13624254603) (lf 819747502097350696) (lf 137447141654570) (lf 13624254603)) (node (lf 16174686377) (lf 8855419026968287068190) (lf 16174686377) (lf 16174686377)) (node (lf 14027448525) (lf 945832893064970252) (lf 14027448525) (lf 14027448525)) (node (lf 114852675792886373586534460) (lf 909809593067274262) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 6493974569610265067656) (lf 981891933633462330) (lf 8707809067571555745862) (lf 6493974569610265067656)) (node (lf 67623924949035) (lf 88521021014036) (lf 67623924949035) (lf 67623924949035)) (node (lf 1108003719927611542) (lf 675618016813301774) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3309863) (lf 882790193923653658) (lf 3309863) (lf 3309863))) (node (node (lf 120409073885339) (lf 7379409277394614468624) (lf 120409073885339) (lf 120409073885339)) (node (lf 96718788214909369626001440) (lf 1126034058066739316) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1056857) (lf 9076689875064563744782) (lf 1056857) (lf 1056857)) (node (lf 3514795) (lf 891803990382395428) (lf 3514795) (lf 3514795))) (node (node (lf 10920724719606218145800) (lf 9297870667660967264284) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 181425459019851) (lf 74770146476040) (lf 181425459019851) (lf 181425459019851)) (node (lf 16846332147) (lf 115454224187412) (lf 16846332147) (lf 16846332147)) (node (lf 734173610880778264) (lf 1098969576328544294) (lf 734173610880778264) (lf 734173610880778264)))) (node (node (node (lf 86321394720901) (lf 927836092177694764) (lf 1107994367903711282) (lf 86321394720901)) (node (lf 134153036562613) (lf 8043618184630142189620) (lf 134153036562613) (lf 134153036562613)) (node (lf 133605361377491) (lf 945832893065019404) (lf 133605361377491) (lf 133605361377491)) (node (lf 115457138711704186634616894) (lf 882787994900447254) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 3557007381) (lf 981896879892283468) (lf 9224471026222716846154) (lf 3557007381)) (node (lf 4094124061) (lf 88520752775190) (lf 4094124061) (lf 4094124061)) (node (lf 14564270233) (lf 78068144439310) (lf 14564270233) (lf 14564270233)) (node (lf 3473723) (lf 9076545766473557393434) (lf 3473723) (lf 3473723))) (node (node (lf 103914386186381) (lf 7600959357463881646096) (lf 103914386186381) (lf 103914386186381)) (node (lf 1613893) (lf 6124958618387998687240) (lf 1613893) (lf 1613893)) (node (lf 892965) (lf 82466727706644) (lf 892965) (lf 892965)) (node (lf 3252619) (lf 111055640870948) (lf 3252619) (lf 3252619))) (node (node (lf 26941055131685) (lf 9371783744745506291740) (lf 26941055131685) (lf 26941055131685)) (node (lf 59929625468997) (lf 882780301137838088) (lf 59929625468997) (lf 59929625468997)) (node (lf 69826975031351) (lf 945863679390810132) (lf 69826975031351) (lf 69826975031351)) (node (lf 963859940656201752) (lf 909818391576526886) (lf 963859940656201752) (lf 963859940656201752)))) (node (node (node (lf 43433863553039) (lf 981880387217866798) (lf 134148204118066) (lf 43433863553039)) (node (lf 135802505322663) (lf 725156514947497992) (lf 135802505322663) (lf 135802505322663)) (node (lf 1098997070630109380) (lf 9002893890470824935436) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3178765) (lf 1125982378402398230) (lf 3178765) (lf 3178765))) (node (node (lf 118209782210711) (lf 981902377450422358) (lf 118209782210711) (lf 118209782210711)) (node (lf 16980091053) (lf 129749620129825) (lf 16980091053) (lf 16980091053)) (node (lf 137453652033738) (lf 9002758783581515202574) (lf 137453652033738) (lf 137453652033738)) (node (lf 3490121) (lf 1062934181702942746) (lf 3490121) (lf 3490121))) (node (node (lf 720663361889681550) (lf 6420178589958019465240) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 179226167279687) (lf 945830694041583624) (lf 179226167279687) (lf 179226167279687)) (node (lf 68727060930637) (lf 945840589646282772) (lf 68727060930637) (lf 68727060930637)) (node (lf 3359103) (lf 1062958370958917668) (lf 3359103) (lf 3359103))) (node (node (lf 26941189349391) (lf 9297915704756752678942) (lf 26941189349391) (lf 26941189349391)) (node (lf 936861435992506508) (lf 8707502790911056789516) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007225) (lf 1098989367538040852) (lf 2007225) (lf 2007225)) (node (lf 927848736091652124) (lf 134148203626538) (lf 927848736091652124) (lf 927848736091652124)))))) (node (node (node (node (node (lf 1597573) (lf 1134996726765027356) (lf 945863679390810154) (lf 1597573)) (node (lf 61026049777679) (lf 7895981169550786134046) (lf 61026049777679) (lf 61026049777679)) (node (lf 52232104534087) (lf 76968230027276) (lf 52232104534087) (lf 52232104534087)) (node (lf 69827377979483) (lf 1108000964973576212) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 96216999387275) (lf 837768497676632116) (lf 7748524331441874059332) (lf 96216999387275)) (node (lf 1107989974287310998) (lf 88519813742600) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 48934106587207) (lf 9002920912068589207564) (lf 48934106587207) (lf 48934106587207)) (node (lf 3293455) (lf 882787997719232534) (lf 3293455) (lf 3293455))) (node (node (lf 117659959279767) (lf 1135026963804553306) (lf 117659959279767) (lf 117659959279767)) (node (lf 4228341807) (lf 137449758998564) (lf 4228341807) (lf 4228341807)) (node (lf 6241869909) (lf 891790796242894862) (lf 6241869909) (lf 6241869909)) (node (lf 3260747) (lf 7305793443383040573466) (lf 3260747) (lf 3260747))) (node (node (lf 270367) (lf 7600770210677578252312) (lf 270367) (lf 270367)) (node (lf 117661570228418) (lf 1125974681820758024) (lf 117661570228418) (lf 117661570228418)) (node (lf 132507057873101) (lf 1125984577425457172) (lf 132507057873101) (lf 132507057873101)) (node (lf 3506559) (lf 111058056986660) (lf 3506559) (lf 3506559)))) (node (node (node (lf 92919001325701) (lf 954852741804097566) (lf 1126010965704917034) (lf 92919001325701)) (node (lf 3288670225) (lf 7822257243650597011486) (lf 3288670225) (lf 3288670225)) (node (lf 1712209) (lf 693631310845132812) (lf 1712209) (lf 1712209)) (node (lf 9372081034555501134042) (lf 7453178242589612261398) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 82209907429036952849072136) (lf 963870386754863158) (lf 9003074065242245660740) (lf 82209907429036952849072136)) (node (lf 12416622745) (lf 88520215658510) (lf 12416622745) (lf 12416622745)) (node (lf 135804250415303) (lf 78072707710990) (lf 135804250415303) (lf 135804250415303)) (node (lf 3490077) (lf 9003074039953478221846) (lf 3490077) (lf 3490077))) (node (node (lf 50029859676187) (lf 6420169578360718196752) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819226783) (lf 1098986072023400516) (lf 12819226783) (lf 12819226783)) (node (lf 6376054815) (lf 7305793436785970806798) (lf 6376054815) (lf 6376054815)) (node (lf 3359067) (lf 9002956948562189631514) (lf 3359067) (lf 3359067))) (node (node (lf 161631296618535) (lf 6420178592157042720796) (lf 161631296618535) (lf 161631296618535)) (node (lf 14564270277) (lf 747672307484622856) (lf 14564270277) (lf 14564270277)) (node (lf 1648386740299874350) (lf 891803990382395412) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 900809545336029200) (lf 91262820892710) (lf 900809545336029200) (lf 900809545336029200)))) (node (node (node (lf 24740957921293) (lf 954855490918711336) (lf 945863679390810162) (lf 24740957921293)) (node (lf 3959873587) (lf 7600842279266732589100) (lf 3959873587) (lf 3959873587)) (node (lf 16174948557) (lf 747674506776330252) (lf 16174948557) (lf 16174948557)) (node (lf 139105000128748) (lf 1107967979624366102) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 188437) (lf 918844288233209928) (lf 9224434995226674561094) (lf 188437)) (node (lf 138001394393243) (lf 107762944606228) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973385289) (lf 693632411296284686) (lf 5973385289) (lf 5973385289)) (node (lf 3522857) (lf 84669777608730) (lf 3522857) (lf 3522857))) (node (node (lf 981871590655615114) (lf 9297870661063897497616) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1548473) (lf 630578717441228808) (lf 1548473) (lf 1548473)) (node (lf 1777825) (lf 945833994456023054) (lf 1777825) (lf 1777825)) (node (lf 3285391) (lf 1125991174495322148) (lf 3285391) (lf 3285391))) (node (node (lf 12416524455) (lf 7379472334386467536924) (lf 12416524455) (lf 12416524455)) (node (lf 8634058124478226456770) (lf 1125974681820938248) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1126035163149394130) (lf 107756703334420) (lf 1126035163149394130) (lf 1126035163149394130)) (node (lf 878296495538143256) (lf 882796793812254758) (lf 878296495538143256) (lf 878296495538143256)))) (node (node (node (lf 112711552835717) (lf 1135001675037114412) (lf 1098989367538040882) (lf 112711552835717)) (node (lf 31339772796967) (lf 8043699252721969889338) (lf 31339772796967) (lf 31339772796967)) (node (lf 1744981) (lf 891789696731332620) (lf 1744981) (lf 1744981)) (node (lf 140204511772862) (lf 1098960780235456534) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 1237015) (lf 963883580894396494) (lf 1108000964973805650) (lf 1237015)) (node (lf 4094009373) (lf 891797393312587802) (lf 4094009373) (lf 4094009373)) (node (lf 52232909840411) (lf 945833992576598030) (lf 52232909840411) (lf 52232909840411)) (node (lf 3440961) (lf 909811792090578970) (lf 3440961) (lf 3440961))) (node (node (lf 1302559) (lf 6346382606463792283672) (lf 1302559) (lf 1302559)) (node (lf 117111478853765) (lf 639585921259388936) (lf 117111478853765) (lf 117111478853765)) (node (lf 1974441) (lf 1062931982679457812) (lf 1974441) (lf 1974441)) (node (lf 3219847) (lf 135247849472036) (lf 3219847) (lf 3219847))) (node (node (lf 59926403915789) (lf 8043735265026314502172) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724082885) (lf 8707773004689676255240) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114783959) (lf 1126007667169984532) (lf 17114783959) (lf 17114783959)) (node (lf 734173611149213724) (lf 9224317884044176670758) (lf 734173611149213724) (lf 734173611149213724))))) (node (node (node (node (lf 9463472261) (lf 774708756708950046) (lf 1107993268392067114) (lf 9463472261)) (node (lf 104465417232550) (lf 6641611579735509680158) (lf 104465417232550) (lf 104465417232550)) (node (lf 61028197523471) (lf 882782497342128140) (lf 61028197523471) (lf 61028197523471)) (node (lf 1702429936633724986) (lf 134148204118036) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 113811198713999) (lf 954862087988478004) (lf 7748542345840383574084) (lf 113811198713999)) (node (lf 1515577) (lf 725157614727577612) (lf 1515577) (lf 1515577)) (node (lf 47834326425623) (lf 9003074034455920082956) (lf 47834326425623) (lf 47834326425623)) (node (lf 3457297) (lf 9002902903167637831702) (lf 3457297) (lf 3457297))) (node (node (lf 84628054252200188107210760) (lf 1144052854756982908) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228309023) (lf 134151224066090) (lf 4228309023) (lf 4228309023)) (node (lf 6241820749) (lf 1098956382188945422) (lf 6241820749) (lf 6241820749)) (node (lf 3440973) (lf 9002893898167406329882) (lf 3440973) (lf 3440973))) (node (node (lf 1319071) (lf 8855148807692109463576) (lf 1319071) (lf 1319071)) (node (lf 12101460473106039095304) (lf 675614714251886600) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 132507057627309) (lf 107756703219732) (lf 132507057627309) (lf 132507057627309)) (node (lf 734172510832263184) (lf 115456103563300) (lf 734172510832263184) (lf 734172510832263184)))) (node (node (node (lf 756688309946753156) (lf 1080953531370700830) (lf 1108000964973576234) (lf 756688309946753156)) (node (lf 11879702697) (lf 9297996769550045495326) (lf 11879702697) (lf 11879702697)) (node (lf 5436465169) (lf 8707556834106585333772) (lf 5436465169) (lf 5436465169)) (node (lf 9298289549712696230074) (lf 9076491721079005593622) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 114908697059469) (lf 1144014371850010678) (lf 9076897070334237114436) (lf 114908697059469)) (node (lf 1515673) (lf 88520215904270) (lf 1515673) (lf 1515673)) (node (lf 118211661586583) (lf 6124994650483552600078) (lf 118211661586583) (lf 118211661586583)) (node (lf 3473695) (lf 1125982378402889750) (lf 3473695) (lf 3473695))) (node (node (lf 50031738740763) (lf 7822122127965194256400) (lf 50031738740763) (lf 50031738740763)) (node (lf 516153) (lf 945866983227408458) (lf 516153) (lf 516153)) (node (lf 778333) (lf 882783599672721422) (lf 778333) (lf 778333)) (node (lf 3539291) (lf 9003074042152501477402) (lf 3539291) (lf 3539291))) (node (node (lf 95668787273890) (lf 7379409283991684235292) (lf 95668787273890) (lf 95668787273890)) (node (lf 7969930299079227113608) (lf 1107960283042971656) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13577380161132323012656) (lf 1098969576328445972) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 963859940119330832) (lf 945847186716180518) (lf 963859940119330832) (lf 963859940119330832)))) (node (node (node (lf 1207006484530069517) (lf 1144006675268616232) (lf 1107993268392067122) (lf 1207006484530069517)) (node (lf 29140480991253) (lf 7527172396562072010796) (lf 29140480991253) (lf 29140480991253)) (node (lf 16174948497) (lf 8707610877302113878028) (lf 16174948497) (lf 16174948497)) (node (lf 2089087) (lf 7305658333195195957270) (lf 2089087) (lf 2089087))) (node (node (lf 221207) (lf 981894680869027912) (lf 9076743951245441122378) (lf 221207)) (node (lf 1126004373065261210) (lf 115454224113684) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564384969) (lf 7748326143371455447054) (lf 14564384969) (lf 14564384969)) (node (lf 3309867) (lf 747682203894595610) (lf 3309867) (lf 3309867))) (node (node (lf 15944730714125) (lf 7600833256674315042832) (lf 15944730714125) (lf 15944730714125)) (node (lf 1515681) (lf 7453115184498247565320) (lf 1515681) (lf 1515681)) (node (lf 1925283) (lf 1098956382189502478) (lf 1925283) (lf 1925283)) (node (lf 3408241) (lf 115454224187428) (lf 3408241) (lf 3408241))) (node (node (lf 828759099802173576) (lf 6862999529118679597084) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 8634058124478159274122) (lf 945830694041829384) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104664576213) (lf 129749620244500) (lf 139104664576213) (lf 139104664576213)) (node (lf 878300893584719896) (lf 7453376409769309945894) (lf 878300893584719896) (lf 878300893584719896)))) (node (node (node (lf 7527046280383705464964) (lf 837765199141748782) (lf 115456103563314) (lf 7527046280383705464964)) (node (lf 65424633258007) (lf 9298140900131284402234) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327135043605) (lf 76973196328972) (lf 64327135043605) (lf 64327135043605)) (node (lf 1056893) (lf 891795194289471510) (lf 1056893) (lf 1056893))) (node (node (lf 3691241495) (lf 1135020366734786638) (lf 3691241495) (lf 3691241495)) (node (lf 12685107373) (lf 10804936740) (lf 12685107373) (lf 12685107373)) (node (lf 67626072629275) (lf 1125977980355772430) (lf 67626072629275) (lf 67626072629275)) (node (lf 3547567) (lf 1098962979258712090) (lf 3547567) (lf 3547567))) (node (node (lf 86441664369572614550798350) (lf 7379400274593406222360) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 918844288368394372) (lf 693629111150739464) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16846266603) (lf 84664811470868) (lf 16846266603) (lf 16846266603)) (node (lf 3375485) (lf 1062957271447273508) (lf 3375485) (lf 3375485))) (node (node (lf 129754989985965) (lf 9371927859933582409756) (lf 129754989985965) (lf 129754989985965)) (node (lf 112713566560397) (lf 1098953083654619144) (lf 112713566560397) (lf 112713566560397)) (node (lf 140204310192311) (lf 108859033698324) (lf 140204310192311) (lf 140204310192311)) (node (lf 783715955829489692) (lf 9076897053841562697766) (lf 783715955829489692) (lf 783715955829489692))))) (node (node (node (node (lf 1122313) (lf 810737553727979550) (lf 108859033698346) (lf 1122313)) (node (lf 1450033) (lf 6862999530218191224862) (lf 1450033) (lf 1450033)) (node (lf 114912858300559) (lf 76973196083212) (lf 114912858300559) (lf 114912858300559)) (node (lf 139105067229403) (lf 1126034055449444372) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 927828394321764490) (lf 1135006073083625524) (lf 9076707919149887209540) (lf 927828394321764490)) (node (lf 3825639465) (lf 88520081571852) (lf 3825639465) (lf 3825639465)) (node (lf 65427317907479) (lf 693632409685622798) (lf 65427317907479) (lf 65427317907479)) (node (lf 3408153) (lf 9002920917566147346454) (lf 3408153) (lf 3408153))) (node (node (lf 828750302635278472) (lf 6346364587667236257808) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8523341855) (lf 129753177489458) (lf 8523341855) (lf 8523341855)) (node (lf 6241755165) (lf 891790796242960398) (lf 6241755165) (lf 6241755165)) (node (lf 3440975) (lf 7748524308352129875994) (lf 3440975) (lf 3440975))) (node (node (lf 1368227) (lf 7527046284777389129752) (lf 1368227) (lf 1368227)) (node (lf 13490512069) (lf 675614718278418440) (lf 13490512069) (lf 13490512069)) (node (lf 1080994218401956012) (lf 129749620129812) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 774708755769425936) (lf 129749754937380) (lf 774708755769425936) (lf 774708755769425936)))) (node (node (node (lf 900812294652559497) (lf 774711505823563816) (lf 1126029657402867754) (lf 900812294652559497)) (node (lf 11879686289) (lf 8043699237328807100446) (lf 11879686289) (lf 11879686289)) (node (lf 7583965257) (lf 882782497342259212) (lf 7583965257) (lf 7583965257)) (node (lf 114852675792889672658419772) (lf 82466727821334) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 114908697043081) (lf 954865386523361338) (lf 9002920943954426413126) (lf 114908697043081)) (node (lf 67624059232283) (lf 78073983516686) (lf 67624059232283) (lf 67624059232283)) (node (lf 972895731106496662) (lf 7305586271203111387150) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3211559) (lf 747682203089272858) (lf 3211559) (lf 3211559))) (node (node (lf 120407194837147) (lf 6420178585559972954128) (lf 120407194837147) (lf 120407194837147)) (node (lf 466977) (lf 134151224066158) (lf 466977) (lf 466977)) (node (lf 761945) (lf 8707754993589701623822) (lf 761945) (lf 761945)) (node (lf 3440993) (lf 1125984577426145306) (lf 3440993) (lf 3440993))) (node (node (lf 26940786663461) (lf 7895918118056491204636) (lf 26940786663461) (lf 26940786663461)) (node (lf 1486237360290627659) (lf 747672312316477448) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16174948529) (lf 107756703268884) (lf 16174948529) (lf 16174948529)) (node (lf 1144003925214478352) (lf 909818389160411174) (lf 1144003925214478352) (lf 1144003925214478352)))) (node (node (node (lf 112709673787531) (lf 837764099630121004) (lf 1062958370958917682) (lf 112709673787531)) (node (lf 93091568025198314593337364) (lf 7600959373956556062766) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1522266157846528083) (lf 882782497342308364) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 69826975227999) (lf 9076545764274534137878) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 679963) (lf 927853684363739212) (lf 1098989367538335818) (lf 679963)) (node (lf 1548349) (lf 137449758998548) (lf 1548349) (lf 1548349)) (node (lf 1777877) (lf 9076491716680959082510) (lf 1777877) (lf 1777877)) (node (lf 3424567) (lf 8707610884998695272474) (lf 3424567) (lf 3424567))) (node (node (lf 85837127663781805736280084) (lf 7527055287578597376016) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1630403) (lf 5534662808028219293704) (lf 1630403) (lf 1630403)) (node (lf 133056612024482) (lf 82465788182548) (lf 133056612024482) (lf 133056612024482)) (node (lf 3506545) (lf 137447141097508) (lf 3506545) (lf 3506545))) (node (node (lf 163831125213227) (lf 8043618171436002656284) (lf 163831125213227) (lf 163831125213227)) (node (lf 42336231399437) (lf 1107960283043086344) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104664330421) (lf 137447141163028) (lf 139104664330421) (lf 139104664330421)) (node (lf 900809545872900120) (lf 9076689888258703278118) (lf 900809545872900120) (lf 900809545872900120)))) (node (node (node (lf 1171471) (lf 927848737299611694) (lf 129749754937394) (lf 1171471)) (node (lf 101717107859607) (lf 9298113888429124780108) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704738771155) (lf 7453367388276404027404) (lf 134704738771155) (lf 134704738771155)) (node (lf 3482023) (lf 82470754467862) (lf 3482023) (lf 3482023))) (node (node (lf 100615985504407) (lf 1080980469741125716) (lf 100615985504407) (lf 100615985504407)) (node (lf 12685058205) (lf 108862456250404) (lf 12685058205) (lf 12685058205)) (node (lf 120410684874907) (lf 7453232281387094294542) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293511) (lf 891797393312727066) (lf 3293511) (lf 3293511))) (node (node (lf 105014032031887) (lf 8043483061248158040088) (lf 105014032031887) (lf 105014032031887)) (node (lf 47834058006599) (lf 882780298318872584) (lf 47834058006599) (lf 47834058006599)) (node (lf 1941613) (lf 882790193923571732) (lf 1941613) (lf 1941613)) (node (lf 3473789) (lf 1126007667169984548) (lf 3473789) (lf 3473789))) (node (node (lf 1062952877965025420) (lf 7600815249972386922526) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 130306155323533) (lf 6124958620587021942796) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023641) (lf 945866977925742612) (lf 2023641) (lf 2023641)) (node (lf 900809546141335580) (lf 115454224252970) (lf 900809546141335580) (lf 900809546141335580))))) (node (node (node (node (lf 40134926082057) (lf 900809546275553310) (lf 1062960569982205994) (lf 40134926082057)) (node (lf 7583703087) (lf 8043591150937750011934) (lf 7583703087) (lf 7583703087)) (node (lf 936862535504150670) (lf 675616913275142156) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 140204578791643) (lf 693636808805924886) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 9346855575561) (lf 918834390481076278) (lf 9002956971651933814852) (lf 9346855575561)) (node (lf 12416639145) (lf 891789696731193356) (lf 12416639145) (lf 12416639145)) (node (lf 103367511432038939215052822) (lf 882783596853755918) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3375389) (lf 945838392502534166) (lf 3375389) (lf 3375389))) (node (node (lf 972878685320454280) (lf 7600743184681767469072) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 17114325179) (lf 909834887673495620) (lf 17114325179) (lf 17114325179)) (node (lf 8523604059) (lf 78072707956750) (lf 8523604059) (lf 8523604059)) (node (lf 3391829) (lf 9076707896060143026202) (lf 3391829) (lf 3391829))) (node (node (lf 3557138469) (lf 7600842268271616311320) (lf 3557138469) (lf 3557138469)) (node (lf 14564270279) (lf 693629112224530440) (lf 14564270279) (lf 14564270279)) (node (lf 69826572574767) (lf 137447141048340) (lf 69826572574767) (lf 69826572574767)) (node (lf 810737552788455440) (lf 134148204118052) (lf 810737552788455440) (lf 810737552788455440)))) (node (node (node (lf 10403045515) (lf 837761900606865448) (lf 1108019656671526954) (lf 10403045515)) (node (lf 16174686353) (lf 9298140884738121613342) (lf 16174686353) (lf 16174686353)) (node (lf 14027448521) (lf 1062926485121433612) (lf 14027448521) (lf 14027448521)) (node (lf 139105067245805) (lf 945838390623109142) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 7674566190327676371080) (lf 1080966176089964602) (lf 945864780781600838) (lf 7674566190327676371080)) (node (lf 67623924949019) (lf 2416189460) (lf 67623924949019) (lf 67623924949019)) (node (lf 1777753) (lf 9076473702282449567758) (lf 1777753) (lf 1777753)) (node (lf 3326247) (lf 891797393312612378) (lf 3326247) (lf 3326247))) (node (node (lf 102815008776331) (lf 7526983229984559317008) (lf 102815008776331) (lf 102815008776331)) (node (lf 1564861) (lf 1126035157578367094) (lf 1564861) (lf 1564861)) (node (lf 729121) (lf 8707773007988211138574) (lf 729121) (lf 729121)) (node (lf 3539297) (lf 909818389160312868) (lf 3539297) (lf 3539297))) (node (node (lf 10920724719606218129416) (lf 9371657643955939688476) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 120410416455883) (lf 882780298319052808) (lf 120410416455883) (lf 120410416455883)) (node (lf 16443662547) (lf 129749620178964) (lf 16443662547) (lf 16443662547)) (node (lf 878288798956634136) (lf 1107976775717503014) (lf 878288798956634136) (lf 878288798956634136)))) (node (node (node (lf 112709673787525) (lf 954857689941966892) (lf 1126008766681628722) (lf 112709673787525)) (node (lf 16376070325) (lf 9297996781644673400884) (lf 16376070325) (lf 16376070325)) (node (lf 981902380739748034) (lf 1062926485121482764) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 115457138711704186097745982) (lf 891795194289405974) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 29139004497941) (lf 1080976071694614604) (lf 9224480033421971603530) (lf 29139004497941)) (node (lf 8389107771) (lf 1107967979624341526) (lf 8389107771) (lf 8389107771)) (node (lf 1777817) (lf 78068681310222) (lf 1777817) (lf 1777817)) (node (lf 3506491) (lf 9224119719063502241818) (lf 3506491) (lf 3506491))) (node (node (lf 87971467575436) (lf 8043681215233716191248) (lf 87971467575436) (lf 87971467575436)) (node (lf 46734412161093) (lf 639585916695986184) (lf 46734412161093) (lf 46734412161093)) (node (lf 958533) (lf 882787994900283412) (lf 958533) (lf 958533)) (node (lf 3277175) (lf 115454224252964) (lf 3277175) (lf 3277175))) (node (node (lf 33538124898341) (lf 8043681221830785957916) (lf 33538124898341) (lf 33538124898341)) (node (lf 59928551661581) (lf 9002893888271801679880) (lf 59928551661581) (lf 59928551661581)) (node (lf 205617131085878) (lf 1062957271447273492) (lf 205617131085878) (lf 205617131085878)) (node (lf 963877532842246168) (lf 9224281855247157641254) (lf 963877532842246168) (lf 963877532842246168)))) (node (node (node (lf 43433863667727) (lf 1080959579020197934) (lf 135247849963570) (lf 43433863667727)) (node (lf 135802505322647) (lf 630578723279699976) (lf 135802505322647) (lf 135802505322647)) (node (lf 118761551708356) (lf 7748524300655548481548) (lf 118761551708356) (lf 118761551708356)) (node (lf 3293453) (lf 7305793441184017317910) (lf 3293453) (lf 3293453))) (node (node (lf 100066162573463) (lf 1080981569252753494) (lf 100066162573463) (lf 100066162573463)) (node (lf 16980091037) (lf 10805428260) (lf 16980091037) (lf 16980091037)) (node (lf 120410617757850) (lf 9076545759876487626766) (lf 120410617757850) (lf 120410617757850)) (node (lf 3539273) (lf 84669777723418) (lf 3539273) (lf 3539273))) (node (node (lf 855771900802187414) (lf 6641539518842936737816) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 179226167328839) (lf 1062924286098046984) (lf 179226167328839) (lf 179226167328839)) (node (lf 68727060930605) (lf 1062934181702746132) (lf 68727060930605) (lf 68727060930605)) (node (lf 3383707) (lf 108859033698340) (lf 3383707) (lf 3383707))) (node (node (lf 34637770743847) (lf 6862963501421172195358) (lf 34637770743847) (lf 34637770743847)) (node (lf 1062963875027697804) (lf 639588120282644492) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16443449529) (lf 1126010965704917012) (lf 16443449529) (lf 16443449529)) (node (lf 954852741669879836) (lf 135247849472042) (lf 954852741669879836) (lf 954852741669879836)))))) (node (node (node (node (node (lf 1335435) (lf 1144003926019784732) (lf 1062957271447273514) (lf 1335435)) (node (lf 97318524477583) (lf 8043555122140730982430) (lf 97318524477583) (lf 97318524477583)) (node (lf 61028197556295) (lf 747674506507747340) (lf 61028197556295) (lf 61028197556295)) (node (lf 69827377979451) (lf 1126015363751493652) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 113809185431691) (lf 900818892459933748) (lf 8707755023276515573828) (lf 113809185431691)) (node (lf 1107986675685179542) (lf 1107974028146950152) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 48934106488855) (lf 8707809035685718540300) (lf 48934106488855) (lf 48934106488855)) (node (lf 3375377) (lf 9002893895968383074326) (lf 3375377) (lf 3375377))) (node (node (lf 1253401) (lf 1144034163059310682) (lf 1253401) (lf 1253401)) (node (lf 4228341791) (lf 91266847391777) (lf 4228341791) (lf 4228341791)) (node (lf 6241869901) (lf 909805195020812302) (lf 6241869901) (lf 6241869901)) (node (lf 3293515) (lf 7748515301152875118618) (lf 3293515) (lf 3293515))) (node (node (lf 270365) (lf 7822131139562495524888) (lf 270365) (lf 270365)) (node (lf 1646665) (lf 675614713312362504) (lf 1646665) (lf 1646665)) (node (lf 132507057873069) (lf 91262015537172) (lf 132507057873069) (lf 132507057873069)) (node (lf 3539327) (lf 1098989367538040868) (lf 3539327) (lf 3539327)))) (node (node (node (lf 92919001391241) (lf 954870333990141982) (lf 1062964968028782634) (lf 92919001391241)) (node (lf 7583703081) (lf 7896044219945569435678) (lf 7583703081) (lf 7583703081)) (node (lf 5436465229) (lf 693631311247785996) (lf 5436465229) (lf 5436465229)) (node (lf 9372081034555501134010) (lf 7748326147769501958166) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 82209907429036952849055752) (lf 981884785264377910) (lf 9076861041537218084932) (lf 82209907429036952849055752)) (node (lf 1515701) (lf 693632416597884942) (lf 1515701) (lf 1515701)) (node (lf 119311441649815) (lf 1098956382188765198) (lf 119311441649815) (lf 119311441649815)) (node (lf 3359007) (lf 9076861016248450646038) (lf 3359007) (lf 3359007))) (node (node (lf 50031738724379) (lf 6862891436130552741904) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325167) (lf 909835981346619425) (lf 17114325167) (lf 17114325167)) (node (lf 8523604047) (lf 7453367389375915655182) (lf 8523604047) (lf 8523604047)) (node (lf 3391835) (lf 9076743924857162055706) (lf 3391835) (lf 3391835))) (node (node (lf 161631833489447) (lf 6641539521041959993372) (lf 161631833489447) (lf 161631833489447)) (node (lf 13490495625) (lf 74770146426888) (lf 13490495625) (lf 13490495625)) (node (lf 1974385) (lf 909818389160312852) (lf 1974385) (lf 1974385)) (node (lf 918823943845543952) (lf 882796790993469478) (lf 918823943845543952) (lf 918823943845543952)))) (node (node (node (lf 42333143965709) (lf 963862690173468712) (lf 1062957271447273522) (lf 42333143965709)) (node (lf 1482805) (lf 6862999537914772619308) (lf 1482805) (lf 1482805)) (node (lf 14027432081) (lf 747674507313201164) (lf 14027432081) (lf 14027432081)) (node (lf 139105000128700) (lf 1125982378402283542) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 221205) (lf 927851485340483656) (lf 1098987168515080262) (lf 221205)) (node (lf 138001528610971) (lf 108856349040660) (lf 138001528610971) (lf 138001528610971)) (node (lf 5973385241) (lf 7231817309306648477710) (lf 5973385241) (lf 5973385241)) (node (lf 3195179) (lf 1098962979258662938) (lf 3195179) (lf 3195179))) (node (node (lf 981886983952629915) (lf 6420223621556246741008) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1548465) (lf 630578717978099720) (lf 1548465) (lf 1548465)) (node (lf 1712289) (lf 9224317870850037137422) (lf 1712289) (lf 1712289)) (node (lf 3309935) (lf 3355787300) (lf 3309935) (lf 3309935))) (node (node (lf 11342766217) (lf 8043555121041219354652) (lf 11342766217) (lf 11342766217)) (node (lf 8043708269824413548682) (lf 882780298319118344) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007157) (lf 108856349179924) (lf 2007157) (lf 2007157)) (node (lf 783715955561054232) (lf 9002893904764476096550) (lf 783715955561054232) (lf 783715955561054232)))) (node (node (node (lf 112711552966797) (lf 1144008874291871788) (lf 1107996566926999602) (lf 112711552966797)) (node (lf 34638307680295) (lf 9298077849736501100602) (lf 34638307680295) (lf 34638307680295)) (node (lf 64327135158341) (lf 909804095509250060) (lf 64327135158341) (lf 64327135158341)) (node (lf 17114808510) (lf 1107967979624415254) (lf 17114808510) (lf 17114808510))) (node (node (lf 30238650343447) (lf 981897979403911246) (lf 9224480037820018114642) (lf 30238650343447)) (node (lf 8389107757) (lf 91270269943844) (lf 8389107757) (lf 8389107757)) (node (lf 67626072694859) (lf 1062927584633061390) (lf 67626072694859) (lf 67626072694859)) (node (lf 3473729) (lf 945840589646413850) (lf 3473729) (lf 3473729))) (node (node (lf 17044242358287) (lf 6420169582758764707864) (lf 17044242358287) (lf 17044242358287)) (node (lf 117111747289221) (lf 9002650693891923230728) (lf 117111747289221) (lf 117111747289221)) (node (lf 16174882985) (lf 82470754238484) (lf 16174882985) (lf 16174882985)) (node (lf 3277179) (lf 137447141163044) (lf 3277179) (lf 3277179))) (node (node (lf 130304007577741) (lf 9298113862040845713436) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323595) (lf 909801898902110216) (lf 130306155323595) (lf 130306155323595)) (node (lf 17114783927) (lf 909835981346619412) (lf 17114783927) (lf 17114783927)) (node (lf 878288799225069596) (lf 1062940778907402278) (lf 878288799225069596) (lf 878288799225069596))))) (node (node (node (node (lf 13221568645) (lf 878296495940796446) (lf 1126007667169984554) (lf 13221568645)) (node (lf 96768768655502) (lf 6862972508620426952734) (lf 96768768655502) (lf 96768768655502)) (node (lf 100949364644900102929465358) (lf 891789696731086860) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140204713140459) (lf 135247849963540) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 96217938911371) (lf 963869287243235380) (lf 8707773037675025088580) (lf 96217938911371)) (node (lf 3825655861) (lf 88520081440780) (lf 3825655861) (lf 3825655861)) (node (lf 65426781003799) (lf 9076861010750892507148) (lf 65426781003799) (lf 65426781003799)) (node (lf 3490065) (lf 9076689879462610255894) (lf 3490065) (lf 3490065))) (node (node (lf 84628054252200188107194376) (lf 5756068777307456864272) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8523341879) (lf 107762944606258) (lf 8523341879) (lf 8523341879)) (node (lf 8389369941) (lf 1107963581577904142) (lf 8389369941) (lf 8389369941)) (node (lf 3457357) (lf 9076680874462378754074) (lf 3457357) (lf 3457357))) (node (node (lf 1319069) (lf 9297870665461944008728) (lf 1319069) (lf 1319069)) (node (lf 12101460473106039078920) (lf 7305586267904576503816) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 139104127393965) (lf 108856349065236) (lf 139104127393965) (lf 139104127393965)) (node (lf 734173610343907344) (lf 1098993765584617508) (lf 734173610343907344) (lf 734173610343907344)))) (node (node (node (lf 900803498022609028) (lf 1134996726899245086) (lf 1126015363751493674) (lf 900803498022609028)) (node (lf 11879702673) (lf 9371783745845017919518) (lf 11879702673) (lf 11879702673)) (node (lf 5436448841) (lf 9224065668171392303116) (lf 5436448841) (lf 5436448841)) (node (lf 9372076526007534436538) (lf 9224065673668950442006) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 114908697059465) (lf 900822190994817082) (lf 9224471022924181962820) (lf 114908697059465)) (node (lf 1531963) (lf 78073983025166) (lf 1531963) (lf 1531963)) (node (lf 135804116164759) (lf 675618012249899022) (lf 135804116164759) (lf 135804116164759)) (node (lf 3490079) (lf 9076897045045469675542) (lf 3490079) (lf 3490079))) (node (node (lf 6107389979) (lf 8043483056850111528976) (lf 6107389979) (lf 6107389979)) (node (lf 516129) (lf 1098989370558283850) (lf 516129) (lf 516129)) (node (lf 778329) (lf 9002893891570336563214) (lf 778329) (lf 778329)) (node (lf 3318163) (lf 9076861018447473901594) (lf 3318163) (lf 3318163))) (node (node (lf 100066833784994) (lf 7526983236581629083676) (lf 100066833784994) (lf 100066833784994)) (node (lf 1663051) (lf 1125974681820889096) (lf 1663051) (lf 1663051)) (node (lf 13577380161132188794928) (lf 1107976775717404692) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 981874338628845584) (lf 1062940778772643878) (lf 981874338628845584) (lf 981874338628845584)))) (node (node (node (lf 1207006484530167821) (lf 783720904101576748) (lf 1126007667169984562) (lf 1207006484530167821)) (node (lf 64324987412517) (lf 9298140892434703007788) (lf 64324987412517) (lf 64324987412517)) (node (lf 8855378520966094717072) (lf 747674511339733004) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 69827243729007) (lf 7748380190965030502422) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 417815) (lf 1080973872671359048) (lf 1062960570116702282) (lf 417815)) (node (lf 1126004373065261210) (lf 115459526115348) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1777879) (lf 8707556835206096961550) (lf 1777879) (lf 1777879)) (node (lf 3326251) (lf 7231871359099246788634) (lf 3326251) (lf 3326251))) (node (node (lf 33537051025421) (lf 8043555114444149587984) (lf 33537051025421) (lf 33537051025421)) (node (lf 1450145) (lf 8707493781512778776584) (lf 1450145) (lf 1450145)) (node (lf 1990851) (lf 1107963581578461198) (lf 1990851) (lf 1990851)) (node (lf 3441009) (lf 7382319140) (lf 3441009) (lf 3441009))) (node (node (lf 32438747504683) (lf 8043591149838238384156) (lf 32438747504683) (lf 32438747504683)) (node (lf 1679437) (lf 1062924286098292744) (lf 1679437) (lf 1679437)) (node (lf 16980549845) (lf 7382384660) (lf 16980549845) (lf 16980549845)) (node (lf 819744752580083736) (lf 7748524314949199642662) (lf 819744752580083736) (lf 819744752580083736)))) (node (node (node (lf 7527046286980976582794) (lf 900815593925050414) (lf 1098993765584617522) (lf 7527046286980976582794)) (node (lf 34638307581975) (lf 9371927876426256826426) (lf 34638307581975) (lf 34638307581975)) (node (lf 102762974726248130400632852) (lf 1098955282677383180) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1056881) (lf 909809593067388950) (lf 1056881) (lf 1056881))) (node (node (lf 5838725143) (lf 1144027565989544014) (lf 5838725143) (lf 5838725143)) (node (lf 12685107357) (lf 107756703219745) (lf 12685107357) (lf 12685107357)) (node (lf 104576584825608357357961242) (lf 747675606824828942) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3211591) (lf 1107970178647670810) (lf 3211591) (lf 3211591))) (node (node (lf 86441664369572614550765582) (lf 7526974227183351070744) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 954873085387358340) (lf 74769206771720) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15906726091) (lf 747682203089190932) (lf 15906726091) (lf 15906726091)) (node (lf 3391869) (lf 107759522054180) (lf 3391869) (lf 3391869))) (node (node (lf 129754184654988) (lf 6420223629252828135454) (lf 129754184654988) (lf 129754184654988)) (node (lf 130305886871693) (lf 1107960283043577864) (lf 130305886871693) (lf 130305886871693)) (node (lf 1144050111280234678) (lf 1098987168514752532) (lf 1144050111280234678) (lf 1144050111280234678)) (node (lf 810737553593761820) (lf 107756703334442) (lf 810737553593761820) (lf 810737553593761820))))) (node (node (node (node (lf 22541666230281) (lf 819744752982736926) (lf 1098987168514752554) (lf 22541666230281)) (node (lf 3288719405) (lf 7379508364282998194206) (lf 3288719405) (lf 3288719405)) (node (lf 114912858267791) (lf 1098955282677137420) (lf 114912858267791) (lf 114912858267791)) (node (lf 139105067163867) (lf 1126035154961088532) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 927837190414786698) (lf 1144013272338382900) (lf 9224281871739832057924) (lf 927837190414786698)) (node (lf 3825639449) (lf 88520081686540) (lf 3825639449) (lf 3825639449)) (node (lf 65426780905495) (lf 78067741655054) (lf 65426780905495) (lf 65426780905495)) (node (lf 3424537) (lf 9076707893861119770646) (lf 3424537) (lf 3424537))) (node (node (lf 972865490711134344) (lf 6420151563962208682000) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12819325111) (lf 134151224066098) (lf 12819325111) (lf 12819325111)) (node (lf 8389369885) (lf 909805195020877838) (lf 8389369885) (lf 8389369885)) (node (lf 3457359) (lf 8707755000186771390490) (lf 3457359) (lf 3457359))) (node (node (lf 29140078370853) (lf 7600833261072361553944) (lf 29140078370853) (lf 29140078370853)) (node (lf 110514274869385) (lf 9002686722688942260232) (lf 110514274869385) (lf 110514274869385)) (node (lf 1135037413930401964) (lf 7382269972) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 878296495001272336) (lf 1099008059235991588) (lf 878296495001272336) (lf 878296495001272336)))) (node (node (node (lf 9597722763) (lf 783718705078321192) (lf 134148204118058) (lf 9597722763)) (node (lf 16174686381) (lf 8043735266125826129950) (lf 16174686381) (lf 16174686381)) (node (lf 5436416017) (lf 891789696731217932) (lf 5436416017) (lf 5436416017)) (node (lf 114852675792889672658288700) (lf 882787994900398102) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 114910844559501) (lf 963872585778118714) (lf 9076707920249398837318) (lf 114910844559501)) (node (lf 34638576115755) (lf 1098956383061966862) (lf 34638576115755) (lf 34638576115755)) (node (lf 1108004270019068054) (lf 7453160223793056235534) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3227943) (lf 84665214205978) (lf 3227943) (lf 3227943))) (node (node (lf 102814874558603) (lf 6641539514444890226704) (lf 102814874558603) (lf 102814874558603)) (node (lf 1056825) (lf 137449758998638) (lf 1056825) (lf 1056825)) (node (lf 761937) (lf 891790798927478798) (lf 761937) (lf 761937)) (node (lf 3473761) (lf 91262820859940) (lf 3473761) (lf 3473761))) (node (node (lf 22542605918217) (lf 8043492070646436053020) (lf 22542605918217) (lf 22542605918217)) (node (lf 181424653697099) (lf 9076545756577952743432) (lf 181424653697099) (lf 181424653697099)) (node (lf 132506990543024) (lf 108856349114388) (lf 132506990543024) (lf 132506990543024)) (node (lf 734172511369134104) (lf 945847186716246054) (lf 734172511369134104) (lf 734172511369134104)))) (node (node (node (lf 95118293049483) (lf 900814494413422636) (lf 108859033698354) (lf 95118293049483)) (node (lf 12617973941) (lf 9372026949020989390894) (lf 12617973941) (lf 12617973941)) (node (lf 120410953392339) (lf 891789696731267084) (lf 120410953392339) (lf 120410953392339)) (node (lf 115457138711704186634747998) (lf 9224119716864478986262) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 679987) (lf 954875282128011340) (lf 1107996566927294538) (lf 679987)) (node (lf 4094124085) (lf 82465788272662) (lf 4094124085) (lf 4094124085)) (node (lf 14564368537) (lf 9224065669270903930894) (lf 14564368537) (lf 14564368537)) (node (lf 3359035) (lf 747682207921127450) (lf 3359035) (lf 3359035))) (node (node (lf 85837127663781805736280076) (lf 9371729694952907980816) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1663171) (lf 5682236760618164142088) (lf 1663171) (lf 1663171)) (node (lf 958573) (lf 747680004065902612) (lf 958573) (lf 958573)) (node (lf 3539313) (lf 107756703334436) (lf 3539313) (lf 3539313))) (node (node (lf 163831125229611) (lf 8855274910680699322396) (lf 163831125229611) (lf 163831125229611)) (node (lf 59929625469003) (lf 1125974681821003784) (lf 59929625469003) (lf 59929625469003)) (node (lf 1135041812513849524) (lf 891820483057057812) (lf 1135041812513849524) (lf 1135041812513849524)) (node (lf 927831143637172248) (lf 9224263840848648126502) (lf 927831143637172248) (lf 927831143637172248)))) (node (node (node (lf 25840603766799) (lf 954858789453594670) (lf 1099008059235991602) (lf 25840603766799)) (node (lf 135802102669479) (lf 10805583892) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470319301) (lf 7748515293456293724172) (lf 134704470319301) (lf 134704470319301)) (node (lf 3514795) (lf 1098960780235522070) (lf 3514795) (lf 3514795))) (node (node (lf 118208171548823) (lf 1135023665269669972) (lf 118208171548823) (lf 118208171548823)) (node (lf 16980091061) (lf 111061479538724) (lf 16980091061) (lf 16980091061)) (node (lf 138003407855771) (lf 8707610878401625505806) (lf 138003407855771) (lf 138003407855771)) (node (lf 3342663) (lf 909811792090644506) (lf 3342663) (lf 3342663))) (node (node (lf 105014031999119) (lf 6198817661073102192664) (lf 105014031999119) (lf 105014031999119)) (node (lf 1468220762757857351) (lf 891787497707831304) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 7584194637) (lf 891797393312530452) (lf 7584194637) (lf 7584194637)) (node (lf 3506557) (lf 909835981346619428) (lf 3506557) (lf 3506557))) (node (node (lf 1433647) (lf 7895963155152276619294) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 639588115719241740) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023609) (lf 1062960569982205972) (lf 2023609) (lf 2023609)) (node (lf 918823944650850332) (lf 129749620244522) (lf 918823944650850332) (lf 918823944650850332))))) (node (node (node (node (lf 84122371432581) (lf 918823944785068062) (lf 111058056986666) (lf 84122371432581)) (node (lf 3288703017) (lf 8043600158137004769310) (lf 3288703017) (lf 3288703017)) (node (lf 114363102478478) (lf 7748308127873434304524) (lf 114363102478478) (lf 114363102478478)) (node (lf 140204578660539) (lf 693636809342795798) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 44531361882121) (lf 927841589735833654) (lf 9076743947946906239044) (lf 44531361882121)) (node (lf 12416639129) (lf 891801246301208588) (lf 12416639129) (lf 12416639129)) (node (lf 119311441748167) (lf 891790796242714638) (lf 119311441748167) (lf 119311441748167)) (node (lf 3391773) (lf 9002956946363166375958) (lf 3391773) (lf 3391773))) (node (node (lf 1269787) (lf 8043465042451602014224) (lf 1269787) (lf 1269787)) (node (lf 12819292335) (lf 945863679390810145) (lf 12819292335) (lf 12819292335)) (node (lf 6376087583) (lf 1098956382189010958) (lf 6376087583) (lf 6376087583)) (node (lf 3539285) (lf 9224281848650087874586) (lf 3539285) (lf 3539285))) (node (node (lf 1315079681447624741) (lf 8043618169236979400728) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 13490512009) (lf 693629112761401352) (lf 13490512009) (lf 13490512009)) (node (lf 62129856700463) (lf 91262283989012) (lf 62129856700463) (lf 62129856700463)) (node (lf 819744752043212816) (lf 135247849963556) (lf 819744752043212816) (lf 819744752043212816)))) (node (node (node (lf 13624270987) (lf 900812295390167080) (lf 1126034055449444394) (lf 13624270987)) (node (lf 8855234388183685070992) (lf 9371927861033094037534) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16174948559) (lf 76973196214284) (lf 16174948559) (lf 16174948559)) (node (lf 139105067245757) (lf 1062931982679572502) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 7674638256168252850316) (lf 1135009371618508858) (lf 9224317901636362715206) (lf 7674638256168252850316)) (node (lf 67623924883483) (lf 2818842644) (lf 67623924883483) (lf 67623924883483)) (node (lf 5973401685) (lf 693632410356760590) (lf 5973401685) (lf 5973401685)) (node (lf 3408169) (lf 909811792090529818) (lf 3408169) (lf 3408169))) (node (node (lf 120407194820747) (lf 7822131135164449013776) (lf 120407194820747) (lf 120407194820747)) (node (lf 1564857) (lf 630578715964833800) (lf 1564857) (lf 1564857)) (node (lf 663585) (lf 909805197436993550) (lf 663585) (lf 663585)) (node (lf 3211631) (lf 91266847391780) (lf 3211631) (lf 3211631))) (node (node (lf 97318121824393) (lf 6862945485923151052828) (lf 97318121824393) (lf 97318121824393)) (node (lf 129206509478091) (lf 74774173007880) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846348531) (lf 7382319124) (lf 16846348531) (lf 16846348531)) (node (lf 756694357796782104) (lf 7453367402570055188518) (lf 756694357796782104) (lf 756694357796782104)))) (node (node (node (lf 95118293082253) (lf 963864889196724268) (lf 945866977925742642) (lf 95118293082253)) (node (lf 16376103093) (lf 9371783757939645825076) (lf 16376103093) (lf 16376103093)) (node (lf 1089988771796639938) (lf 76973196263436) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 115457138711701987074490430) (lf 945838390623158294) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 46731190542357) (lf 1135019267223158860) (lf 1062964968163213394) (lf 46731190542357)) (node (lf 4094074925) (lf 1107967980363235350) (lf 4094074925) (lf 4094074925)) (node (lf 1794139) (lf 882783596853886990) (lf 1794139) (lf 1794139)) (node (lf 3350935) (lf 84665751126042) (lf 3350935) (lf 3350935))) (node (node (lf 103364831715482) (lf 7600977371862391160848) (lf 103364831715482) (lf 103364831715482)) (node (lf 5167980613) (lf 639585917232857096) (lf 5167980613) (lf 5167980613)) (node (lf 958501) (lf 891795194289242132) (lf 958501) (lf 958501)) (node (lf 3309943) (lf 129749620244516) (lf 3309943) (lf 3309943))) (node (node (lf 24741897609229) (lf 7822338307344378200092) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947140) (lf 8707754990291166740488) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 205616661053494) (lf 107759522054164) (lf 205616661053494) (lf 205616661053494)) (node (lf 981874339165716504) (lf 945847188595556390) (lf 981874339165716504) (lf 981874339165716504)))) (node (node (node (lf 1216014783430656015) (lf 1135002774548742190) (lf 1108019656671526962) (lf 1216014783430656015)) (node (lf 135801968320663) (lf 88519813005320) (lf 135801968320663) (lf 135801968320663)) (node (lf 134154915848402) (lf 8707754992490189996044) (lf 134154915848402) (lf 134154915848402)) (node (lf 3326221) (lf 7453367393773962166294) (lf 3326221) (lf 3326221))) (node (node (lf 117658348617879) (lf 1135024764781297750) (lf 117658348617879) (lf 117658348617879)) (node (lf 9298010295745849426076) (lf 134148203511841) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 137453652033690) (lf 9224119712466432475150) (lf 137453652033690) (lf 137453652033690)) (node (lf 3162443) (lf 1098962979258777626) (lf 3162443) (lf 3162443))) (node (node (lf 855771900802187406) (lf 6862900447727854010392) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 963883583378350274) (lf 74774172827656) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 62129722466349) (lf 84669777526804) (lf 62129722466349) (lf 62129722466349)) (node (lf 3408255) (lf 1098987168514752548) (lf 3408255) (lf 3408255))) (node (node (lf 25841409253391) (lf 7379472335485979164702) (lf 25841409253391) (lf 25841409253391)) (node (lf 1062962225558880396) (lf 9002650696090946486284) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1777849) (lf 1062964968028782612) (lf 1777849) (lf 1777849)) (node (lf 963859940924637212) (lf 137447141163050) (lf 963859940924637212) (lf 963859940924637212)))))))
set_option maxRecDepth 524288 in
private def p35352 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x62c052416f830a05ba8c0c4352301470e0c791c2a38f064c8e651bf832646fa8d6c191235946be1ab91ae94df062c53751878cde461a8bbc18d22ed030e0c980c2817b064c05e40bb832602ea060c19301810db61a9836c817f064c05f415d831e05720b0c18f02c10f261ab83c8830306340c0417d831a05f21b5c35306d5117e1ac845e88bb0d6422e50ed8cde43b21b4c35306d10e0e1aa838287030d541c0446186b21182231c35908c50f161ab83c4879b0d5c1e6411d8322047208bc191022d04660c88118835b06540d643c786ae0f1a1e5c357079506be0ca81ae836306540d8417b831a05ea0bfc18d02fd46de0c991c68d3f0d4c34f5153832246da360c7610d811bae19d854122a61baa370c6e106751bb619d86ed0dd547ce0b88094a3e338e475e91ef82e245fa8f6c0a9012544ae01e912a9f53122c2739106842708141018fa8841f083c1a082128ce319c41bb51eb86a6459a3b4c5c30aa91c1e30687690e0d47a60069118a3cf44d40d446858e5e1a128f2c49706f9478e010800a8ebb13d41e647458e8a1d723b3c7450ecd47861be91dfa1fa1b1a8eec6ef0351474e8eb837c8eb7474c37847418eb61d028edc64f0c19476627683baa3af1bc48eac64f23a71d6c3a085a4a3a3077c0ea476b82e20412367c6cf0c1a1b7c3b551cf8c9e1692895c17101311d9638085a50e7f1d9439f4a73a23606a2538c48306f9299e1ec81e312a9293e302860b14cd257e5258607149d255689581d4927b25544af807d127929365398a4d0afa29c24adca1112b546ae0c380df0532043a34dd1ab0d35467e00c8221008a467a8c0c66f2301473611a80bea397168c1db91c9a2161d1a0e8c26b057606a487b81d0a38f113411e80c0a38b0bf432451638876458a8e1c00d02b9470622185488b5b19bc2d651bf889602fa8dec5d50c8d46ee15385d10c01058e0c78162a3730ba431c46938d4e1a4a34fc00f0d3d46de07c829f235946d6266843d0a911cb62b1856500610f8e1ae842f07c51a362a0868d02dd0e2e262835d07151ac60b584ef0e5a1ac20acc18b008e14540ac51b3830e0b940228158a363093c1298dc6a35f00ec1e351ad89a2046235ec6bd034d46ae37686fca323037c2889190a3531d54347c73b0d1d29be1148439014528fe25680fe945f0d54007839706d927b63bb86a58e761a922dcc5b90aa9276e51789ed13b604b44de4a2f947e28bc0928a6ea34f0d542aa51a586c2100233cc6790d61468e89785ae947f049c0918a3ea343062428b80dd232d46460c491908d2f1d8434b46e58dca0cea8cfc189021e029c34b87610d151b4e3be86d28d331cec34c519d843a16ba8cdc03f0015466607c811aa32f0ba40ac51958a82028c33a87368d1b1a9c39846758cea1a32396c6790e59464e3a586a78efa1a9a8c8c10f0d2a05623acc7650eb11a7e1d3836c8d2319e434846958d3e1dc434a47518cea1d428c7c00d03e9463637c87610e9d1b1633c86c4a317010400551898ac206f28c3c229087216ba3b7c7710edd46162de8554a30719e434d5181844e16ba8bfc03d029545f60b88144a23300e400546bd8d7a44641bd517b895a0e128bcc03d001545de18d813d02fd457e8ae915e939345dc16e82d9139145de4e182e713b10e161aa8384826f04dc0055175807201b28b9c2f502bf063c0af516f8a8245bc32d51718a82197c8b7c77b0e6145b60c782ef22d70c5c1a85151863e454252aca5509f943be1a5833f21dd45a603d807912f5459e2dd8554a2b30e842a4437186a610f48ac8549077a134c1b8516584da09c46234a9b95360d428b1c3bd083945864c2807713391b8e371833aa2b310f48ac854894ab117422f85c30a0128c61de83fc942328c403d8079142128c6518807714a9457e0d881cc86df0d4c1b7514ba2960cea8aec1950399456e1a98370a2b30e4c20e515786aa002a6d7c2691b5d455601c8068a2a719e439e515183560a0289ec5410d3e1dc43994739a27a054a38ec7710e3919de33b87390a811c4639d8710a29f0a3c2ed914d8676197c8a5c6e10ef71df43bd4f93877a13f27c4cf9309d23e22368c7710da145265788350a28f0af47f751458ada165a8a1c56d0b292c165828350a28316fc2aa4115832204520bcc18d02f144fe2b68554a27b1a9419d86770dd144ee18b82c8a21b0edc88681d48237064408d46818d021d94380513986a615523b4c72f0ed144de04086830de144d604086b70d071d6c34146d78efa1b5a1bfc35506fd197e335865ea2671dc434f51318cde16b4897c33b0ea21d4c37347218efa1c82896c74b0e271df4389512ba21a0ee2894c6b503a5449e00684008ddf1bbc1bc46f58e5e1bd2892c1ff03ad448e01b87628ce719cc36751218776447e88681d6a207440c1bc511d8ce61af288dc6bd06fa446633986f6a22f1d9434046ef8dea1cbc35d46718dde19c488ac70107751c0e3ad87028e331cbc38c51138402074a888c20503511d8e008800a8cf71d8c33d510fa2160eea886c6cd22171cbc3835109880e441e1dd910586fa440e87e8700a203080487886b58d8e19c435a81a4809f07941ec814d009d43fe01b800aa1fb1d9437746c98eb61b2287dc20121e243e60d490f78d8e43d63b286b4a1e7101c1be50f18402075a877c195041543b621a82270b59) (ReplayFast.packedGroup 6 0x2bc40fb820104062a542ab85c314e2078c5738c31080e2bd47bf85df08ee1d7c885926a98630ebc1db910d0e0243f43ac8c310bbe47947a084771c8648e47634f418b86117c24190f28bbf170c7bf84770362117c13184830bbd30c62e18ceb08ee118427b925c95cf3cec7a0840708ee0edc22f870109064922538c5c315ce065479c8407076e1c0487e8c312246310423b8a7108bd30c65f98ceb002211dc1bc838706dd2b9e66c8ae718623d04891847724c92a562ab83cf07b2491c0ca92312246170c54a8c4108ee45641b4523197e648c46755247986248c47a05243876e15fc2d14f3999c2448c61b4af18ab60a2c79c92430ab215dc5788403248d490e79c84550ab60a2c101855915e2337c9219247a4be0e02921c41715e249e4039d21500e53ce614592431e7211542ec81f70362098c923921f0c56120c20183b70e021d642ef5247879e0e5490f836908ae170c230847308ee49c279cc4550ab60a2c2ac92471e7208042bb840322f638dc0628d8ca48f155c22a855b0516491c93d52818e12078c922527b95ce3d041ca862b08ee49ea923c2012487490c2bb44558ab611547ae85818192364a2bbd2470aee16042d181d324ff19cc3a45235874e48d293ec4ad22f60e0c21e8072a4f7498421d8368a4bb32fc15c8cdc80e749741c1406f80e60004037527995e249862e1926108bd49ae2e1915924d549de31383230cd149d60068032a4e70bdc325527185421802933d26700d549be1cc8380a32310248c8428b8ab615642ab828b0b863dbc7ce847708c213dc76280c71b2d49b67ab80c91b19496e0648d989d8f3d8c0698ec6a2b3117c26691588517156c92d428785160cfc1435191a3220de2935c46106d249a626f83cf0771499e17c81eca4cb000c1b7915b074a4702931c47706dd498624f8548a4bf0e6492ec39d0a911ac628f86b0a46311dc918525b88aa3e3292cc47722b5495e1358b8ca4ab15ac1558600a4a70e54928c01106d9493e23b845ea3ef170c23144558ab21152055c0ab00d147360e281ac9837078c61944558ab611548e64763838a09d40d7445598361d8c8fb8455249b101c1db8701249343f4879445588aa156c8fb9249244947c622285b68ec7306c22a855b23ee4924241848b091e47d406a8af5032a0ebc75e876303c649340e992470d9a100c205910b19c20ee43b5912b23e209d410391fca49b07dc101923919c1306e92683d908aa156c8fb9249032a0ebc92786cd0b02074c0fb820301aa065406b80d118363ae23b1c3530ec5306e8ce8bf32472306a927c3530dea03548798763986e1d8c75e524d87b211542ad91f724920d4c0ca848b186e004488c80d51d7949261ca921f0702120c2019249076e1c043ac924703ee06c413185dea49710fc2db5249879e0f641b680110196301291fc0cb01a2355291dc1c1035948ce0a2818f0a9148b60658dc4a4371a143664e3981a239b222ac455245915e62ac8f6e88ab486c2ad91f7040248ec91f845501aa15e436386cd21ea442c1db83b90806101c2058ebd19c248bc01e8e3923e205c489582c7012a1c66117820c8af308040e985792396101c912445584020f3c1ec85810aee074c36386cd0e7e1c642d18407076230dc9198454a47f48ec2459224a477080491d923f2486491e1db91cb0e1215e4922c67303a5490e1ca919ea4830e441c0523f879e16042bb81d30d8e1b3439f87190b460ec422a8465247b0e541b4462b872a0e02314c62b0a9618a291dc483243d47de2ad91f6a47300f489581710126110420d52378406074a91ac00f06dd48ce23292318022456a1bbc40706ed48be13881a8a45b156c2ac91cca3e3137c27491f0a4571abc19d52298d5e1b72913c1ff0351489606b8f58a44743e40e952218196302a90fc395070548761c3837aa437156c06b8f36a433004490bc36f242b132c2a45213899e1802908c1ed10cd483e141920d853e03fa905c6c903a548260ff81d2a40f032c6e75205881244141db5203807a05c40495201836206b40ba91ff853a0a128fec2c5058e0d428fdc2fd02c547e604e804ca3ef035c7b051f58916123c71c51cd81ae3d5a8dcc48308060e123b1c0390ec546ae17d864aa33f100c1c0519d807200441a9800aa32f19dc3c25191876e0e1c1e7836ca2d30d5488c4397872e00ba8b0c3d9076d4546204837ca29f16ac3a887348efb0c3c8a746b1830a1ac239cc1870e711dc621b919e8ec30a748a8475d898e46423a9d16922c11cf6020875c8e77131c8d5438b885e0e2a1f1c50d07c51cde33691b88e5f19bc8ce472b830e465a0abc18702ad05560c3815482a7061c0a9465b8cd6196a32ec66b0cb9195e33586568cb319ac32c40a18316028231ac66d0c69029e0c580a68147062c05145a98cde16a22d7c66f0b5d043e0c4810e82170624085410d8312043231bc66d0c6d18ee336863a8c6719b431946398cda18e22d5c66f0b551bee39d872a8dbf1cec37d46af8e761aba33fc6df0cfd19f6397867c8e2f1d4c38b470f8ea61c3a391c7610e451be63b086f88dab1d8436a47278ee21c9a385c7710e151b663b886d88e4b1df439245418e7a150239ac7370a811cce39a85408e631ccc2a046e98e62150219dc6e906751b9e373833aa2470d4c891416b830a05aa0b6c18502d905a60c28168814b)) (q (ReplayFast.packedGroup 6 0x48c50989db0326250c21c82db0a8a060c8dd927126ea28f431485c7167a18dc3ba87770ea219dc32a933894270d0c2f386688dcb0404091818d0dca0c141818a13143e06ac1a7834304191b4e369864a8dcb04040918193031a250c2a3834f0dca08a456cc5b714751b96080812313a2064c0c6894305b6262c0c186e506761a5c34789e10ad228ca53bc6371479278600c8437021e27760a680a693a306343378565147504064c58193031a060c0c78349136e24bc183810113d6192c2e885cf139e279416b829701c2131c53b89c7138215944f482290dca1a5c08780190ad227724e3c017044a4d0c08746d38686183c2dc86688c63151c1a785b6820318c44c581010c520484599818f032624bc0c686d313d215ec2be89e1138e27445448019002e27742b489c093a3064c2a3819113a215a41d39127005927460c98349069e06448c7802e8da7063c0c9892f032215942b189c1006a005c5444101868619a416e866d031a063c4db8307032624bc4c581830a8e0d3c0c885d90bce17944e8810101ce0a4c2db89e915b208a415c86e10da609ca399c73326ff1c8c24d537d831a063c09681270c1226ea9bdc3430ccd4de60c9818d127208a451549d9831a063c4ec5377831a063c0c8896b024a25fa090c6030686199c09053758246145c51e498b831a063c0c8898b024625d2090c18d031e04844ed53738cea1b9a090c3490c0619249b8936f031a28a40c7812113a94dc60c6818f0c16181c96f536f831a063c30289d993b228b2527c18d031e293c4f0536d857a13b48ec864f0e0d4dae06380d51b254da69b48d9908d23dc29b4c46708d636329b3c18703160614491802913594d9626b811ca6c7080c2d15275817e49d4060536188f215229afc3eb07954d761c1843d07094d6e1798256a6b30bec9abc22b03d54d562df856d0c5d4b0e96181d6a6a70f2c21d83cca6a315b42dd863d0c594d3e0f78858a2fb00048be534d8a96118a9a5c54b054e175a9a4c43b0b8647dc90a8460a1ff003487f5347872a15aa966c47f06d11bd637a92cca68b064c0c68419012928fe2b08af68d6706340c88a3e87671acc1d9469d82aa05ac353869ca6871a5c37253418a560c540b6533f85d218da992c44126494cf601e8171257d07ce1cf838083df07bc1a381f2a67700cc01684cd0896152299cc229087216b2474c077062205ba411c4330a1a1cca3fdc82311d204943fd533789a6132c1c151bd85ee46f299ac03f08320f22999c76f0d7d4cc613c81b0a65f112c2b5532d8de20de2993d32726574cac205840d20a14cae831840920ad4ca6194817ea64f347468a84071a2d4c96117808d017d4c8e1938668a64318a431785bb0c954c7e1918664a63b0e049878384a6374aa431b53198876107a98bc02702391936326862ea62b0aa407e531389e647da988c1c703594c3e26691c0a61b102c1dd530b85de04ec0af5309864203ec0c0468188160eec3408080a60f08cc1768350a60b0b2c0a15303961e4c062b08aeca5ff13cc1e552fd85f2057a97dc5e924e14a0629a853b0a7a181c1849280a5f312bc2e0845ea5ef0374261810aa5eb0c0c14786e293db145c025858302ae27b431c52f3864617b4332529b87d64a6a4e2c2fb0b1e19224a5c4dd055a0472494c929008e012c4a54929938a012449452f1899a136c08152ef89ba0462976d1670c954bae0068162a5d3047434f84808d2b1a5408552e789e6170c230525187ee4942972c1c504ee06ba169ce7108ce39aa168c2bb057e35ca12fc2d1067a0b4a12ec25f068a0972971c00d02264b5a970c5db0b494b7e9658a3c93b304944ec529fa53e16b28b7c52b062a45ba532c3150cb928d63bd865c93c3278451a812314c9281e27b814493fb268c503812713f94b7622b84fca5b701e403b875ea5b315342a886250282189a96bc0a9005d4b560ab8a6f25a719d435152d1801a48e2967c2bf03ad4b361c38378a3e700f48f952cb94da048c4f552c9895a118a963c4ed057e4482359d10b0d654b1602084f507954b0e90d8080a58300ec1f683c8a207102488152bf82c6050a95ec16b0cf2150295bc21b256d4aee007836ca57309ac539511fa23e0eda95bc16d014a19d435652b588ae13ea3afc75f076d1b3e36781d6a5671d9c36552b1850a06ba957c20503494ab6440859b10f94aae1aa81950aa94aa63b78730a54f461c8d48a6ea21f443c36652a5877a13ea951c0fb02f9440e88183b6a5430654891529f8ea21e0a94ec56f00760fbc1e4529b8ade0f2294cc39d099e0e0a94bc2310b6d4a56192817ea52700ac154811ca523134c265837ea51f170c27b8460a51b0e1c2b5528b9e0e4a260699044a50f0c7c14f8282a50b032c6ba5283845e030a894c201225119fe33f87088aef102c1018576a50318dc93dc76f0dc549e60698f0aa4d703246ef526586360b2292ec483249313dc8fb524788060df2922c2eb059148e61ac9118a4630d648bc5159882244b42d6514b88ce36b27a0ce9d018a380279cc2a51d8f135c08c4c318192376a578c7450d712b9e0b8876b01fa13442594a9581ae035477f4a71a29619722efc0d70196368222ac1e300990a2e2ad855924da155c57884550ab60a2c2ef8577080e102c57a8f7f08ee499457a8f39250249aa3afd2450e11177e145855b08aa) (ReplayFast.packedGroup 6 0x96c9be8127025a26ec16e85090c721db4300877b0bb2199c4ed851d0612196a12dc3490e56191c0a3825b018e2b5212dc147031a063c1a1936f0cce276a0acc72b16760d243238147020215d40c9818d031e0d0c0ac856f165e2c3433384ed057e276c4ea895914da0ba428b863b0eea1d448c38a6b0b0e16144af806f008a2a8a0acc72b1676051c58b82bd0692191c0808575032606340c783430322199c59a89db0c9e4dbc59c88bb13aa267c4ac8a6d1172155417485170c7617043ba87770ea21a948c38a6b04b646cc0ac8a4b0b1a293a12dc545069a0d2406f80dd04b611fc52c472b869a151430081010ada0d341a4834f06861cec3fd855f0aba2bdc39591488ff71cec080856d16022cbc2b08b250e571cac003935e8e7704049aa85bf0ada064c0c68547069e0d0c1d7873b06aa15540038195041a024c20f85e507091cee1d78147031e151c20d87fb0abe157457e873b15e91fee2a383af0836051c0c78b3516022cac2b0873b880e1cac47388b3024e1fe2395c1010b7e15b40a3818d031e151c89c913f16420d5c1aa8b1d08362c6c20387fa8dd706340c880fe8da700ec1e546558b8212ac231460f845216aa0a3c18d031e051c3078ae28c6308a421c914e8c53193c2f0460f831a063c0a3853a8bd715bc2f1c03b07de0f2a29dc0c9157514be23b84e58b7a1182271d2d3014d04060c6818f028e040455d80c915c511c6284860909e107d620582030ebd04863b78638820311c40c7810103ea04b40c9818d024e248c31889b9087208a433787e7032225843f281210a8a0d341a4854709c6192c4dd850905ba13944ed862906122ccc59b857b0b3626bc4d8852f098e130c26489b3136a26b41b086010bc60fe41df85548a5f06340c8818f12c215140c186e90dd61dec149865b1352176493844e5831e04040fa812d031a049c1a4864b13760b7428484710326248c31889b9087219bc0908183069e1394398876f0c7215f40f689fc89cb063c0c6819112c2130c4e389b489c711c40c7810103ea04b40c9818d024e248c31889b9087208a4337819112c204840c185c709c626ec28482dd0c6e1ddc33b84c7098626cc4da85d3138e269c4ed82972501138e2e883490c9211c40c7810103ea04b40c9818d024e248c31889b9045219bc0c889610242060c2a3834f0686269c16b829709c6276c99083090ae20cec376868f0f0e19742ce89a5042201d4537804307fa07c44d7804913f9138e0c7818d069219242dd87e70fca183c2aa4471820207d4096818f031a049c3f387e50686146428e84e509c6146c4da89db136219a433385eb08e215c42aa44718a8e106c2558b2c83eb19540c6852f0202063c238853b03ea146428e8a27138e276a32ac18d0a5e206440d8121031e0d24335866d14f2276c3698a2c8a770634297818f02024ddc26384c3099228945138a21138e276c29d856326f206345158471032624e41a783430ad227c400b8299014e1a2c34786c10eaa06ec2d681a10b3a0834507453b831a064c49c818f1356151c0218047234a288a238c18d032624e421c84371456158c51041f5820206340c7852f1356142c0c9893926ee060c33b87310a821ddc899871d0d22460c0fa8a2b0aca158c4f88a21044a0a644f041f5820206340c7852f1356142c0c9893926ee04841a48547045211c42e3864b13b21cdc2bd857d144627f40fa8a250a76285414b91a113c2010c8d28a208a770d341a4826083eb06340c789ab06920d3c06f81f50e5511c60c6818f13560d2499f8a2d0c96173c51280df08e215645684535a53e1972297c12b02010cb62958a64820314bc0808191133e063c4ea819312b2063451481210a8a0d340c183490caa0cb414c8293052e290c5308a5b0aca284c53589db087214ac29a864b0c0215a496585d914c6145c264916e8a6b06444cf818f13aa063451481830b8e174c2e88a6925961444263931a8a5f040445c88bb031a28a4090818f069219ac3368a7913b64b2c30792ec865b04044e88655065a06444cf818f13aa064c4ac818d145204840c18349069e0cec371868f0d3214d43b78a630a76290c00b873b14d214bc32592cb0ac6145c39b8a6b087215f40538a4b03eb010c0fa453b8202274432a832d0a7527460c68a29031e0c5418689db1426298232ac18f020227540c68a2906920b841748a5b147a4b2a29dc191133e063c4ea819312b2060c19d85350ad2298a29ac6990d1e13244f0452f8b8e173c96585170c6d0cb60c98959044a08a4521856514d504060908193031a060c0c7898b0202048c16d8943065a14bc29d8535098e130c2648a37147228cc32a89c713b627444ee86ed044a08a44fc8567147527760c682990ad227e24e8c545069a06343c387790cb6176430085c70b9e29da4e3c3430dcb17943344655831a063c1818309143e284c4ed432d831a0404091819312860b6c4c58183031e0cb44fc865513b618c451d866f08721b941818a13143d1b9614c8225002e0cec4e3868f13b919564c58299032606340918943044a005c16d81830a8e0d3c3358309138e0cec0a6868f014e10e456c432d831a040409181931286262c0908183031e0d244e886e5065a0a4c14b8a1f143a159451d84391426276c32a85d90bd228e4291865b0f0a19dc9ba8a3d8ba2192a32ac18d031e))) (q (q (ReplayFast.packedGroup 6 0x489a13dc27b041206c2977c1b30ad54bb62b785b8a5d31a9c0b752df8ade16da96bc4e9204942e627590b8a5a718f42c852cb8aba3d8a963c55d0ac23d8a958c3cf0b2d4a8e32786cea51b06cc9465293853a0a0a940c3290cd149c62b08f42a49f080c96752338b4e168a905c56d22cd47fe0ec85949f5f18f47d79350a37718f42eb51a584d64442675c55d19d5468e2ae8fa0a3430af481a518f8406075a8c1c4130a9145be0ef8954a29f0aec89051498e4212724d6c201258d0b361a18349059a26b27eec4e91fb944ce100920a999309b4664474d87021d341c251278cbe441e0b786798cf21e1a878c57122811d363a6930f266942f615d8edc9f5f1894665c31d0cd128f62b88a3c999338b41348eda988b0ae415e8f548ed315c43b44b3d84a23dfa59dc06908012ce61fa8548966f07840e94b3588da36ea599c4170a912cbe20590bc965b13e42f54b2b868207b2592c4f907952c8620591ca963b0c7c1054b1b84d2444258bc2bd20312c3613686288cff13f4317404f87b2013c33f83b8960b0c6c0be4b018812441a386c38f0df21c3257bc2bb03ad2bd6129907695b308e431d4ad5805a46fc0194a7788d229da568c46908ce382a37dc6fb0eed2aee8c187789547093460b4a8983762a1e3628756950b093c1268dc094f33ebc0f28c4494ef119c6e04a6d89f20f32535c29b04ad29a6341808094cb403c78882b9209d298e16d875c94c30e241bc411789a2045a368c6d10061296e117835094b30c940be4a4f89160df2525c1150232136c0184a43899611f251ec03b1452152420983c8947708dc11e806c9473132c2404a3785d60962519c6690c4d07061a0834b03824ac2515c3a9006128a61f48548944f06c48ff81ac944b4bf40364a2393fa269a507c317141d2886177815e943f186c1788646943b4d4c2a44a1384ea4c540d74a0f863206c24fec543090127b66658cd1080e33224f5ccb1195e0ae465449e9853e04624f2c06b05f201b24f0c48108bd27762038d3c93b70c940c049d99a3a093c6a649cf939e329c1268d1e873b0e741c149d782b60d424eac3270ccd274e325913b0c4d07a60a1850083cf07a40f3835093a3032c64d49cf849e094c64d49cda63a0f224e3c2bf21e127061ce84a7070526fe251845e937713cc45d9349079926de1cf8382936712c41c149af849e34324d6c4ff013d1df6335877c8203062c0804631831618c24d5c4d725d126a60c2916e934f00e4919425b8606096a411c18b1045267e16b92f48ee313243b846238876188a4c5c5bd249d1616114858484ab087412a495f852e4bda4aec2e713d9256600692d68c1f10e4307492f8a2e4cfa493c56f26bd22ee2b892fe8e7b0d6439e47378a2e1cda0a7c31d029d1fee19092a28e9b00fc9a2473b86521992395c32903011c7e26792fa8e3b0ab497746e789b64a4a371c4df0906118a368c2a9023118ee22080be8c4710f41b645e3881a0814539458786820d2c14043e18a1a0f822c2c439014646a430742b584fe06c2130c21d0b59096e16b828f0dcd09562cf85ac82b308b418f81ab041505461a5834704ad053e30f8666828f188c165410f8c9644fc3234101845210e48d1409f820205649a88147031a063c0a7815126ee043c092937b13b6027c9b78255144a037c56a4255831a174c50a80dd15a9027e0c6818f028e04049a88151021e04949bd89db0a3a19ac0c989390a164ddc2e381830b9e17445128a15098e037c14b809e821f051c0a8937702024d442e38575032606340c1818f124e26ac9bd851f13b619ac12a85cf0ba2274c4e68505098e0a5c070809f95aa13b42758acb08de15bc2f1871f0e3a2a3c8c18731013e043a12ac18d031e26ac18a851f0326249c9bb819113b24dbc28486330eda1dd43bd87510cb617648c389d70aca158c2c389be82a304049a885c7028e15d40c9818d031e0644093812d124625849bd89db0c161474184815113760b7431a876d0eea1dec3a8865b0bb2461c4dc85650ac6161c4d04151831a06440c789610b9e17444d989a701c22b520a7c10102b24d440a38575032606340c78343029e262c0a882610cde096c33289db061216144978229230e09543ab874d0ede1b4416e82d7056a27aa2c2c66f028e262c2e381010aea064c0c6818302460b6c4a18229230e1d5c3a686ed0ede0a5c50e85d10b0a4dd431d46d18b8e060c0c786350dda27ac14b82b58ba2273a12ac18d031e051c080935126f6276c4db83071316171c0c182b526e20af42e785d113ca273c14b80e10dc61b4412a4151829e04040ac93510be20542130c18d031e27a40918a3a82a306340c78147068619944ed898b032606442b28563006a05441308017003a25720a8c18d031e270409189f8829f04040ac9351028e06340c7937b13b6053c53585f10e55053e0c68a29031e051c080815926a24dec4ed852b0cd627440c989590322267c4ea8575030608a421c91870eaa1d5c347814f148615a453180190992029c0a88676829f005c14c80a7029e1bb2395c19312b206444cf85650ac6290c2c3c035002e09865448a870c9e2a1212dc5f102b30d341a4834f06861cac32381590abe096c2c285c9160a161c1308a5a8b0f051c15e8aec8b0b051c0c6818f25bd096e1a4872b0c8e051c08085750a8a0d340c6818f0686) (ReplayFast.packedGroup 6 0x1eec09b8abf00ae153c0c28189101e204c4bc86fb031624443de87bb030625fc0e7897b0dae0a744188981237e24c6577917e90630e1c019481385f207aa37dc1850312062c488802112ee008c4c0800f0002060c00a8a9315324bac17782f512fe052c4be81cf032e25ec55e86fb264a26344c2844d1026261c90a898906fe0dd45794813831606140c4891106ba11a44c18af909ea4ee2407c18b030a06242a78911157e0d1c11a822f12f225ec0e7897f25d6015c0c281890a9e1ef43dd8136901708cc0f546fb86720cd48c08a8703791b5e18f8a5a8a9f153c8fd86fb0052007c2a780570dae454c0c28163068e0be44078a05141627fc01e80bf159a18ec2238a090b32280c1bf8a010af60dd45944773846a07aa36bc29f27761bec0148027003e153c8a9829f00ae2afc0c280150ee60bbc36b8a17143628540e78a0d264a28641bf880a8ee7153c0b146d79526061417786d7105e20c44fd8a2d15de065c55e8afb15d6094415d8aff26a22c0a36bc2ef030a1b5c4f88197157a032457546d785de0cf4549811f0a720ce419a8333065e073c3c886390eda1dcc36b86c10582204c0cb8abd15f62c0c0dc82510ada068457f82830b76179c3134813830a27cc4f789f7264a0dfc4fa880b86ea2a740ef8af28f23061415d860915d6065c404880b15de27e237dc54f22a6015c55f818b030a00544a08813126a058c1a382f905de0bf417a89331272251449b86fb09ae1e44007802508fa24c4924819716060aec5754791830a062c49b8933063e1e443c7853906720cd41998aef22f2250c0ac820b0c1224c40d081971526209e0dc93330c711bee0c2818b126e25143c8878f023e14e4199893f0b962b8457789430c12209c37d863695df04e40054ae1830a062c49b8945127e172c0078025153224c40cb8abd15fe11a457c85bd0bad209e29c85330c12206e22984ee9027153c55f818b030a058c17c82ef1266073c49c454f80ae00e40068ae100ae0a7c2a7882702b62afc0c18185016645b41a8831f15de206c0e7881295df061455f8039001a47a456181cf1021209e01c800d104d153e02b818b030a017c3c7879123d1015e2a7805702ba00340548ae1831606143c7879100152a6654c81df15dd2a4e0f081e31525153e02b803702b9015e9e38ae1003e015c55f815d00a202cc2a7829f22da061441381cf1587206440d800a904f0614407454f95c205740598051278e007c41382f50a9d203e406880f0015153e570815d278e007c02880b30a9e209e14f8183030a0d4418f88268a9f4f1c570801f02ba018405980510052061419e82fd0a9e209e40988110015153e10581950a9e135c005836d06b211f22a7c18506d6153c9d98ac3104e4dea9d9c35926f5153e9bd854f0bad2b860c5818515c24ecc49c4ae180ae2afc0c2818b1266073c49a81591262057c17a8ae1126d015e0c5818505f24f243c7879102c2003402b800aa78f06240c5818512224f1c9e4c2f900be05829e3c18b030a06244888abf12f24ecc4bf81cf12f60c7c9e2c22f04212b860cb8ae105722baa9e1c2ef0591471e02f91c6a78301840b04ae581522b929dfc00d004600849decacd0ad54e7e09a8b31a386002a591c02d053a2c2258fc2f925d52b96190817e95a706b41404acd889a4e7a563cac7018e2b92561cac3163e2b342368b3095872b4c561846b16452b4e233846915a54eee17a8256a773111c1fd4b0985f20d441198b08a76f0fc41b653b582664ece177913a961308d40164abf9612032455f53b185ea058a9d7c189030e062c0c28961003e248a8ccc29f233145ae14d916aa75b08040d2460da39e193c3064fe584fe06ba7eec3a10ad53e2605c81c9075200d275fcf891d963b042738ebe9f133e2427684eb1f0101ce03984209fb33fac76b84ed1fb53b467688fe51da613b47ec4ed19fba13ac2738ed09fbb3f7476e53ab877a14029d4ced702ce3942306c60d0ece1d0a8a5c7011fc31cfc8e746db8ea21b6a7e3cfe11f823f1c2358da29fc33f848a58da89fc311b42348fe0a74f12ec25b84cd07014e9616b93a3852a1b829d0c08b02f54e7e11e80bea73b0c7c1188350a737129c08e80fca73316542c8939785f6191a9cac4cb14394e2e9c5836ea727237c9a7857d11b93e960ca8fa50192367a2fec5fd09ba040c07f939186420a0a535c2f514d54e3e12f82cb063605129c6c2eb04ad4e2e987915aa713221c4458375111d4e1e0f28856a70b0fb41b65383a01208147d3538183fe080c7ef537d90fa213c2be887ea6f706540054b3588ce2cd29bcc1ff040a3fe29bbc2bb17454dd6349816ca6e3010475b46bd871206dc35e477d8a461df2318c66f0c6104063378100935319ac4d4536f832a45022dcc1950b711da61ab8768937715c44dd52d1832a4b4212ac42b04a90e5e0078396964b01045924a6d808229b29afc2a504b14d5615d8fd6a1e30d5c87853458b7615b495541f184660bec0f8533f85da0b2299ac63d0c494c864db84cf096d4c761ab81950ae2459a98dc1c7035d437627490dc8e9b10643a65315832a466e1ab919aa51b10641c25233a4664a328a2c63d22894bfe1359226a5c70eac97152fb8abe3fea746c55f1d194bde31e8592a51b43f487a8379251a06928ddc5bb23752c962b88b2494db15c453652f584e2)) (q (ReplayFast.packedGroup 6 0xd6c1d783fb00b20f3c0c9818d069e0d0c106809303b2158435fcae915fa07d4554463b8402101c3af45ed8592027a2d6c2a9235914fe19c81188a7b00fc04c453989aa117a29ac1af045a06c21c7c56d24ed0e360df820703590ce626884d708bd0cd618c9330866708e4061432f99ea33e42038cf285370afc144c2bb1d7109de2b6924a837b00e401d850083770cfc0dcc33d04ad060e190810302f505e6293866b0452166c8a6413f820605f209ec2a5023104de1b6847c810f021c78990b92161021e04390bf09da3c52043c4e909ce3c6a041c3572315014e1d885070e621c9c278405180a609dc0418051030e062c0c28923275e1f9c3f28087010a002a098c3750719023e1ba8410810f06140c3805101064ebc0c589230fca1f9c04780871361023e09b871500a2061c0c289a500a6062c49180271342020c9b38075157e14fc29e8339066a14cc00a81310dfa1b140dd8201011e104209bc185030e014400a805301064ebc9b3853f0a7a1be409b8131136104de0c381850fca1f9c0c58923010f021c0054131871a023e14f8375136a03e48d6408380a6014455f853f0672061c0c58185002a023c041892326ce009c56689a1137204c44d8863b264a08d44d289a3026e1b043a790ed0b5e080c0f18a8a826f0ce419a81bb037a07fc0ef8a8a8263062c0c28187124614fc29e8339066a04c44de8323026e09549e289a4826f0c8c14f87550eae1b7c362838d03760dd40d089b501f217b414441318a7e14f419c83350b3616b43aa87570dbe1b148c4838e816714fc19c832f0a66166c29a408f80a6015c0c38051030a014c0c58923004e02cc9b3808f001a2afc00a813103422c744d281ff04022aca098c187030a26843f287e70a7e14f419c833503761b0c36f838d06e6108c090c03b0015023e0478187030a0144029805722a626d2047c483070a014c0288187030a020c9b389b106ea01440c281870fca1f9c8f48ac68107014c02bc32101ea0602029c05100ae061c0c4818512c24c244b9808306421edc0c5890f0f72002c0478965046a014c05f863b237e111c4b8837f12da05fc4b78375008204fc59383b112e9023e0c4818700a21edc3dc818512c22afc02b80830016062c487808f0896048405f8347045e259c0e7896b027a44ea090c187031201443db87b9030a258402b832123d205fa047c189030e01443db87b9030a258455f80570106002c019815912ce073c8bb896a8107061c0c4818b277e243a02bc187031201443db818b121e06144b087b90116020c4b8805701f605c40058973004625b41bf8375158d015e0c3818900a2062c487818512c20224190808f0106015a047c1870312014414d8969011e259414e87c512c5023e0c381890316014448780a9011e0d143cd408f80a2061c0c4818512c2062c487808901060c8402bc7b70f72478c569405194d61e5c0288057157e14e419c8335066606240c580150f4605e40d0819503060bbc17e8131026e1e443c58919122a246c3e0891312422a4c0478197273e06e448f86bf0c1204823c8c1370262060c177834500ae0c840448ad302e21e4209bc13103060bbc0bc87a30f2e015c55f8189031606ac3e0808300421ef2098c18305fa0bbc1a387a302f206540d0879700ae0c8455f8189031604dc0ac87c100421ef4098817e826f015c984879700a22afc29c8339066a0ccc0c4818b002a2b540008005273e04dc48c89151236247c48989211526065c304882682f3014402b83210f9205e43e6816102e20a023e6c1790f921e8c3cb805706422afc0c4818b05de0a040b887910f161e243e0808f16611e463d1879700ae2afc0c480890106470c3de41798f461e5c028805706422afc0c4818b2612060c1a382ef05fa2c743e0817f026204d409bcacd017e46fc31d8447078e0dfc2cc8179026d060e02b87c90f461e5c0288321157e06240c187cd02c20d4409892eb0df61e44117822d00591f263d1879700a2015c55f834b068a0a743e492eb15a91f260b087cd02e21f223e6c13302c11f263e480890106062497587bd8df61e463c887bd00151f260c4818b1232244c48a87c5832e2af40628ad68f83245c48a81cf12351e8e3cb805100ae0c840c182f90f362c7c584479b869607aa3cbc05704ef03d438e417995262bec0ef8aa080a3015c190818300a20a7c07a854f04ee02a405989d702f1153e0ca828084ef015c02880f5053e00341908abf0306062c0be81810266056c87f87a306a2292c119822d0f2e073c3cd4051801a06240c58051015200dc3c587890015014602b83210306153c059805106a2056c0bf4051957e015c2a780b3276a014402f9309001a0c840c4829b053a2b9437d87c9001648e41aa87dd0f8a1f043e68791032e082c5798af904ee09d424691f51c891f2687787bd8f86073c3e347918f8a073c3e446fb8fa21f4c005454f801a015c1908abf0312060c0c58b23005a24540ac8917039e246c099817e826f06244cd8997133226544c983b106ea2c9a02bc1890a9e061409b8057007200343de87bb001504de0c281890a9e1ef43dd8057157e203c409897915261bec09b82ef05fa0bd44bf898f12fa073c4bd883112ee065c57d8abd15de1e445758b0304a24d4457f48319262056209bcabf00ae153c0c28189101e204c4bc86fb0f7a) (q (ReplayFast.packedGroup 6 0xaec77c491b83fe4b0a48cc5591e5924562b08ee09143227c450800a918b15c43a64831800a117a409d11b03491f9e46188c50aa90016002938a8daf001436b47dd800a485a3e9c00527391f3600293948f8b001450e47a3800a48523cbc00522d501ce00280728f23001459c478b800a460a38ac00513991bf60028b328dd7001451e46c5800a26ea361c0051451079e00281e68d7f00149b046b3800a4cea349c005261d188600293488c33001498345ed800a497a2c6c00524f9152600292188a8f00149304545800a47f229dc0052381116e00291b486e300141b84459800a15221a8c00506a10e5e1f28397075b00041e4439787220f941b6436587d648f21adc58d0ad50d3e3a086c9081a080c9b181d30b4e47fa1a4c1710ed60d0e07f82cf853e04720eac56d26dd06f6255924883270fac94d800106d9063e007919a831b101c8ec409f87d615bc2c840058f8a0012032c1ff109d01360ef81d2800b001455c800501922b6a01cc69302d1001601c804d000a1b1454b4005809a027c1a48343000a0b240c6818f0f99001601c8aad00ca0d3c0de8005009a027c15780390326151c5858aed1502077c04e81d5129e1b3433e91f90762107c3ee406580ca0b3a1a7c1bd00722c4a032c00f074e01921a6c1df22190b3e01c9302859b29044a38019132106f6026809f031a063c1a4834305921c540a24191813a077c4a441478f464492026c4df007206340c8835b059a2c4c02681bd155a0b3c07f404d86b60b343c88039069a2c3c58980051616137c576804d00221f9c54b82af0c36051c0ef8a6712aa4ac458a404d80722bb42a28193031e455454b81df009a0f3c1ec8b150ada456c2cb863d08fd013626f8039032606341dc86ff0e1219ec339804d03a607dc3c584df07721c2433981d30dfe19ec0c9818d03222ab48fc92db150201ec500839722c6280a166c4f509f20b321a6c03926010b3e24180390d661b0a0dec03d059d00e640986b300720324564406583260644017403990261acc01c80650dd6120c35f80010c42137c1a740658072137c4098359069a06341a483430322019407f80fd090612bc1418195001606f416583650d7e0d3e064834e86cb0d2499e93150a010d3e29d8aa480cb204c22d803986b606340c78813028a06441a680fd068603fc2578283007a0d3c01c8211035900e60c6818f028a00f40c880fd02b206440c68813031e051407f85ed08b20d6404f834906860b2c003913f0002064c3598039069a03f4257828306ca00bc2a380410a8a269c1fd803d083a00141a785550c3216dc03287d3122a204c3598547083a1e5c0648a7e86cb15140c9854703221bf41d6403980720e9c1b2471586920d0c02082c88a772c045654365902606340c8853b06ca115c07f4365807214ec1b088130d66151c1b2891506920d3c1a1809f0d8a0b241678041083a001410880c914fe1e5c547453b90264be41a6818d0686064429d828301f914ee01c8365069e0d0c10885690359116e27b853a86cb204c01c834d031a0d241a1819101fe03f42578283032a448c1b285ed08b6243c0a3933d0a75051e1a48343028d17b61a48343013e11842e182ca86cb06341a68813032203fc257834301fa0a0c0ca835906920d9422b91790bd900e6409818d032220c407f80390e2a24560648aa48e2b00041a48343007a0b2438a836e8073204c418818d032203fc48c83af0072000448d8915013d246e1a48343059100e603a88130d66151c4188191031a03fc48c83af083a10242418001032600bc01c8005019229fc547809d0fba481248cc91b123201040648aca923700041b7491986920d0c22b85ec922b4b741b7491387d60db2418c8310a750d9e1b38460921f065489c4831859e204a413c1b70349204e06b80c9159d0b36166818d031e0d241a18791059601040a1480f872a26ca3f3c001031a063c04f814309f91e5e0c9818d0f2e027449e4797832606343cb87e7101e012c499807d1291203e0c9818d031e249403e89228fcf06340c7804900f2011c4d147978fba011c3cb47dd8326063c4a6804b12551f4e1a68349069e0d0c53d8a9f07122a6a032c0650326063c5468ab1125229323e6c03d02891f262058203239d1f1606780c515811ee690487a3a1ee489a3cbc18d031e272c03b89b08f230d241a182cb09f6027a3c5c03d01250b3e0c6818f06920d0c503930480b3137c98640098ada44e2002c34f069207ac02c8193031e0014035800903da00e4167856d000e155416785c309fa1b120f4d10f03a500160018005069e0d240f5800103d207b40c6818f068644fc98282ce8eaf07342b5474f800600142aa471588ae027a167c501059d1bf60e3802c80b301641a7834903d607b41fb8b0f01922b1236fc27f09651b0e5808b1080b30d241a7805903d501960c9818d00c91b060ff81a4859f027c2a2818d0692151c1a182ce8d7f13d41adc35b0a77034c29d435b9582031c5714065942201944a9807d127501960c9818d12b5016602c8349069e07b41f78a3e80b30d6c0ec83cf0a8e0ebc1fd806500b21b0436185610d7e18860c9818d0a8e106c04a41e9831a063c1a483430d8a18842e182cb03d118860c6818f09fa13ec31081428d8b15140c683490a8e0d0c04f89a705910b3e4d382ce8d8706548ab46c18a8e) (ReplayFast.packedGroup 6 0x17de2fb82ab0bfe2bba563caa9158e1e2258ac26d1b5d2c4e7f4824f1f712c4649c888295d72bac92b8b98961f089c10f8862961721cc475859d11dd2c269938241140d2c0e2a68007079a239c56293268f7b000c00387bc95d70654567827117a92b8e44f81a310e52a0654087ce8bef17dc5714a1785ae0b8c45f45fba32605ba2fbc5f7054e0ab42fd8aeb0f96285c00e879d0896221a2fdc2ab160617ec57fc44d0ad517ee15682a705562bec2fd82a111062bfc2fb4b03855a0a9c1558afb0bf60a8444185f708962bfe57f879d111606540038869012e068c03d8b5a95ff06541a58afd867e083257dc003005a112c0194a0394063d8a57cc7c7002e1e62579ccd90abe33ea575c2ad055617dc1a5833f032a08341508af315d6001c2a68af9070e112c2218399012e0f2457d8ac904864c9a57dc195002e1f5c57a87c695f30654003854d0ad60e0422684451552025c1e487d70f8e1e2457ac07b065d2bce3e78a9b002e112c3cf4aeb9502068c00e801710de112c3cc4ae5840221aa55ec8a9254e1e7a54cc17101f917ee2fd89388bef17ec001819505560a9c15082ad06960cfc41c8abd0bee2a644218ae50d6608343348837109a16845d48aeb17a12a6654c82ab15df2bbc22c4a99957a0a9c15588390bf6000c15082ad099e13640198a9895df10f4576c43f0ad52bae1278bec95d31e4c001802d10861efc41d800701fa202404a80e700f22d5254cc7bf02062a645c38b8d049e2e5a55ec5f715792766425879310860654003884d0b36083441b809700f627646744abd85560ab43df8ae315ae210c150883b032a0d2c19f820d0cd220dc42685a115d215ac41f844d15792ba641b8843032a001c2a6844b08860e643c98097079201ec9938cf904d6353a572c7bf10760cfc081884715322b6c2ed866910992b8e2ff845895c339b42458e7095b739e4722824f1d5d2b5e220843d15ab1e4c569c019107d2b46420884b0f26000c003854d00da20d42ca80490afe2d3a567c26d04d22eda565c4570bad2b26463844b0f512b1e00d87d492db21644b688de958b229c4488241117111c61d8847095832b041358ab917592b060ca8ba5049a2dc255ec0190f252ae6126826b17052ac615e82b917892ab6421883f06ea211a554c017003a1e92263c4c709922322531c839110e1fbc446801d14c52a960ca8fa505762ee2550c00324c52a7e41b8197109d2a76134826b1ad52a6e41d801d11352a6641d80eb108d2a5e42d837510bd2a4e54988a501ce20a2549c0e901d6205a547c7f50ffe0dd43fc4a8d81c203743fe4a8b81ae371a543ce4d1caa122c7274a818f7e068c3e34a638f96298c4424a7b856e14ac53d4a7f832a4a4a53dc2b9057619e60b586790cb529de33782270dc129ae292852b1201299e06b90e48ebf07843af4a5b800e097c18c8940949b09a44354a298aa228a2525c383094e1bf2152cbc31ea63ff46e1824d1f4a06541438e6704d2042444182a50f9d06ee0a8819503760832520cffd0192370a51fc29f06460a0a51ec8a506ea226a516c22d041528a626984cd08bd28760ca80ff250e041250dc55f1d5d28662b08e88942f006400b88870ad220e2219c4330a26028c31c876f0d1116160ff82010b09285607180e10f6d2846220806a93df27bc4284a0d8006001c45c81251585282e119915c8307060c0bf4a0981923652503c8c10b4221b2502c73b065212bc0be4a038aba3d5a500c2bb1b3927fe1288f5e93f736540f18c0493f30a6c4fa49f7a6d23dac7c7846d1b2527d67b38c451d952736001800703de0bb44e649f3a6f234724f8c57503ca0f649a749d789da275a4f7c85d01c61faa4ebc2bf11712736035823503d926f62b08fee93773fec1298db293732cd4802846b1b6926d60258c5c936329dc80549a78192380a4d2cd81049a3bfa4d1c003000e456c0388c79191a11b460949a18466266e17681ea93331584823458b85f6162c11b81ec932f10c42d749959bba2b446ff49939326093457a49939b9a093c7054991912a038c47b498f90d2038c43b498d832a08ac106498983be31324c3c5611f61261658e887a9307093c44249818ac2368a4bfc1ff036e20da4becef103be3b2a4bdd2d7205d25e677284e71dcd25de00382eb271d25d64b98c73057230ba4b9c2bf057630a24b8c97103c231541e98c5892e330d41e98c3892df31ac15c8c5c92db22c44708607129e25b40f281e31ea9253e4b5894f1f3525b662181e118c125ae6488c6b057631724b4c0770fd9247e48f8ee692cf3cc476581e11de125964b281e503be3ba24b2cc2d03c2309a4b1c02b22b92586022804710b1109e2a681ef0b2208dc0f540538a36109c029495b8ac2423a4a9c95303be40741ea900692a73db41ea8f82929f077c81a494d98f2158461e4949863649124a3c22901490a961528114928b059c89a42cf81fe041426b82ce928705c407f4941828a0bbc165493fa6ba116249ec27f09620e0c2b481ae8d9f102c8a583ba8387193c15f82010d9d06fe0df81c306a124ee17e815e927324e45d38bab04a22dba49cc93917a6094c5b94939849e09345c0493787420db249ac36d08761f72499c50108c524c62b09284925716f4494c477106124961ac85c3227d15261b683f30a91248e26584b2924315647c5491f9e52))))) (q (q (q (ReplayFast.packedGroup 6 0xd7447887ab104a23d447c84c1031614949b485d10f060f6c3a8860e86d7012c1b546319186215c46487a5103a1fd446588cf0a22149425f857f0c614f6632e832d0a4620a29ebc3270632189a2fdc5290bf54f5618d814102fd295e185830f14ad4f4e2cf807b19494f460d1859f19f110461ba8410a79f0c5c14153cd865202629e5cb5b176a10345d953c9898a26a29e3c16509062a4c07987cea78b201c3f691270ff146ee2a183fa8cb314ac8838658923b46ec48e82a726b51cc60c584c10e614f062678458923b45142b6863d0b2611146214917a6f221d2488c48f04e222923a9c753123a244403e8916a77f137422c53b9844610d42d753b58ae213cc1e2532d97e6078c6734251954609441278c04a63f179c98f4fe1a31e080c7f086c6a61f17042314455a2c20f6404e86ff0cf6115235ac1ff0d6a482274fc22d063e06ac1064e2b89ea010496283c70a96104c23087a308c535ae6b580d3019e38aa6b5ce75019a3bf253ac26b034d168e20692af040a1adc3a085a292270e54987434f881a00042b7891307d60e1c1a7932c94b3025452c809694bb00044954a499f1e09447ae49df9abe277c6b5446788ce35a474384691d3d119e2338d6308da3a02523ce431c6a09446aa49e78f021c8c24e446788d6119c6ae43df8a1a0f7a4f1c9e314920b6452e49e385ce0b8c16e8a468e6310dc39849df8916358a496c18b030e24b21efc42f07bd174629185d08a1f279c4ef850f0a22278a4efc9e713be145c53a49e78a1a144c28a89e687bf0d741ef53b381124a529d7c18b0ced4e7e2e7847aa2e309341298e768ba319ac8b842f785ee17429cec58907f14e5644b888b102a449c434538f953e065c406886710b6449e1889126a057000c1b78195003a495c4644ae981ba037c4464ad5820e2b545744a9d8c860d42538ca9d1ab526e60ca828711a62324443889b0faa232c07080eb0bb635aa3e0c66b14e11c3e28684c50e6a1c3c1f142cd84020814657401b859a007400d87c0936326e44d8902aa717372c6e884671b8931066c98e03049e372a4fbc19713ed2a8e6208aa318dd4e1662c8c399906078461c4a358cd60c2451a93a4a6f7186c32445d1854e174412c5369862a196a9b3cb1f07914d862a184b4a20b111422c43b5a20a0ed29acc3e508b12f062af8bc0a66b16ec2b69334872f104c1cb5349807e1afc20a929aa6770c743335339807e1b12271c22109c52896512806a977b15845de5333887a112c04a5331882a0f22987c383126a0e02984c4b707054c1e4e08458a60b00449c2530388ee16f41b4836706dd478e5e291e323dd4c064a58102a5e30e0c9ae92f108b14bae24f8458a5b7137c58052d784124cc2961c06f0b2e45d449d52b7888e1652055c03701554ac607e84a902394a4e27584ed20354a1e06380cd1ac51d963b2930c80ab071c02a527d895649de22f9263a6ba4cdc22c52618b8212ac4f0499f85ae09044cf925f8db20b0292bcfc7036e27da922c21f05be0cea91ec29301d6042a91cc3190c311e5e1758796a43310ec22c521789b2180285cc00f136e48d40f984cb0c4611621d3c39509560e0a042c03b0d8901560d68353074e003c34f8031088e4dec04280552171485619e8347041547fe2e0845f094211628fec3e5166547d60a591e5828a478e1778162a3bf4cdc1b751c3a46e0de620691df06f147062208458a36b4a741f780111226188c8ad91b389a611628cdc22d039a0cfc105518b88160f541db5189847202ea8c1c3eb1d014606101807ea2fb15c42dd92aaa2ef4cc413c832501f945ae13586bca2c70ea40175159828a2f540a45155868e0d2c12c515387a6440a8a6c7cd08c12c3611a80ba8de7479424b86f30e8a2c328a5c32902f92ee62918bb8a26b08ec14e83508d2b037c288869502a9138e8d9804509c514de03b83110a5a14dc95b512d886e208a047c429011d2a268c0801b1511449e295807d0b42449a887c2a9039917ee12a807d062217ea215c42b22b11046215859f04aa44b420841578a2e0ba40ab510d8a86133c872c383084142fe19e8347042142e611780be985f18ac4e0878a962b2a7458a8d56984f0c9c3324973984e25cc617508f8b224d642ca5035a682464c99c4fe98ab63cb27d8c55f20b10aae9a382ab2426487a7c1c4cd08b13d5618b861885130a2475b4f53a67246a44a343378d1619d434b8735066e04326d7c2ab06a110c6335859d086245c2648c1870a2e4aa439b4c8d85fa4f0263cc3a506dd31ce2e789aa98af135422c4c558c2219942f88644988717e422c4c378bea11621b0c48106c21a7a61ac30702d930b62c485b697db173c300496592ca309475b81e31d85208e03b821b01491cce073829302190ab622985190e65045615681148717208c37c838a97ab0c6c0c04bc5a2fa45e25e1c4dd055a18025dcc5db0cb52ede21885aa811f14840474bab8bca484a4a3c439128d2e5e5d58b972026079462b4bab9ef630dc0f18f4a972f07840ef8c7e970f134422c4a31887628c230ac0e902190dae1e7858306ba16641b58c78821f043c30a8646970708141008d109673035c06a8ef6966b4a6c493837112252cce23984589663101c1009120866711041994b2981a6031c6c54b278bb621e2591c24f111d2c7e26c8aef887a11622ffcaed08b1) (ReplayFast.packedGroup 6 0x10460ca80070dae02541074261904220cc2128215032a001c04c88110626168432d87830cea1d44130878f00f602946748361836e33e2130c23d0c6243b441640b386d60bdc2a885ef0bb2000c0ca80070c06186c059830106820c7c04c8261158620a44198821102a2044291865b0b421e0c3a882db1012086451a8abf156607fc58342db8aca095441642618bee29ac16d915d002a15a42b28b0b08224da43c087830f0a1be43a886af06c221cc46388eb086a09821b0c36110f221bc260842902610d861b0825511791046535890111de2204469890b00fa104216dca6b030a0bdc16d88c111de225c4268881043201f42e893a50d4e30d408f81230cf324ec40345d183362aaa16dc185032a19ac9b487850ef61abc16d822700fa16841b08ce919f23474442883d049606d42d4c2490dc1089e43488370ba2089c10f887d0b16213a1b0c07d0b4230d468582b91a390b6e459888b108621cc10c93a481670dac30d82f70bee15442f785d9032a180c2a780e505b602cc0c28a6b06c216a4335831526d21e143bd86af02de01d410793c5272a0bf41a882150ba2449c45993a51085174643693a5106d16a62ec8007118223bc44b8807109a0c1c16b82fd052a12742c587d310ce220404c938f00fa073c66d449d91de06140ca890b14ee1a9c0b7807500fa083c440436181660dac2fb85510bde001c301849d118223bc40382fd06a244d4119822d1616219c440809900fa0d8224eca6b0aa217bc2fb854f01ca176418a93690f061e143a886af02de01d40ac93c505fa0d4489a821504722c2c2f8864b0aea16a43d8807911d502ce1b582f70bee15442f785d90006001c3018ac3105220cc3f28821102a0c2429182fd0cb60d443bd80b3101244d4119822d0472203404c8b0b10221e3c03d8361839e342a059c2150cd60c249d2818b01661e3c11e882c85b715442f785f70a9e03fc072836b0c36176400180070c06127416d86e90a4617441b085d9032a180c18a936902461e1445986af224e05bc4368075041d174630185d901ca1ba4291849d01fe000c00383db06c32b0c184865b0f0619d44108195000e252c3738015005220243c78095085a089410780a500f6204216dc5d906d6186c2a885ef0bee153c0728603093a03fc26e890110660b6c25f88f90b9e0d844a542db8c36230409183070c060b6c2a885ef0bee153c07289010a4a05ac35486d905821aac39185d90a5b035c24d449d8a5a240441988c111de234c292830702460dd4260816b093a1c8c355452d8a5a1ba42e888af0cf22072374c829116e19e609183da8ba3000c00384c10ba22b0c410830906ea279c32d45d189820f6c9b481230f0222cc391837509390dae2fb85510bde17642a686030c4e189418b854f01ca03fc26e836b24321744298853b0a5a1ba433c88d111fe20bc47684c106ea279c9b446e98fca1ffc2968a8f0fea4da426089e68a6304ec9e1452d8a5a14c233cc5d10a9a15442f785f70c4e0c5c2a780ff09ba0dac90c85d90c06145c29d86790a6314c429185272792232a33cc54d0aa2189c2f783170bee153c07f84dd06d6486429d851705d2061c2e8866b01ca1764301867907b60c549b4877f0f0a1dbc357863902de047c164933f068e01d42ba8195163a47c49be856b224e01dc0e680270f5119e641488210a1e20722e8c54d0aa218942f785f70c4e0c5c2a780ff09ba0dac90c80e50bb22404419890d11de14940c2866d0cf20b2417785d08a1f13041ba84290a1d19e6336921911de04ec2e8c53b08b2201c46984250a2e13041ba850fa2921ba21b5c5510bde17dc2a68627062e153c07286250bb2180c464836b068e0b2408f813b08f64f7c1ed8867100e2574486447b903e23841edca6b062a19e21b5c3db0a9a17dc2a886270c4a17bc18b88c90b2e153c07f84dd0bb2000c0ca80070c0645b43cb820d00e226ac5068b0b08b22c7c212836d0be211ec287899506d617443f3436b80064f6c4c9888d112a1fbc443836b10a14f6e9be89ff0b3a218a4ffc57f0b0624224c9c9931b2a27fc7cb49958a9a165c47c88e110ce201c44b890d01c6160c4ca49ab8aa217bc2a68627062e17dc4d5854e96172c2c956d2ad0b42167c48553c991ca20849e488ee93574be407f85f713554f2626089a8935f26bc68043db8a9a17dc2a886270bde0c5c2a780ff07b64be44d5c5f113554c5e6a48bfd07ba34b2318c09b0882112c564881d11a6449c43743db8a9a17dc2a886270bde0c5c2a780ff09ba000c1ed915b0be211fa1edc5f10a9a154431385ef062e17dc2a7862511920f6c2cb80ff09ba001c23d93c927b60bbc16286310ad64d9c27e463189ba17dc2b493170c614f6e26e85f706a24f6c22c856b0752252a1edc5f107b54f7e406882f12ba1f921edc38700060db42a685f70aa2189c2f783170a9e03fc26e84810aa217bc2fb854d0c4e0c5c2a780ff09ba000c1c3836d0c4a23242cb85d90c06117c9e4856b1d3e4f6c8b6915d0a1e009c9ef83db11ba10d42e853df9ede4f762af90aa87b70d741ed88f9062621da9edc1c912954f2650685b508b12836003854d0a8a492c1e484fc93ef213447c886713ee225a46bc4c5098223c2464d33f05da04ec21381e71399230e28985151009174646b881f27922382217ca0d024e048c41543db885e)) (q (ReplayFast.packedGroup 6 0xb5c18a866b030a0ae49a080751d8e0a3415490ef0dda07ec113441194f6399a1b5c54d0aa20b6c31380b3032a0a1c07f829f09ae2fb2187c8c110da08040ff865885b702cc16d841102090b6e13081b5016606543018287114a03bc16d42ed8492092c3e042db94d6065414388ad26d21e1435783151caa399c1ed816f023e01d40ff82db10d509860da818501660654131830d020a0c3c48080f31caa09941b58429023e0bb4433843115b6098444b44319cce39140f081db15be180c2e38431121a0b9c93d863485db399c0ca8e55000e0bb499f833f06820c640f58881034607fc4268cbd23da4572218ce451cce0bc431e82c91d4e0d040f09210885329ac716816b0d521dbc21485c70b9e15442a686030c4a243409d892f100d10a650d8e4486d715442a68627118209041b58896861f15442a686030852391418786270abe173c7574429832a039c07982690fb63d0c79c8439111d0c3e53593690f0a1abc18681951caa399c72283db02de047c03a81ff04c20b6c21c886885b7065418c92150591098617582c9067e095a0dac0b3032a180c414883305b60a1c40b830f0bb62ee43c08697085210c40da87bb1526130c149923d021a395472281b7049a202440a82a3271906d6059883304c2209416d8429086220a43018195050e205c1878bb90f0e176c3358f39102a11940ca8287102e0a3c56e8e551c8a092c3768e6703f2076c0da8811101a2024154923888cb20a40ca8287102e176c1348f430873093458a44319052065414388170bb603c473c44299052180c41980b3032a0b6c1438817061e2ee43c385db04c2209433585510006001c2a68627158610a454987bb1e72205416b828f04822c647de8ffd1eca1bb410a81db036a2034404858b221e009c41682290f1d10a600380031586065414388171cf2090440a836b8baa097216dc261104a02cc2a8854d020a03fc14f84d706222fb43134261906620a40598551032a1534232845f05b60984317882b08a60dac1438411a41a0c421b5c829032a041440b85db20e23f8c1348ea085b720cc41480b30aa21534313882f0bee0c4408288170bb60b6c2e385cb146e205216dc4650aa20b6c9c685d6862306549e742dba0fe06547f682871d5e09a440b42619066001c001861b15861544232845f105202cc0ca85f705ee205413085db102e0a1c1418a1d01fe0cf41a08811178618f40f6880d039e252c16d8ff51e9a09346dd42db891611944db9235200211a46db426185ee205400380030c362b0c2a8846508be20a40598261020a205c1208e7920e22a4c24687bb20b60ab64db811484c3180c41988290a46001c001861b15860c2432d87830ea21e1417b88150bee12fc33580b3032a0a1c14180e5143a03fc19e834110222f0c26e863d082207b4410880d05b616840e78809271e3d3a059c5510006001c30185d90bde17dc1b580b304c220a441985230cd60ab441284bf0622186c56183090cb61e142fa8411a432116440f8425088214349d7878e862312fc41985230aa21534301862f10560bc418b82c90a0a114c2a7811f09de03949bf8728855b02cc1b584d50b9e000c90c8b1f08b20db44fe426181660dac2fb85510bde17642a9860306220c7c2a780e501fe137420882ad04c2486422c83e1085223e452a811f07b510a607f85f718e509862ec85510bde17dc1b58311063e153c07f84dd08220ab4072854d0c0618bc98782f10592047c1ed82608823109422c42ad8aa217bc2fb8311063e153c072818506d617642a68603082218bc17882c90fa6047c1ed8901120e242c25f85050cde0ab2208c55108ca117c2f785f706220c7c2a780ff09ba0394535818501660dac2ec86030c36486422c843f07c213f408f83db08f62404460890b0a1a12fc183866f25790f860ca8415041d0c4653580b306d60bdc2fb85510bde176400180070c060c4419e82d505fa0bc42a780e501fe137458f845924320e0c21284410126108c98981370862230444b880711f20c1c091851101c61a72188ca6b06d617dc2a885ef0bb2001c301841107c2186c18b82c90a9e0d4408f814501ca08541ed8881109a0c4489a823902d6242c3da86ad00ee10e433a80a3008647ea1f0c41106d602cc53581850bee176400180070a9a180c58f83830bea116490c8425087e11041b6809308460ebc989939f085217c432585750b2a08cc0f58a0b008600542d493690efe1e0c38586750ea217441f0887710461eaa2e8c8dd0e5e21c22d4c90b11a6238447c866f0e1d10c61ed8431116a048c3fe4431886226a424ec4bf11ae232a218c5110a1a1fda214ca6b030a20f44268847106e20fc422884b10820c1c260850d086110460598411087e30da208c0b3163e4bba130c8f90b9e11fa033c58f00ce07ba059c36b05ee17dc2a885ef0bb2001c2a68603070a02cc31783cd05e20c5c164854f023e039407f84dd08b2104404c8261272a061453583db11de2204993831100fa05ac35386af0852213414a849d0b16219c9c78aab2489127614a88ef110201f41888b0b093a092c6744429862e0d4410a8f55226a219c58582df156a16a46744261800e02642a683170a9e03941a883cd070a20ac41488331042205428c881104c24c9c18985a110123d5489a8239101a20b43c782df031601ec0bc824919d1) (q (ReplayFast.packedGroup 6 0x85e186851f0a12180c0b586a90d561dbc39386d50c6e18cc2788331051609ca0fdc0b3105206e445281b51c6a157c73b41b9832a179c14341b5861a187c47d861311fe142418e81850c0606d40dc826503f6097444782e30b9219b40ca86371d521de410086ed10f2085410641fb8a3e23fc28481fb111e0bac164811f01ae1ac20fdc5c711fe19b40c2819505c618dc2fb876d0ef21a9c376816f042a07e403a8351242a21e20dcc1951caa17dc2f881951c62394c51b8b22836b154430f8463032a09ac11340b38aa206542a680b303f60b4c10b81b5050e2294135826d0bee06e444782f70c4e28dc2e9845f044f035c72741b9832a0a1c452826d04d610e20dac227036a085c480831503f60b4c53580b3032a180c7d2826b114a0a1c07280ff053e0c4414188b7067a06e444782d70586047c091815f0ffd06e60ca829f03720a0a10bc1fb05a606d453580b30aa206542a6860308620ab414380e5143a03fc14f83110506189c180833d068209842438bc305ee18f40f684ef0a1a085c436886905ae0b0c08f812302be1fb210bc0e5042e221442882d90586047c091815f0fdd085e0728fa5042e092c42a82c3023e048c0af87ea842f0924335818505be085c17686e1040a4ba2286cf4b09163d32277c0e514d62304433889705be0b0c08f812302be201a161c16b24520b0a243c19501660ab414380ff053e15342a883110c4e117c19c8bec88cb158475b42ad85a607ec2188fa504d606d405985510a9a04142fb846509aa18045f685d30c4e220c16d846f055a492429f8a21278e1f3c3f880dd1ab111be245848f1cb911962a8845f055a122c24782db1cb90ab672f8497278e0ab4808443185a607ec0da8a6b01660654113828708ca121c2ed850d0862171c2d4861b0b9e229c45184bf08a61414277871b08de038438e87ce89df180c39280d309dd16a60ca8287090e176c28682470862171c2fb85510a9a180c31285d71156135408c930b278e1f3c3f8892f1576257a286c5db0bee4e344414487832a0a1c2fb8551115a09ac1368487112e28dc2e9845f05b62a1a243c195087310e4718446581660654113828705a615442a6862705ee119445688c10482225a232c1fb0166089c2a6855105b6189c17b81b50bb610c42e7845f0e3a119223dc0270ad511960ca82871146220c9e387cf01c2277a218c5f7032a0a1c2a880031786180490b93c709aa0dbc22f84671145089e16981b514d602cc2a881950a9a180c0728a1d020a03fc14f83110506189c180833d068210c431e81ed08ca11ec17b8227110911ee2328185048e089c4368855042e0b7c23d832d0f821e1414a86af107a23a48ae80270f4111ee4368a070b3a22cc92588bc844f19ac0c282b902d61ab435386af0cea1d443c2865d08f6089c427915d12c6009c2b2801510de1e6443e93b9044210dc0f180a688f7073c2d0859d10b6492c4314465918222040e78866886302cc5e180fe885310a4126824f1bdd10a659e8d8e85a707ec05982d3085210c408280ff053e0c4423244698ab63fda232c54d0aa2189c24584dd17862fb431e845f20d6156c7ae44318916125c73892491c3e031c6ad442985a606d4059842905b606541438e6d0e3a4f1a214c0b30aa206542a68a1d020a03fc14f83110506189c19e834104c23fc47ac8429178618f482a81ed03c2213a214c195085110460658dc685a707ec059819505a6104450e80ff10f20984214cff11f66080482b4411832a0a1c45282db061f065473682711f650b6e1c184d9127d0b4e0da8901016615440ca854d05b64c4c169830f143a041407f8879053e0c4414186270c5e22dc19e834109f21164208885f0b1607b40f588fd253a167420a89f31f7110460e78ff501aa3b7a187c195050e22942fb860108224c4c2a8854d01ce39c418785cf0c4a13e406a8e1e861f38d448e855b1ce50b4e001819508520a1c45284d509ba136447887db06de039c16985f91ced0b6e0da80b305b60c3c214c4dd01fd0c3e0018195050e229426a84dd09b21f6c1b780e71cd6158471a42db832a0c3c10782da882304643ed42db816606d40fd830f10f20b6c03e807711ca47043d642db92020c5453581950c06340467782db04020394883832c861f07ec0da80b3000e01d416d8a1d0132470404942db92020c5453581950c060a1c45280ed1cde05bc72c85f705161abc3008e730f0a4cd432e84df221107ee0da80b303f60b6c0828e7901da07ec05982db020a39e40da88a5278e0c3c780924920e21234130905a861f02cc0da81fb05b6041473c830f0c0622b445293c70aa2047c51087f1024a229c30d82611156416c28b848d090e26a4838842507b70ce422c430f914a4f1c2a8854d0c4e2264130905b091a41c49248f01024624ec3f842db816607ec7fe81951f7a06d42a8854d0c060a1c0728a1d01fe0a7c18882830c4e0c0416d811f061e048c50e80e51ffa06547de8a6b0cf24da43c286af02de07fc49d87ec85b7065414380ff053e0a0c19e83010622039453583db02d6230435482570db2225c16b82c083f715440fd845f01660b6a1b5c0f304d222dc15c8fa485b7032406b8e0484c30e0c26d893e83f706d453580b30aa21534301826105b6189c1b58105115a22949b487850f0e1dec3578a41113210449e38f391106) (ReplayFast.packedGroup 6 0xc0c4cf41698cea1c5c3a880a3081e0f64307412584ce4dca059c1b71ea5026e38e802e80570654059812504e64d74187826100560a1c04d871d0559026e7479323092a32f42788e450006026c3118a18813721cc2068eaa805717dc130827326ba049405981950cc2179c0158169036a026c16e8487845a083216ec441087a10ec2128003000e1534301849508464d4c59286110c3e164416e882d103e20bc561857b1ce638a415c8e6085bb142424382dd10da01dc10942dd8a4a06144f5807710de21c443f84c105ba124a243c8bd090e21f2284c525030a1e9c3d287b30f42130416e87b10927144c337857b255218e2109c1950925026e0ca82d3092a084c410887311d619bc10e809b0f5201dc249ccaf195a080465d409b913e21cc1858185013608e4564915f06a2130400a802705aa1f5c39982932685084e1698495084a084c166844b0472457c1a88015004e0b54249807d10d621bc3e384c102621a6c3994493902e204441687bb061608742cf8189052644c2166c493102201ec3c74213832a001c2a68cb5195a32ec1ba8407059a32dc4378443079106d6139935d04c202cc33085e7005605a400181b5042628aa249c07d00f21e62109c26104e64d7405985e7005619840b4932e836b04549978195000e15342b59333087a110c10783c90426124c28481b5002e2be43d4859f0f6106d60ca8b89171e06d45c84509832a2a043a98cac892706547288e41036e2e52109c195041e20243c9884b108620dc2cf8079197505a60ca80070a9a10fc222844d08920b4c1e480f3022a15940b48ac717122e3c5c88b95036b101c571416995aa1efa079c44d00061cb2015c0b30bce1984130827326ba04941568115002a05a40da85090056009c2b280f3102220743c7882d0982084c410859f06ea01ec69b42138cde086c0c5842500060654003854d0c0610ec211881f26a6184430f882f1586144c2bd82dd0c721dd43bb86750ea219dc0528bb70926084a079c425000e15340c2852501e621ac454889b0f3e19bc2608077225a1a1c33a87130e6a14fc44f843b084622749a985130c2222aa29fc59f011d14260da8015084a000c284850d0a7e03cc43588a90b9600c444d84410982227c098918d04a9172e225843d0f3e227c03b85a98b3e3d4a29fc195000e153440b8811034615ac225843d08861e3c41083c915e91436001844d089200c2284c83b01e62022278c1951cce39540ff8cbc893306541074495800e024c220809884c3098405944898a16141c3fb446f8b3e01ec69f443980ee1a32187c0b3032a17641878105147e03fa187c5d904e64d742128125016615440ca828708721144924931323ee117c308861f08de0ab424b849509121264278830f1dea205c44c81230fe113c6301826d102e22ac44c866d0fe2048c6488ee305163c4a24cc15f068a3b1a237c5d9032a11bc24c8e1b01a6392224cc26b1cb238d4737828b1ce612641f885611cd512662a685b10b21123e2a6843b087e1642237c195050e001c40b889908de227c991844110d61e7c049848780ee27aa237c817060e065423789eb00fa13c2237c8170a4a001c03a933302de226c35584c106ea1c8c24c44398bb20654143827326ba049405980070a9a0cc417688170872121c245846f091e227c28480950132111c22680ad211e2e5c0f788528a13065465a81ff09e301e4435879f064e13be117820a891f0654143800726461104435809303fe32d2243c19506620a1c0038e5f1d16121c44d8375113e4c8c220886b012607fc65c4487902e001c999844b087a121c65c4439902e09cc9ae81250006001c488849720223de42b0908508720db4999844b087a34cc243c79f00f2227a21cc3e507e242c414590ba84e74efc13944318ac24212198ca8706623f542468fe28663123c24b8fce85db09ac1388ae085c73a841358e7085a7065400382d284e709cc61b8125055a0414161845885a70834107822f01290b0e2a8800309b2135463c85f90706117c4ef825d08ce22348b88a46855b4f1c54987ba84e717dc0598323032a089a092c0b3024a09860828195064603fc14f82278bce0a0a0fdc227032a07ec6774227832a07fc1018fb88373089c7d241b5800e09820b4c19503720832092c829016617dc0b486610a9e22940da812484c302bc0494227a6f234020fdc2011a3906e605c8003032a001c107822d266600c2092c5f7016605a4330854f114a20a409288b7060e06540dc8e591c6a392473a820110f208344c6822d045e08c442f88470f5a23f40f081dd052204020dcc125116e05a42fb80b30cc2153c12288a482d317dc09288b7032a001c14388a5037205a4120888f03f60ae410b93bb028507ee7d2826b1ccd05a609280b303f618440dc88b711fe0b7416d88291cda04a426f83070c06387c16084f90dba39bc3578b0102d106e60ca8287037106d607381b483f7065414388a5116e20a400388fb029607ec113812d1991089e0ca8287114a22dc414800711f6052c0fd812d042f386c1358e2c83f722dc4148195000e23ec0a5812d1e02387c1388ecc824b0494059831d0bee153c0dcca93036b1c743ed41258166187c2a88463024a397c06b8e58824b20a4059831d0c3e23ec092861311fe06e40fd88a50b8e06d410b4125823e049416482ef0ffd)))) (q (q (ReplayFast.packedGroup 6 0x25ba139cc5918a6316c2748ac484c300ac1948007013618443098053029204fc99485f70a86000c0ca8403012e08341168a2b0239096e12d80450a1d096e3c680490fed019e4fd81df03c2304a029c54d000e026c30893530aa2118c17b86130bee183c015832926ba065430182fd06a20854284820f2652108c08f8b03093a19bc12d8235090a09cc993806705ba14640c5826100a60ec42378879097e21da28cc79f04821e8216ec88f0f3a222444684bf0316014a12dc51301360bf412d857505b9096e301860f0136184c2a882f70bee00ac19482fd06a208542a680070c224d4c9ae850908464ca408f8463032a083c5818519047212142b4849d084a096a139c7a9031609ca24ec42311d622a445e889304824c9a12dc66f0b5e1d2c3a88725093a096c446449d8a0a12742bd818b0a66206c3d6457b84e6146c39a425b8f5622d4451818b04b514662fb832905fa0d44997823e8a13144c2fb802b0652026c17e83510162058c16e80030a9a0fd40f392c2890b150c00185cf273e192c31183a107e2113a16ec5f10c95026e0158329013604c499482dd090a02b40ae44858006001c242806d02b912160ca80070876025c106834702bd0b7601592fd026315442a681350a11026e3078003000e026c0d982dd090a04c40f7932f00d504c6307809b036604c421e856a8a1f145c3d344f193fe13c2173c195189a30f40db8b4e8263000c301802b0c1e026c242800700e20b749ae854d0792143c22585a902621e343f587f9100a2e5c02482e7270a10242ea41318a9a001c1e485a9000601c428b86610a9a001c1e485a90a2e000c0388603026225742c180d318d504c62a68007079216a400180710c061e54431885b026215ec30f8c830762218228bc96100961e52287c60f25de026a242c1b302ad0b760d9854d0b22055e221856a813717dc307802b0652153404d81570b22164c22186190ad5055e2a680070136187c9a985130bee183c2ec802b06524d74001860305ba10ec22184470c6e025c994872b023e1514072821502ae01a4174c2330ad5055e9ae842503de18e4249818705d219b428b815710be216c42b85210a1d055e5cb804502ae4e12174c1ef0c6623b20abc04502ae1a8c35286750eee028c39b84090afa23aa16ec55108c617dc9ae84250006001c4e680710cb20b743d388dd11b2237c3fb88db269e19bc2be89610a322e5c643848519210b762fb8003000e01c432c854d26a61544231935d05ba19e4211807501220ba43f58805044227fc02482e708650ba64b0869b10c62194114857b05d210ca34dc195044227fc1728c8b18ba3134219820110fd19e62fb8003000e01c432c854d26a6113c2b488430fd220d442483b112c24e1232cd35d089611040a985d10e56040c013918885bb1ec43d9878d0f5e1e542bd804b270a25742748c868137183c015832926ba000c0ca80070a9a180c04d844b087a110c9b3859100d616a40988793090e0b72098c54d0b2207bc32c87eb0ff22e5c4ff8049026119662a6859103de258432c866190ca23b45cb89ff026119662a6859103de065432c8075041e4ca408f895d10b601ec42745a98a9a1644001800700d607bc3d388dd11aa237c3fb934f0afa25845cb8131a70a101c645409b8aa21534316860f26ba00ac00180070c0604c421d8441091e01ac0f785a900ea024404d86610f4e237446f88b10fee21c49a7857d12c2073c62e46618006001c03581ef05ba19843f589c9100a01242ea466183de258432c8865117e27fc4b789648cb307bc4b088c305d2175443188550cb215ec4b745d5844227fc21942dd83de1ec43cc87b30f421e343ca81cf0af626d204dc02b02624d7428985510a9a18b42d48091091e000c0038441087601ac0f7860f0c06047c0b885d50ad6026c16e465990c61fac187c96125a90b763018003000e01ac0f7830f0bee065408a81cd0be208548aa82dd132624e49be863513fe073c55f82608c6b1e5400c87c28b534ca427c84228263144c2fb860f0bb200ac2a68131088e16440a9872b0206039417f884b108e2104421883f0fd219bc29088c3030e143a17fc1950472009c0e64153a6ba02c405780ad22ba07bc2e84131a6ba00ac194860f0c6e001c04b9329023e00ac003935d0652144c3078637012e4ca492485f70a8610943018635002a19841a882d50be2097423f82ff0b5219642ba81ef0086054c35086a30df219d433b87ad0f521e9426081308cef029c114821b10f9054e0a98157132116a63c687f910061fb403d85a88cb3001c04b865912121ecc476887f13224f4a32cc66d0e6e145c3ba87770ede1d443528155131e1cbc47e87b111d6196446746618006072401846598a421cc231cc7eb151e2e5a31bc003032a1534106820f131a08b405585930ba118d62fb802b0a86001c04b872b023a040a319c8ff10ca103c46846318bee0d1c8ae856a8c1f144c01583290a86001c21f844d0b96025c39585f70bce040c079811c8bab15442a688570fce1fd44ae88d08ba3211c41a8843081e20fa2e5c1950462083229fc0970e55144e940802a8a1304cc31644f190c615ec43244938f5a1e543d487a5081f0dd45cb4261913a2374458826111110c3e45f88b10fe6257442a42dd912a2224428895d0fdd09ce44f88eb1166222c130c66f036b) (ReplayFast.packedGroup 6 0x17dc2a881950a9a176435281410c4e4e4422c84dd0bb20e140ca810303020bdc26a8341064a096c2bc86d5161636ac6b389111c011b5622c84d50af2000c26c836f0206001c2c5856518864e7493a8c410d3601c4093891118011a962ec80070292456418886a389ba040a350c195041e2c2c6d58dbf194a373c13581468d3b2b1c3c98ad30f7d1a6e0ca8fa51f8e22d442e81cf10ed19e63ec8845002e1eaa330ce0d20f609347ce463b832a03ac72a8a7115b62ba43f7449d870a065419882ed01d63a3c7228e79093a29c22bec7e10f8615f43f14579942a2a343ec4487800e000c03488510fde20e444988950f3a01142be82e6885745c46ad425b832a223c44182ed0661054e7b280d71f21014e2fb8153089a000c224842b005e16d412d844506da1534003843f0792014c9ae802b032a457424385790b1601b413985d50ba22aa409382e7168a2d345a48b4b16862d045a881e107a618ea2bcc1530b6a11340018449085600bc8ae825b088a1534003843f00a64d7401585510c4e189418d8531119201ac09382730ba22aa4173855b1681121e0a985b5089a000c224842b005e457412d844506da1534003843f0792014c2a185530aa2121c31386250a8a120452a4487889a000c224802f088a0db421f935d000e162c325927300da0b5417e82730ba2049c31c829915521d744fe8939111910ae2fb81530aca150c286811c84b716c40a9423f8aa21534313831b04b5054e029935d0a8600ac00181950a9a17dc11f844b088e1104243836d1616054c17b856b05fe08e40e680af016a060c9248533273e07c42ca864103d507c62a680070792000c1b681f10c72103c1398ae91c1237e44f88c1484e709cc3eb440f8af23e520a9c053005608fc2208447089617dc2a8854d0c4e18942c893d525de054a130cc150cae27ba12dc551032a001c2a686270c4a05049ea9265012e0d1c106423f8056014c2fb935d0a8610942a880070a9a180c11f843b0886096c1fa842b0cc2164c17b863d0c8218042ec85ef0ad60c842a780f508de0d447c48b0b012e085413086790f6a1ec420787a88cf31a6c5478679008a31b234dcbe11902027469b4679a7122a3c022825084c309843ca46618aa215342c786270c4a0c6c0a0933e84b708fc22180530bee000c003825b085601a431b86598ad615442a686190466189c17d83508c6f0cf4595442b888610ec029802b000e14cc2158097090b05fc19e815e885710ac015425b847e110c015825b085711bc2b5425b80564d74029823f0876110c12d81ef0926001c04b8261008a18e42998161067a05fa130cb0b10ce217c431885b10ae213c2918229152e01ec215425b83de15ac2378b0b1902195c130423f8056014c2fb85430aa2180c11f85ef0c02160c24281ef0baa049c12d86370caf30fc62f81e1191518de9ae81ef024e096c5cb85510bde109430f8b0b087a188c319890b11fa1ec446788dd1152295c401866b0a46062c2608bb90a2a465a319c57f11c216744384623832a323c6268c5d18d609ac572461f832a001c2a6820f0a1e01d41e49385080e1ea447588d50afe4a9a12dc5510bde219c42f886310a6176c64985090b36143c42d412784b6049c42c460f80ce30222eac5510a9a14cc0b0863f05de189a242c003000e01b403582f90a6607b41a08233045605fc2b5843d012d08fe2fb802b00060c842a780f5047e121421e802f0b53282c2b545838a9a4b4a242c02b00a60c8411f898d0bee065414185d9084a000c003854d0c060f24585809702fe4924299806b03de164431e864105ee12141a8915b042a15ee2bd906301ae432a2bdc003000e01ac2bd85830baa0f542d48f6f1bbe42ac129879c8bab238446e840f8a4e103a2d4c3d5008e3dbc6ef90ab04a61fba2c1c7f90f52011c46a457b9912035c63645338aa2153409a81330c5d08fe2fb802b0642153c02985530aa20654003854d0b2a14cc1e4823f012e05c410683472276189c317864b0b9e295211fc533089e0ea4015832102fe49240298195041e2c2c2fb854f01ea0a0c2ec8543084a15442a686030ad208fc1a8854505aa189c17b82fd0c7e11fc7ee89f70af62c3c2c18939052a2be492b8313125a1eac47a817911c5160e44788930a46103a2bdc9d9107114ce015832126ba14cc2118b2502fd14ce001802b0bee0c842a780f5087a00bc2a68595032a0a0c029855102e217c42b581cd068e274a287c1950a1d0b7621e8003088200c416e87be8a2f06dc289c1df2251143e048820e8a13219c431859d109d12fe83e8f9f2192383c24ec24d2711121e0ca83250e3111be0ca8325090d103e94f865680a7144c2f3805285bb10ec56b8ad084e71f6c3ea840f0f85098654b8856830f1fac42880dd0f85049e12d85170fd5026e69e8d2b07aa2fea029c02b0652150c00385f701361844309805302924ca409f8127015e0472093c02b0652001c04d86110c26014c0a4813f2652154423182f70bee183c2a180030c060984093898d05f6025c1a8843d046600c408e41278a9a001c9a982dd04e610ec3fc87a911d622cc44f88e71116061c110866f024e06d216ec86310a61fac42a879510a2218433782290606061c093899e84e715342ca8007000601a40a4896504b609cc61c82dd09d2321c0f08c3a85bb236c45c89030afe)) (q (ReplayFast.packedGroup 6 0x5e63c487b7008a0764001802f0f96187c56387bf02f2089e2fb915c82f30d1c11692650f7a1f441208c5280a708d4001802f01f6006c0ca811f0bee133c22c817900a61f3c3c487b70f960a3c170843503b20884022861f158e1efc2b281cd045a1f841a387c70cde0c2c39c8101054a15f42e78226886b014c11a81790f860b940f792d90c7a142a029c23502f2006c07d805305ca4b6421a85f10a1717dc001802f098e162c2d444c7800600bc42b88510c6a24e221ac01b099e17dc08f80fb0c022fb431e928f098e07bc25b885310a21fac42e80e505260b8434a42e58ba2006a0bcc01b0bee0bdc12b92d902ab0cf43724053899e116421285f7000600bc1618155110e220c3f7879d00a60a4c022812594fa04920aac5f7023e000c017857b02aa1fd402287a482ab133c22c81d9024e10ec22282df052e109416185530992055400c804505ca10d456087f91006099c13585e502f2201a0aac2df023e1e343d887a901ba19bc2bc851902821ebc285851b227a05522bdc2df052e000c01781950baa154c30f801d00321e4c3c681cd01ba08542bd461f85ca2d041268b3e8bab0b7c14b819511361fd43d280dd044215ee5488579180e099c39c45799816362c0ef8db28aa71f3c3cf87f1110603743b84435832a3e945d281df16850b965d38bbb03be2d1a092c19505ca088402280a7168604945a3423f843a08a43cc4235886a1534003801b08b6133422c844307921124001823f00d601b417c82610c6e07b411a817f0dca14ca130c5f7003615442a6858303ce484c5d5831b02e612bc33f423f8bee154c00d84350a9a001c22d84cd08b2110c1e48449084a180c11f85910b061654847864124262eac0f580971616176425783a1068208540bf85330af508fe2a9801b086a1534003845b099a116422183c9089215440ca81ef0af20d1c31d823f0c9617542e7812704c22c2c107817124ca18bc27e917b0c7e187c5cb463f90b6218c2cd886684c307bc130463b8af20d042f3c6e5003515e600d85790ba30ca4372457983de006c26684590886112422d8007085208fc04b8b0b00ca049c29982fd02c101960f7819517fa317c32b8065189d154e00d854d0aa217dc17b8257067a0bac288c6e50c4d10d600d84cd08b2110c21a845b0682060411a84490a9a16540be83470dca4b6432585cf251e17c49d342a58af20a943f744bd809225c417344358036133422c845b0aa2001c2a68429012e05ec3958bd50c5e13dc1cc936088530654192820c81f7006c07d839d832a0b162f48286844f000c4fe93b70c9507c620b8380827f10a482c91b11eb1014e00a801d003220e43ce823922b900ae19484dd0bce04fa00dc02b0bee014c22c801b01d717d436a86a2803700ac029845900362c142a685512296189c0be833d06820c8431780eb03e24c4c16293a11f26452c2a885ef0006001c26e84d909aa0bdc0af8a2503d6049c11342c5a29615440be83210bde0c941a0817b08b2001c2a68a59079232346168b0b058a299c17b85510bde137412d84d50af238040688d66858b065483e8e7520da24447dc41f18056006c8a585510a9a2c14317805308b2154c26a8a548217227c43585a1115903ae2a685510056006c8a58b050c5e05ec02984590aa64cdc4628a54803707c4029845909b20e0c00d8053005603ac0b8842081d7014c61b80eb0bee1744001801b00560e0c36c808b005e282c0ba856b0cd21a92075c02b01d605c4029801b084203ac029930681d7014c22c839d00a6116426c8053186e1744003800303e2006c01586d9011601a40ba924900a6116425e85f70daa13541b7851102920b142a28257042a089c09386d70802138c2ba891d0cd226e42d980eb086a16bc3aa8699021618ec3ff885f008a1eb2085c293032a096c2bc8c41162a042c4888da0844f000c017800700d20654113863f09c6096c2bc8b1518151446001805308b2006c01581f10db2022c26a836f0bee1b542e8802f000e01a4924819509f20fec09382270c7e1b748b284e38fe2214c44d88a30f3e10dc06f85110032138a36ecc1f01ae307236cc01b00a6001c20e84f922b11b5e3db87c3008a1e2231fc22718462d4c0848c188ba3014c9df4227832a1f6c3e7822706610b0e0c582c283e300ac299802b0652014c0f842c383121e22075c8fd0fc203ac16140ab8daa040a00dc0530056006c0ba80ab03e330dc33440ab8006014c22c84d909aa0dbc26e81950056006c0ba8a6d070a4924003853325b20bdc055834705f618fc178864107f201c42e88565041a2c2c0f845d1870a000c003807104e600cc2e880c3053240ac093893914c502ae001805308b2136426a836f0bee15341a88235015646ec36b85b30b291b5e2fc864a846b001c11a822b012d1a962a8854d0b1608dc2a28626844f0bb4611826918e1006e02984590056006c395822701ea1a8a113c02b00361cac19485f7032a089c081469b840a080c7d244bf849e365a00dc05308b217d400d42a58af22ba43e5401b8d4a00ac2998a6d2492014c22c85f70aa2153436a86a303022f5419e8341064a189c26e801b00a6315a00dc4590d46095c26c8003070a001c1b784bf13722c2c2c5856518864e7493a80330d3601c409382a516a6080400d46d5832a4e42352c02b0a6629b4924805308b2) (q (ReplayFast.packedGroup 6 0x6c14a858b0166116c17d856b046607b431e871f0bee2eac0018575008e001c22c843b00d6079c17b81b30806010c02984830aa206542a682e100ea125437e841502622af40fb92390c5e137c1968b1306b6204c82b435b849e090481b912121a90cb67c28f4f1ec20c0e120912085c3014c0ca820f06560b1e1638a2081670a5417d858b00a606540038095041e02c41708b0b19d233e468e83030c6e07b48d5834b046617c41418d4f04d61e7c45480b310750c0e0298195000e025410780b1052a162c1708b0b1a3a33a402380430aea18f46a6824f04ba04c2170c2950b16006c22c82e1089e163c31b86e485c30a5422c858b088617dc00d8bab0dca160c31b4295808e000c0038459052a111451d806b05f216c40f64295808e006c14a863705c209842fb86e50cb10b8602382950c6e006c001800700d61b94166c5510a9a18942988626852b15343c8859084c31a4c00d4237887610840dac4a508b105563ee83fa808f0c0c02381ef0a760d6c0f780470b1e006c2a8854d134208cc313815503d5061e2238458808f006c2a8854d008e162c11b842713360cf428840b1859a20843d4807710e5011e00d93c103de160c2a6859105f607ac8aa8233042a0d04029908f000e1204049857503b2006c212854301624cfc0b08261065a011c1b0840f030e1e3c3cc87b10f3a0614183869b0cde131a0c3c053059a15d40c58187060e01dc3f6886910fa0b8414a8100830f014c00d8603105a2054410866f08b6061c0da9199102d103e242818b081e20b440888150cde1a6c18284c7852a0b5c89785aa890b1e3c091878c881f048c4b4436190321e8403b886c808f07bc2a6859105f605841a0933f0902423c1b0840f17e6337466d82b90fe61e8402388b0881f4554119834b032a103c0db856b19f22eac22d8b0a881f2d7c5ae8b670572260a1b0c19519822d5c0db8cbe865b20243c988371082212c41c883d0fd201dc16b81230a2a011c96a4261800628aa0b4cd4d0abe33a205bcd2d0ac233a2058c42503de160c2a6859105f607ac8aa8233042a014c84784810036180c058856b08b62c2c0b483a908b6001c0498195074202dc38f8261059a222c5718b1284c30d845b24169961620243c98843106e2134420884b0a560cb403e81690f0502de7ce855d1edd02c602980070c2618440a540538036000c2a68053016202dc56684ef088e0984172c1ef09021642130c54d00a6000c00d80b1016e13bc2238acd0b2a174402980b100360b942bc80b704c2000c277854308960e0427b84b502e6138c56680f7026a1534003844707920db496c8b0b00ca0bdc9cf82a5081e37e44f88e0884c31534003800309de111c1e48acd02f64ecc0bf932909fa4b7407b833d067e2c2c257815d04ae0a946bf8dbf1b9e0ae429940b781620b940298003000e0c0c22c8447016e01c409a8484816f1534003857900a60c0c22c84470792113405880b702f605fc1308636816f014c2bc801b060611642258381016e0b9427b84b502e6131c17d85f706a1131e263801a8af302c4029801b088211642bc817b0af7129c210457980a602c422082e509f2107a285c441278113be22c84d109dd131e2e892d885cb0b942a684c70aa218bc181845900a6142c2a9c5f70a8914ce3508e0e8a17113422582390ad513be05f80bd04721aca271c19509dd131e05885510a9a05fc994831b0c5d120617d87728163006c26780b0846b15e49c5885c8163014c22c844b089a02c405780fa82f3001c26340538036014c07b871c814302849538689119e23d446e870b07c504c63ce92a7112501a62f284b880a7014c00d80690ba214ca034c0531276014c00d85510a9a04c4510817880a708d4001801b000e014c0358069024a11149e0412585d2049206fc5f70b51014e06f82f70036014c06f89490aa215340bcc5d10c4d0496001812481bf037c0bc8003046a049601780fb832a17dc3ab40df8006014c11a801b01be132c22c844506da120400d854d000e132c22c8445087e0f2496e85510b9e18b4312831b0dc9037e06f81d900360a9407d891d0c1e133c882812681f7049406f81d901f608d4271829300060a942bc8179005e15440ca854d0a160cf419f831b06520734313864b0b12049c1288a628a17014c003817f06061164263c43f0b96025a181c4cf003505e6029801b000e0d040bf81790462025c21f93c082f3014c1a3926500360d040be834b01be07642a8854d02f2259437286270c96173c15280d30af105e62a684350b2a006c2a8854d099e2eac90984590c5e12bc1f384fc81bf08d406f8179046608dc2b5418788b210ec24785830a15037e0928235000600bc07d885310ae1fac31a8303030e097426380df0ba621720c3c187098f2df42ad8b6e860710d412e8302886b006c2a6863d123a45142c984cb22090c0e42b8635000600bc0ca818710a2131c5b88b7316de17c455c41798aa215340f781eb13360cf432085e70c4d04960298235000600bc16180fb032a180c3e787d50f121edc09287c303de15d40bc87cb051e0b8421a81eb13360d1432087d1039a1f8c18187bf0cda1cdc112927a886b0854119822b046e1efc5408a890fc105e6179815103d504963ea8789086e1edc001802f058601140bc84350f7e2b1c1488124886b065415181510399) (ReplayFast.packedGroup 6 0xc0e278899285bf213c16f8868859b222c2d0886882030fd4036404580361c7c02240fb8a5605ba022c01b008a000c023800701f60404285806c859303f440a8883111a1f2c073846684a30654046820e8203006c023804501f604041649325024e000c22d836d0a9a09741668a39054a134422c8251087e0f844468595134622244b889ee84a30944551825318650b3609382cc8593040400d804501f6011c02982c927810b3660b855f18090b262a68441087e1254093859500ca08f4427887d10e215fc4c98484847b065434d8bf504022fda080c0fb0036011c2a6823d020217dc8ae8bab0aca0d041a382cd0b2a192a163c195045a2bf40e64101847a03ec0228047003615440ca854d278210fc2ca81c9058e040410642c7803608f4001804508b603ec9e08441005e0aa421f854324aa014c0038093235a006c2588423164a0572153cf4f03fe3cfa146c1e503be40c2132c80d00ee1e52130c84f0f320124438424f80621acc2208b86847b006c022822388b6072e26785fe82030cf432593d681f7006c022843b278101160238053003615440ca80070a9a011410782d3012a0cf49eb864b278202ce22692b6808b011c0298007013202cc08f80fb0202072c427881110e621ac3cc8185061a14a4216822102da1ab43538675014601143f6823d044621a416f828f0dc22adc557824f155508f6435881101fa1f1c0ed80e703be32ba0e5c0fb00a6001c04c81ca84470bd49af410181f602cc536800700a6026400d81010286109c1c084810446072e0e58130844721ac436824110d20bd41538258843f0c0c69641018bee04020e5c55f0395076e0ca8cd919ba04c45268caa82d306e412781ca820303ec059811f000e014c04c8047032a28dc2a28239047a04040b481cb0262093c449888b11064f4441c4131832a04c467441cb832a0b1c6a64169909e2044439886b10d220dc43e8185061a14a414782df14ee1a9c0b6410199ba06e454f886881f702cc536800700a6026400d80b101f6099424040fb80a60e2c07d824103b503ee029838b016202cc0038099008e03ec408887310da0c3408081cb04c205a4146828f146e02ea0e5c047109e085410f82230a8a20dc43e81cb236d04060298873016229b400d840d0816109c1c081011eed098642782df03b7097405d416980a6204429481850036180c3e08261110103ee029838b016202cc536801b032a1a6c07d81691042076c40481a31fb610247e98265884e0e020edc053016208e42a9416980a60e2c059804700fa216c2a9869b0162065411c9155108602ec0d181971e7d03ee0b488188167014c00d80fb016602c422693c082d301f445940b381f602cc00380530132011c00d816919ba06e46628d01109e2044436812d03c2077c43d8d1b17f24a7424092dd09fa0e04224854682d302cc00380530132011c0b482c9094a213c408887310d614a4120886903b6330c09191730fd9076e186818505b2065415c8cc1197e2a9c0b6826503b648aa252c195094a0ae41008cc0859321b41648201094b34342af8cda8593065457940fb81f60b22242c25d10d10b2600380530132006c2fb8bab161605a207dc0b300a6006c058842701f617dc5d5832b0ad608e41a840fb868a0d1c00d80530162109c5d580fb16161212059c053008e006c05984a50592001c04c8003144201c456680b1024e2ffc2af8bf2894b02cc00d93c1088a0b265858261863a1b92059c0b3000e014c04c801b02d202c4223845909a2129205dc869111601f440a40b384c2001c0298099008e000c2a680bb0592192c2ca8a2100e22b3405942c9800e014c04c82610a9a02ec164833f008e165c5108003000e01c46b5806501fa049c17f93bc8177011c0298003000e15341a382f105de165c0388065024e2b3405d84859ad611ec07e4261808e014c263834705de098424244c78036014c02382c9068213340af853b0909129607e8d6a890b001c04c800300e246fc059c0b1024e2ff2023c01b0166011c213c4cd089611621c5c817113e01f44354047808e02cc1c580b5084d120699381b910e50e2e02380b3071612640568427a782006a1c5c0b30716014c00d840f892a4f021fdcddf040236d21c5d1b701bd0cb62fb8a0a852b0e040ca8249052a0b841c48cf10607080468142e1832a33cc1008d04852b233c2cf88c68497158469640b38036133c0594249832a2d741008b5a83f7157c80b41018abe42d2059c053032a001c1708101016607dc34d80930263336c1008cd88167040400d82950b1602cc22d82fb0ad608cc0f6863d0e3e17dc5d58a0b002a15d422c843b084a0bdc0d98403008e010c2418551032a15341c59239041e0f8431780750dfa137c0988abd03f6204c7d28f3d06063cda0fdcf771eb20c0c7a5410185c2006c14a858b0166116c17d856b046607b431e871f0bee2eac02381e70602000c50580150aea001c22c843b00d6109417b81b30a92010c0ec8053032a07ec2af832d071648e4107807502622af412482410496146408088bc871721f43cc8871047e265c8d48676865b065400381f70d36024c163cd0d040233ea0fdc5510a9a0cb4163862e837307ec0dc435b898a0e2a196c01b08b2100c0298483032a137c30d832b03ee083c1f086fd065a204c82881e91fe10cb60ca898685c3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6c49246f98ade0d941cb87a28dd300fc99846a983ee4c421d6c36922b610f41d6451f87e20e8c95d430788ee247216cc3a306d9051e0ff9223244e051c8f382d90d760c1c88583bb076e147c283816b0d621aa406b925e8dcf156476146e58ab63ba2370c5610dbb035c75c46d98ab23d7a27ec45109f91b5e0688e1e8d67156c64346ad83ca078462d46a59d36033c83546a38aba246222ed2eb08b91a861f384588d33299434ac695057e0aec7794695a28e3b82344d1831d351786138922f15e2178233fcf21018e37fa33bc5590aae156c7b844fd819613f40688d528ceb094c52444b3819637321ffc4b317ee0ffc66d466d8a760e02334c3cf23f1196610090f9222519360ef89ae846708cc6d7464b89164542320cfcb09ce3f0231dc4830ed518de8fd81488c5f10348f0918e8c4f10247d4462584d60aec0a3461f8a0e1ac230dc4832439185602086c48c27262c297848325b5184610289451635003600681208a5303dc0be411b899e061a013c2a9004e046a0b6c52902d9030e01e80988047008c22580c28c1f352c862840921a518060df81ac82430d5c09045ff8816080c89045e78ab238fa2eac55d1f1d17467b985591f3116ae15f8fe08b5315c48f5458fa43601fa2c1c58320e613b482f458389d213ac834457f884e00c22bec0c51cf90f7613483dc8af30abc326421f8af2087c6784579a70607fc1018fc48acf08145904433a7360412110c221009210ca2a9c97512e6314c15e8c60826f115c09b453184fe041219bc189066d05a60b481308903108c24042dd887e0b7210bc531042d146e26c910c88e3146c23845498726477a299c40b0ec910d62b684348a6303946644515808627c2288c4c30c2903ee18a80fa89fb035494344e385e24dea266c5c124f912f6269853a886b16ec7d7442783de08cc93343f98ab63c221eec26d1f9109962f79361278109462ad8df682af111c1fe83f900ba0dba051c325063e03f2022c00304a200ba00dc01b099e0112029c8d5103e01e43d34047901a216c03c8794808b028c00d83dd097a09940518045008e014c00d8459086a055c0038427266615aa213c54d000e0f240ca820f109e21cc438887d0afe133492083810736109c24244bd84ca028c022804700a6000c0ca80070a9a116421a844d0a1a1124222809506da0f24107848489674cb40ef81e117f51216001800700da20dc4278871097a1e62132c459000e014c0fb8485013209940518045008e10d4259844502ad12ce00180070a9a0f24259806d016a112c226836d052a02da259c003126e0872242c0a300360f7622d85fe84cb0a9c34d807503ee028c022804700a6000c0038459086a0f74220843b00da0994146806487bb07dc058844b15fd08b6153819503fe3f9c7ed8fd303c2102442d40a3845a07dc022804700a606540038459086a12540dc80a30d8a0f7409884850966156c68444b38402156c67b448581ae35121eec0070d8a06e40ca869b07ba035c81443dd81ae4e02153c69b032a0a9a051c053045a07dc22c8495008a011c21a801b0006001c051845b088210ec036836d043a099434d8657051a3e540f18f4e843b07dc098821d047a0ffc42c809b07b20f7469343ff83be079468440a3890a014c11681f708b212540228047086a006c001800701460e1c2138443016201b4098821d047a167c42d8ac90092235210ecd491a7e27c403240a3890a014c11681f708b212540228047086a0e0427180a3099a15fc25981f7016201f4223881e8147014c0238045045a116421a848509c607dc0ca80a301621a6c22388d50afe40c40ff8fe68147014c0238045045a116421a848509c607dc24a81950146111c46a857f19ee34241008d488147014c11681f708b21254098801b008a011c21a848509c613f410e85a7084a113c3d483ff0086028c3478755118e156c9dc44fd8702000c1b78aa10be2248a271c1f7092a203442d807d0b3e04c4263c55b1a9112961c48f52890b014c11681f708b212540228047086a006c0018195000e129427184fd0ace10fc226836d070202c40368131090a216442d809b262e0cbc11e820113e2341a242c4c711aa12143d444fd83ee12540018007105a218c46e84fd08b611041b6806d090a1ec227ec8eb00fa04c493784c689c707dc24a9319088a110c22388eb10c60e0405884b3898e04c2252c045008e10d422c822d00a6006c00386c5094a486427144a583ee125400180070a9a0f2422d8441087e0db4036882d10c61ec446e8077009208f498b422d808a006c003822d094a1b1422c84fd10e6104c25944fd88b2001c2a684030792138e2218381096717c425944a5808e08b4427804500a6116421a8495094a112c223844d088221c443e8873070215fc266c4cd09c6430420590b289c7103420490ce899b131c67344a5892a213c2529319088621cc0588381098e33a4671840719c1131e2638d0503c234d2263c4c703c2342c2038d06898f27746a444a58f32213c001800700da21c449b8485809225c44a6422d8366011402380530036120c2a88003032a001c2a6820f045a0b1c106833d067e4f5c31e8459266607c4057809508060f842f8921900da2fb417b8163024e12144098fa518a231341458c4a890b2e5c4f78c0e885b21443e180e110b90fd60ca83191459) (ReplayFast.packedGroup 6 0xf849e0453d8036097c091886d034a038c2a8853d0e051e5e29c84588e07038c003854d07921c0c26c853a8eeb07bc42a87751e8e306c7af47758eea3fdc0f28c528eeb07840ef8c6a8e07048c00d825f1166001c071854d079222dc16d8551115e0dd477a8f590e06117c06a90528e0713542b09359208113be0f788548247038c003854d09de048c2c183c88d2b24041ba88d2824713bc09181a501c61e5c00d8551275613fc22f86951102181c43f84d50b9e1164322843f0ee91a5600d81a501c6154429ec4ff08be0f8462b44ef834a1fd43cb8551003613fc001845710621f4a091c01b0e06048c2f28c268247001c071854d034a1c0c3cb8551003613fc001845710621a543f083c9140a14f440887e51dbe340409180b10fda111c03084ee8fcb1e5c2a881a5003613fc001870308ae20c434a87e1000e038c2a683c9140a14f415f8cc5023602c23f0c01b09fe115c9d589d508b61f06438887706ba21ba381c1a5003613fc3fa80e30f2e154400180070a9a117c2c183c90c0a0db43e94605887a46ca2c1c01b034a13fc2a8845f24c61ce43fa80e3077a12f430286a10d86160c3c6855303de079454b46058036154422f92630e7211d412e87e52711160e00d86a10d861e342a981ef270d094e439887906ea21ba0d2c0e30f2e006c12f80070a9a0f2c0d288b90fea094c00d89070c0e24144e282f710c2067444842538036097c0d288b901c615340038252834b006c12f879701c6065c2a680070796160c38187c103ee27544608605117e271442a81a51d72077c0f0856118523bec1fb8ef2834b065427592cf1eba3edc36390f5033206923e0c70301c6065c2c187970036097c0ca886d0f8213ac7db820120d91f06381801b04be21b407181970b06065476682011df91c0e07181970b06153400383cb0f2e1fd430586090e061f04129c2530f891f0600d890d138a219a381c01b03be07842a985eb0f19160e3cb8edf09d63fd2129c0e3032e006c00186630cce0cf419f83230652136426a85f309ba09641b787e5059107c658f8382832f1544003854d229a118a071c7970036097c2a880e30b06065c3f181f11266094c77a89d71fe1094e2a884610996006c0ca86550dfa198c0dc820f110221ec305886c83e3038c3f181970b061e5c00d825f032a1fbc45c87390e06116c3e081f104a51f063cb81970fde038c3f1870308b6006c12f88b90f82000c3ee87d38ac21a52381c5830036097c3f188b905b61ce2129c1b9041e21ea0cbc5830036065c28082528b07038c00d85510006160c499845b0a021f0423084cb08b210ec1b687030f7f1584821470381c6154400d85831266116c001850108c2132c22c843b06da1f0424184030f2e0df4378870323b21ede2b08ef28b071e5c00d825f0a06065c2c189d701aa3fd22c1c01b0a061e5c0cb87c101c6100c77c8fa91e02157c2f88efe832f006c281825f1dee065c2c188b884a7006c12f8551032a3ed4828819725921954737828720ce09c444c41978f2e3bdc15f8ff281c71f8c3e0856101c5045e45988ef0c0e23b2071c0e30f2e006c12f8ef320861fa47f740e38036038c7ad85010fc1038e3e987f10f2e006c12f82530a061fbc3e088b911ce038c47d83850e720dd446683a1074a1162002c0030009038e3cb87ef0fd61efc3f3889101c6045c400815f068e0d1417c915d10c2065c42441178036097c0ca80dd0fbe045c07b9365085e0aa476681b71091038e448855111e6175c07080e3129624ec3db47e78006174c00242538f2e006c2a88003106211dc12e87e30f82118c3df82530fce2244445860907622254444864507e21e8a3f2c7f50f2e26ec15f87e505a11fd600d89f91e8d1fc63cb801b04be2e7c5dd8bcb0fd314044eb47d38fa61f8c3f087e90f7d1fbe27384ed1df11fa63e987e30fc2031c3f480cb1df11fae3df87970036097412987e71122139c276891e8fd31e5c00d8551000620c429787bf04ba1f9c12988910c122254322851f1665094e3df87970036097c1298ffb13ae26923f3c7970036097c45c888509da1f961298efe8fc31e5c00d825f1dee3fcc15f88b90b0614bc6e4825d0fc241923f1c01b0a011f8612988848fb3097400d825f0e7204fc44247d58abe3bfa3e9cb291d711f362af8dd08f831e5c00d825f1d723d1c4eb8f5a8f7f1e5c00d825f1ae6275c6d947bb830603fa3d9c183059d1eb62b0904e8f2f006c781801b018e37523c7c5c108c21f34987478d8f1a1e3c8d08ee88f1f0aec15c8f308f1b3fdc83c82bf1df51e2e0ef86b48457473c8dc862883db08ac106833d03d90e461c8841307011e069a692c4832710fc22481928eff11dc4c5845b06d11de62b7809f272e16523bbc3a106d11dd62b793988ee3105422c476f8ede08141018faa8edf33d41008d068edb113404b4765802200ec59a4343868604123aec1ed13ca07ba3a9c00f24611ce639c8ff1162e3b8a39cc7530e720afc82e47539dea0aec78d4751811600ba084cbe3021237c22a4c00f0a911ce615e82b920311cde39b849f0f151cde92092ea8d5b1ab464381df1f151ab60f186ad18751cbe2a1872e8e6b078435a47318b6e15aa397c47f0e5b0e441b4843b24811ca69ac8727a76a2bbc1b6471f872a4c0a38dc2010bc11c6600d91668e27413c32790488e17)) (q (ReplayFast.packedGroup 6 0xaec30586091d6e18e44868461237a01f444b44e988821072249c7a100360654107886d06c2087c0b383d507a613b42c28cfe883b116420e84d109b60e0a1d8c5610d31079600d80070a9a13fc9a9412d81a6038a03ec24d1ae101e60f2807d01c6006c03c83b105720af4812812d1a210ec603c801b03ca01f407183b10576335c0968f1e8763079403e8cc31dca04b6205815e81bb038c00d853a80f3006c0f2850100fa239c03c853d0c7101e600d81e50a0201e4473807d01c615440ca846108c603747788cd71dba07fc107887281bb006c00180070c16182447788ed25e646f44508241111501e647381e500fa01e407182b9025a18e406e882083cb01f403c80e30036001c2a683c9079a0ec41ed83e907ce07bc2a9878d10b6079462289648763153400383cd00f20ec41ed442f8d2a1684129436b81c6006c12f8551032a17bc0828775085e229410b836b105110be071801b091a125c48f82b920590ec62a68007079201f400d819507d211141f3844307021ce410783b103de01f4427815f081a0ffa1d8c1ef00fa057c206859f07fe218a03ec0790036097c003854d116601f41e483cd093221b421783db07d20f9c1d884ee87b7006c2a883db09fd0ec60ec8385000e15341e483e9088e0f9c22183b1092510be5c384d10d420fa422381ef0f4221541d8c07b07fd01f600d850100360ec403e85e50cc5059e0ca876f1a7d01f600d825f000e000c0b38ac3093201f21d8c195041e006c12f855108c622e431c8539071721b410083b082cf05ec00d825f0fc622e403c80dd0c724ca446088b30aa203dc07a8385116e17bc44c80870bb60e2c0b390dd21cd0e2e66a84091e39059e4eb84eb219903762a8817b01ee118a03cc01b04be065406e8079071612640b388b310da281c3f188b91fb20ec481d901f09da3baa1d8c01b04be07fc6688d3f13ae35420b3c0dd02ce057a1c5c01b2652061e07f92f301f9059e071801b030e3e941c582bd204a34445c1816687173b94661869b02cd061e071801b032a0ae415d8f1f1dba335c1008167881621ca0afc0e30036160c15c82bb1e6901f600d825f116621b4503807d19a234fc6a889d71a1501e606e801b04be000c003816700f21bec0af85011171057e003801b04be05ec0018ac31166057c436807d030e344466184ed1a0d061e00d825f1166001c0bd80031586057c436807d09be0e2c1d8889901ce061c4eb8cb68763006c12f88b3000e05ec0018ac310da01f42a88463032a0a1c9798655140e27b44eb8d3e871722cc436807d0036065467f82011aa1057e26f80070036097c0bd80031586065490a85031132039c0af818781c6065471282171952102432a8e2282bf10bc0af87f280f3059c0bd80dd01c6006c27484df0eea0e2c28180791f4a09a444f8817025a3b946618ef10812182c39c88ad0caa309a03cc55109be118c23084cb01c6006c0ca82b905763c7c66b8edd04d2227c40b83b100f222740c3879e8a070654281438b8eea137c0bd80e3003606543ec82b905763c7c66b8edd04d207fc1c588730fa60a1a3ecc7750aa2137c231817b01c6006c7d282690fb20af43058cc307164bcc44087e18d363baa3ecc77501c63e9413484df02f6006c0ca90251a223bc41c5812d050e20843e9c65508121ce23bac0e300361dd415c82bd1cd11dd6071801b1c3a0aec71744e982f6037427489eb0fc6239c415849900fa21ea381c01b1d5a0aec73144e981ba006c28084e88b07038c00d8eeb057a40ea281c587163913a60b3817b01ba038c00d8551032a118c47387df1056039c45382870b0e4bcc32a8b1d120e21ec03e85a113da0ae4685416781ba05ec00d850301c6097c00180070b0622e4561870302ce13b427580cf1d25059e3ba84e91a8e059c75147759a82059c74c47038036097c28188b901c61c0c06b8f288e071c0c0678e268e07139c59c4639803618e44bc8ef08c734a4c00d897a8b07006c28180e30a7a160c15e9025205e39a468884e902ce20aa2c1c53d0a72006c28180e3032a247c7788e1d1dca330c273826911ce20ac453807d0b0e261229ec0e300360ae429dc0d7123d14e600d850301c6097c0ca8ed11f4a22e415c90bc81bb006c003854d079a037427f4273961602c45b240dd8a9a001c1e683c90a7211649ac853b0d421b0c222844702ba037422b82730ad5121e2ad8bde84e7000c017801b032a466c2fb915d068205440bf8667054a02c45858ca481bb05740018459088e00bc0f78381088a006c2a8819508be060c13989e10c7203fc2fb85cf0ba603748ae919b0be2161c058866315262c2c65d40dd800600bc0ae81ef0d3a121c06e8b7d0ab22dd229cc551099e14e20d2ca3d113d048e51483810a9a001c1e680e30036097c0018195115e1bec459812304ba1f644428375116e115c25088b5050e038458a88988247154423a84cf08bd038e09181b90a7a069400d84ff01c6160c3b885510a71160e29e8551034a006c09181f709fe117c071854d0e9a097c00383c9012e160c25e8447115e22cc45b845906ea11d43ec442d885a07dc0e787bd116a0384442453d81c60694091854d099e116429e86e9037114f60fb8007077a046c04b81b88247038c00d825f000e1534091853d0e060f2426786a10d861dd2381c01b04be048c29e886d01c6) (ReplayFast.packedGroup 6 0x1a9c357878500fa0a1c07f83db08c622e426e807900361dc437e85390c72021c0bd820109164f6479184ed219501f6460866b116e14940c2801b0bb2197c2ce88bd0aca17c441e82590c8e08644428a172745012e00d825f000a22dc03c80e30aa2065400380e500fa09a444c85870246099407481e5053e100c3f189330a9e22e426e8115067a0c7c75f86390dfa21b40498087040202a424681eb02c2322486588550fe6012c1a64265832a0c840fcc5f70501079600381f90131048e00d80070a9a048c0f284ff079907e618f82d283cb039400d825f01c601f41348899000a01e43b885f709ba153c19080e88247039400280790aa2117c0fc855108c601e4003854d024501f6072800500f21544003854d00fa0794231826502470f2452c844708b20f6c0914265800a1544072807d03ca117c11bc07903f313543b841e580f2001400d825f116e000c2a6874d032a0cc40f2845909aa17cc26c88b506de3f1a03ec01b000a15444998538800b006c12f800510da01e4267845900fa113422580af03db0b1c2b5407d8036097c03e88b3000a21b44ea88c100f201d4001800714b202543d0817708de03dc2e5883d0df6068e45e80170b363d4a03ec4cf08b2109400d825f000a21b44ea88c10cd601e403a8003000e1dc422d8441087e10ec2878501115e1e8445e88b1158622e4283852b00fa1f440c18a6f0d0e1a9c2fb80fb01ca46b20c1c8b1032a15340218049211e07b442a407d8316132400c85410d22251a002c07903ee00143fd840e800b07dc03c801b04be00143e884d100fa041c294845906520992083c49508b101f600d825f000a1f4444c81f700f2038c0038269034601f441e80f705520bfc04940058036097c44c830b03ee01e4071810703120a4c00280fd02ee199c460866b099e116411b82650a0209ac0d188b9107a14740bd84af0c723afc10081f90cbe1e1c37682d503ba08cc42a417b803605ec520820121d613b4799417ba046080486b40058036097c44c80e300060654003817b01ce09a41368ac32296060c13284590996128400292711f91099600d825f118207dc03c8195046e140445c8fd9140e1674459843f117908de003854d0dd2105422380968307452c03c85510a9a14e43a68265097505ee071819500fa034c70d407d9ad60804719855f1cca05ec03e817f8ac2396a0bdc01b1cd2387412f8e5f01bb13ac051c4ff117101f62a88003125101e600d825f0006065400380dd014605ec15e86fb158601e444c80e7041e21b4109869b03064ea203cc2bd0036097c051850310da0654143807902fe116c457807d0006001c2a6823707960db445884ff08ae087c1ae88b4830707fc731417f814601f406e807901c6006c12f85510006060c0bf819708be4eac302836d057a22c407488af06be034c71042bd81461dd406780e2856f038c00d891f05720af481740e98006001c07486fa82ff01e40bf807d03ca1082156c4d50be6119c45a41f195260ab43ed417f83e201e2051c0dd0f7601e4111807901ba0adc07e817f06820cfc22d80a30006457c01784410af6116215bc07908b601f406e80032782110421f81e5005e12bc2b5829d22ba0d0453f41a7a236069a051c07d01ba01e40ca90ef07c2028c0bf845901fe03f4254828280fb0654107807d083e01e2074c8b701d22b0a096c6fb115e00643d0407d80fa01e43f1801b08460e2c32a866280fb04b403c843d000610ec1b6843f08821f8c071801b04be15440ca842307164b2432a828700fa0adc10b889910d614ec277407d80f210fc21187e3071619540ca855125920a1c096844101c6006c12f8fa506c21dd420e82691de201f4453436190da0d8446088bd0b3a342a20ecfa500f2100c071801b057a057c3ba86111a210e2e09680dd00f21104001843d005e1f8c071801b04be0e2c31c858311721f7c46687af00322ac21c5c539025a01e421e800308760db421f84410fc6006c12f82b70a7a0e2a15bc7e301c6006c12f82b9117a22e424988b0825b037403c8441000610f4017843f032a05fc19f83410ead037603c80dd02f6015c07b92f108460374994855100f205ec07b80570bde4a5409682b708ca10749df44998ac23b2220ec01b032a001c2a6843d08764d4c26f841d1dae3b742778edb0d364a8a20ec00306da006c12f81ff10da0ec6437887106730d7c34c42b781ba4ca42a8817b01ee015c2f79295025a038c7d28cc31dde09ac3f0886a81bb04b403c80030932037475b82b7087a10ec1b68914856f116475b800309ae136c1b7891481bb0adc0968079003615440018465083a27e406e8339032e11649d5843d06da0ec220ec01b04be0654436836103fe11041ed81971172116476984d109ae1072232c12d01c6006c12f819519ae330415d84e910d9107645b845311690ade096801b04be065424c82b710da119420e8cc109d30804668441d8932006c12f82b7083a01e2232c01b04be01e415b8499025a330c20ec4e906c10ade03c812d0036000c20e843d08760db434c846500f2006c0968499083a110421e843b0a7a114427787e301c60aec15b853b10f620444388507019e1ac229ec01b00060db434c853d0b071f8c6618639105621ec03b87ae8a7b15844fc453b857607fc66b44ef81c6006c0ca90bd1f4901f6071801b0aa2))) (q (q (ReplayFast.packedGroup 6 0x6542a6874d093e055427d87c110f619047df402b805a00ac00180e310da048c3a8840e81bb006c06e412380ea001408f801b0006134422c8107087e10ec2208175028204cc43e80310f320b2c43d87ed09120aa430c82d5061d038e001808d005e01e62d68030805b0e749e0843f082e110407182c7022a01e434e802c81c721bc4358799005a045400c87c681bb0cfc1a282ca8097006c0488a5a8057065416282af0056001400d800301c6134422c84b5087e10ec220836d009621ac44d88a9113a1e7c4ea80910cde22b48bf8817022a14ac22b801506b6228a025c0dd0095038e157802b0096000c2678459087e10ec220836d00f2037613480a99eb201f62b0904080f3000c01781ed10d5012e00d8e6d1cba0aec748402d979209a45c7402b800a006c00181950a9a1d3437e8417093e06d427d84d1050e45fc048808b0ea221bc3e3886b0f32006457540058036000c0ca80e300f20014091802b03ee012c201808d01521dd413480dd005a120c53987390dfa105c0da84d1050e00bc3cf889b0f9e006403e402d81ba048c071800501521dd413480790056012c0468091080607dc00d855107061ce4539848d056e24cc22f877109ae00b43b081f081bb2c7c02540a9805601e40258091080607dc0918005003602a41c3845b020a03fc13184db23ba1bf439c40a980f200ac025808d080602a40fb8123000a006c0018a4b0e7203742418813036606dc018807c81bb01e4015804b0122041407f84dd08b23a7c57640a9800a038c00d8c45051227d2016c003005a01f434e80050036134c5148679056e13fc22988490fbe005c3d7407d800a038c00d8ab126ee2e72025c02b00f2001c025823108520254226807d08b1012e015800500f2001c0b781e505a6025419f804b058e0bfc07e80af0eea116426781f08097012c03c8087000a057c06e808e8097006c00289f9005605bc169833f000e01e404a81e502be048c071804b058e0bfc07e80a90eea154c13481df0cb1012e03c80070ad601f4025416f80f2021c002815f0056048c071801b0a9a0c94237898d02fa18fc04780dd05720aec4fc897d12ce06dc2a9859517464b8c3c840dd82460014071801b02de06dc2b584d908b20ea45588b9c811f212c426859b108500ae00280790056023c0af80871615023e071800501ba023a0b7c00501c6006c0b740dd81ba001403c801b0aa2000c0bb87e31266118422d84cb08b2041c21d8a0502be0db434c81790b3a23841af88d282f3001400d800306da0ec20bbc0050036037403c80030ee2065c51493ab06da1a640bb886f06be21c20bbc00500f2057c20a87710246038c00d8551032a167411b845f23fe128c3318775050e09a445640dd8056048c00280790036000c43e817901ba05ec3b8819714524eac0af88cf11ba0db4100869906ba23d423a825d02ee224a0bdc005003605e406e802b0aa2000c3f1893308c2116c26588cf08b210ec46e836d067105e6015800500f223ac0af8087255905de00280e300362a140b7cc451d6d05861668896824700140718fa5057213ba074c269034d0376002808f01c500ae06e80050aca01e407d801b0aa2000c22c84d5099e137426c802b06de117c1c180330d320adc27f87390246123407487748247001400d83830e72038c47d89011196182c1c48ab1174503ee003843f0ed903a62fb817701d2116426780ea815717d405540e9889a05e206ec07900fa041a047c0d7056d01f6002801b0aa2065426a84cf09ba17d433182db08be03fc39c828706d500ae267801b00561cea025d33308b1001603c801b04be001c00288b7009601f44598385011e198c46080dd03ca026444c81050bb639147558e8f0b36101c1ba8561117a3a5c4578e8908924a6c94b40dd8036097c04786631182001445b80dd0bb617dc36a889881bb023c00d866300fa097c459807901c603740bb80e901a63cca074c8c1140e166c2e588bc81bb023c00d866304be01f4459804b1d5605f41928a06811f176400d825f00fa22cc002807900ea15440018007010e23042f781e50642099407a86fb011e4ecc74f85cb0f42068c41e408f8036097c03c807d010e230400288b71166148403a800710da025c50383130cbe1e0c38b808f115e112c051c4d908b1021e00d80070cce27549e6407d800a01e400d855100fa021c2f789d50cce0ca424a8c36810f006c12f8005116e01f444c86631182176c291866b00f201d458f88af0982028c3b884590fc6021c2128441087e10ec45c886d0f4222f44588183031608a428391948147006c12f8899009600140718551032a137426a810308be085c75980dd1d41021e002801b04be15443f189330a7205ec45c407d832a01f419080870bee0a0a043c01b04be001445b8003000e01f413280f50df6130c03c809110da0c8433388c10626148c04587a10436012c03a85d9163e22bc21b8019014a1a1c19b877b0e42196c24d845109c2028a03ec2630806012c00d825f000a22dc03c807501c6154400180071586149403e866711820c5407d86ab0d5e1c8c3c280e90bb2197c2fb854f01fe13743b886fd0fc624cc29c88b90c72021c10091dd098214b2074c195241e0a1a03ec01b04be001445b800700062b0c292804b00f201d42a8819506020cf419f8323063e05bc460886d092a) (ReplayFast.packedGroup 6 0x5403b87a50f561ec43d3879d0a3213140cb835d008a07dc0f48fee80ef006c0c5807713aa028411485af2352029a050c8f51216233c41688dd0cd614ac38740778142065c416807710f9061626e805108b2110421d843f084a006407b8003126a17dc0728005003615440ca80070a9a0bbc09d825705961f1452d830106820c7424a8423136612b4909856b221e005452181630bae010c3248575032e23d448588cf120620b443e87b1098a1414335851d030a10e2028c4dd08b200644a584dd0bee001400d855100060654003843f087611041b68031031201448e2842722ea4ec40b1810d067a0bbc0d180491326175c2f8847d0506118c09a810480931e7442880491111068e00d8c3d18d625ac609824d110901460c4800312961104018843b087e109400c801501ca001408f801b0a9a15d4247859502f60bf48fd86470466010c2f8830102e62874082832300a2065c47e890b119e20b443e87b1098219ac29180770a6e1a320cbc23f0b5e1d543478711014e1e943d583e30f4d0626001894b088200c421d843f000e15340358189091e165417d880a83130064001800708761104035836d087e001400d819503de049c0c186490c8a0cf41788143029217c40b880f518aa48540328623047a1424319887c830707bc086894c82fb05940b8891b17f505ee21d843f0036153424785cf273105e6446888510d221440e789b082ef250c210415f9282052a096c341068e0b2a052c99b06820b2a046c01b05d60b2a025cdc11ff609347a84019963e0062022c3df06ba1c3200cc71d003100ae00d866680330064220804500560c74096402b80560064220838308b2108401581950bee012c00c8239039a02340018176808b06542fb804b003208e40e68441011a00ac001845902be17d41438045014a05de3a8816f832a17d414381f1000613542fc836f04ba05da052c239032a060456c820b014901160af8019088206542fb804b047207340158383000a0a1c022816e82ef0b242338adb11e2228c2ed88f882df0cac0ba842082bf00642208459003617d4331412d803630dc33240198bee012c015801b0aa2000c0ca802f22ba0d042c381550bee012c001802f22ba0d0400d8347059606542c3823b042a282c163808d005619940968151003104b6001802f000e057c0168039025a000c017802d0586090416b816f0c6a073c7d28ff51ffa244472c416f91a6232c467859d0ef9057e161886b11361f3c44c88ad0f3e22a421b8297060a0b5c2ce91308033000c0178883110e1f2c3ce801900590236046804b0056006c00180070a9a17dc2b2816f08761104017915d14160d1c2ca806d0c9204345e780cf1725023601585510096006c0ca8015058e17dc2b2816f22ba282c21d844106820d1c2c3808d02ab199c2f7408d803615342ca86490006001c036810d02c6049c3118c8a8097023402581550056057c2fb816f0a9e0c7c24a415f809606540aa815f000902360258079032a0554002808d22fe057e0ba81f8811b05540ca804b050e006c27d85f50ee1012e01581550096022c0f8808d088201d400180330706065461b815f01c605bc00e833105c60bb406b8e78803b211c3ed801d119505be2a8879682bf07c40ca8b8f17122a040ca8b891716001408f802d173220ec43588a5102e124414c81fd26ea1442025c155000600cc015840300361544003869d0ad6057c04981f103ee27540258b8d17162e6c2f784df172a0aec3068b9882bf10fc002801b0aa205d433384590bde17e4016825d162105562b5843f0056439208cc5510bde1cac0f8402ba7822bb42d6802a821b15342ca84f12725041e63580cf184100ae1ce802b0006001400d8195000e133c22c843b088200bc8cd832d00da17dc8af8341068e0604073c2cb257d038621687bd10ee038443440a5800a001c0a1832b014900e643787c700321e62015c195058a4f0401585f70006150c2208119005d00ae01c85f7005607dc03a8003000a006c003854d099e179422c8107087e10ec22081750ad6457c50585f1068e165403682590c8e0b2c4b683030f3a278c44a84f1110a225c4288607044100e601c93c081c72a6c3e7402d832a2bac0168bb0814b056c1a840398a86105c25c402d832a2bac5678b88805700b4437802b007204543e3839d044617dc00d819522be0d041a3823905961e644368019154a2ec203cc0dd062e153a01cc02d10de01d4002811f0006005403c87510f8e20442648039073a21aa01cc30d01ce00e439940798006134422c844100f100ae01584830806000c40981b3049e120c201802b102629cc016886f022a1f1c285801d099206241488075000a006c00380930f3205d421b8225014a1a2c3478697021a09a41378bd717762a0c19d82d505660b2c436402d8056120c201802d102606cc0e5402d811a06540718115058e1a745d880cf171100ae01680e3005600b402581550a9a1d340468195022a2ecc163869c82ab137c7d284030036065427d81231f663f5c8a78fcc8247127c37e404b81220014025917e805b00ac437802d073a21ac08a87c70246133c37e4123832a39345d980e7003220440458798805b00ac7d2801b032a00b426881230dfa21b49aa8fb2805b00ac00181950ea2256424a81070fba00b47d980cf1c9900b6265801b0006)) (q (ReplayFast.packedGroup 6 0x1e600c838500f237b4064905680f300640d2825304d64de2038c1951f7203246d5405f80320e1400e8003032a001c02f8b0b0b4e1124286844d088a06cc4f2869f0b6201c434d806104a63f52038c1ef000e00642a683c9070a34ec10e825280c307bc34d85a3172e213a02fce0f019241f2025c01d0172000c0e48a2a808b0ffc10e884e803b4efc00e4033805a006418c842905a500760228019000a000c0ca854d0bee04dc025801d0aca00b40e6856903e600cc4ac899b08b2164c26784d50bf231e42fa894302ee28dc2008311021a264c12d90e880674f0400e85690066006400e856500960fd409b831d06360c5c58580ff03e211642fc8ea88067012c0168003032a17dc00e81cd005e02fc00c85650a9a0fd402280050036001c165861905de164c038803302820f3462b815680670064002801b0aa2065400380ff028a01e40a781f10bde2c2c7558ead1cc6394473a8625197500b600d812c803b012c09b80450032001c0518459099e13540168033013217d400e4033805a000c019800500360c6452d808d0276029a016c0030066001400d8133028225dc053401d88b2133c02585f70622040c26a81770006028c0198019070206545ea81f1005a1a7400e80e301820cc41178a8102a21272025c13700c2022422c8005000e052c0a480190036154400184d9099e1354017803308c60dbc02f85f90bea159439d846f009605ba044c459000a001c030814b029204dc0228551099e118c04485f72776000c26c84d506de00641c084cf003615440ca85d70bea1cec14389b9015604fc49c81a5014a0e241ee904a81570654143800306de00641c0888d0f96096c9c4810908cd02262678005000e052c2fb80aa80c317dc9e0806108b203ac0028061026a000c22c84d509b204dc022816d13b602240dd846f005e1a7405d416d826e0184002813508b2000c26a84d90032006c0b680330bf217d42b2825d0e760a940b7cb0b1c1905b6022813727820184002813508b2001c00c854d003613540bb84fb0792000c26c836f0bee05b42b2915d141608e42c98b3a82db135426c816d014f15440ca85d7054a02ec0538dad036e36620b6c5f904b902ee2a885d7054a2e02030d3c101fe17dc030854f03e204dc00d845909b213540bb80bb0cca05ba030c005003201840618327278203fc22c84d909aa05dc0b74061a78203fc09b801b00c20c8c22c81f109aa05dc33180bb8006136426a836f003617cc1568eb11cca0aec73b4061a78200641c28195041e0d0419e8007000a050c09b85f7008a00642a881950a9a0cac0b680b1238e02fc03082570b2e02ec2db8b0b0cc2175c3d180ff0be20a1a0b6c13702da310c68f416d800a05b427a845909b2133c07f816e82db0cac00c834106020114002811f0036000c0ca800702f2342c6a88d371a7e0aec08b8405158623040b686af0f0a197c2ec80d7050e351407f845702ed05e600c80450036000c58585650ac600cc93a869d16d22d845b18407022d04c600c8ce90262338c670840710e504de62b8003026e15742af8d8d01460dba09bc5c7008a097462b813711ee172444641378b8e315c0bb825d08da11ac33a813702ef15449e0845e826f116400c800309b2133c1c0836f27124212070c0d7134d017e17c805f0ee5012e12e817901c2012a06fc5612095029e12e8019070a20e4556813e814b00640ca81a52712291c21591711629028615d862e80ef032465240518ac23492024d16b1a5900b600c8381005a06945c7404598860bdc00c8005003615440018195000e15343238645067a0d1c17e82f105f6052422c84d9099e137426a845f06de0a9427d83c9253a162411a85f50cca08345858179097e383200cc00500322c7c022804908b2133c1c18176809301dc58f80450006012402882f70bee006c0ca854d087e10ec22080a10b2a00bc09386450c92173c1a382a5039a1a7459f4077963e011400180510036162c17d864700ee1164220802f01bd01de00c8195099e17cc2fe4051963e01142fb801900a202942478076814b2c7c02285f7003207bc03b80a18092000c003843b14210146050848f00a1028658f80450bee006403bc459099e02ac07f405180922c7c02285f70032100c002801b0006065421f843b088245d40178127021a4bbc4b58c5d189a0b740be915d01fe03f41a085e914fd0126024805080d72d3c5ec83d517c9012658f8045000601242678459088200bc21f863080a32c7c02280030092133c22c8441005e10ec21f800702c6037c0364049963e01142fb8019000a001c2a680ff020604d436a804926a630da024cb1f008a006400289430706108a022c4dd0032001400d8003000e153402880f708b210fc21d8441008a01ac0a18049091e165417880a48093001c00c805101ee001402281450286137422c843b0882273427181270006001c22c843b088201ac21f89350305011626e805108b2110421d843f003203dc00285510006001c2a68185029601140ad82f905fa0bd408681370b2a175c0d189930091011626e8459088210ec2fb8003000e01140b1806d0afe0472022c5f704ae137422c843b087e15342ca804505d207aa022c54d09ba014422c843f087616540ec817b0aea001400c80f7000e06140a584df0882109407c8003126a17dc2018043023a) (q (ReplayFast.packedGroup 6 0x1134222850d0b620f2434f842722ea011434d821c804f00640f9801d0752005c2a1801b0a9a15ac0d9808d088e009c03280b50cc601a498f8049023202cc109869b00e1023600e83a9003207cc0fb80170a86006c001802f008a2c2c34d82e10cc6199c03485f1067a4d7c0b49388808b00640fb81b9002e00ac0588bd500f60114381407b803222cc03d87a0808b033c0dc402b8372005c06782128053005c0678b94802f001c00c854d003a011422283c9000a11348f9802900061124017836d032a083c00b802b0d3a02342d885b50eba1212046c69b049100ae00b8019000a0074022844d23e6001c2a68445079211241c08195041e12040158029000600bc11d915d053a0a8c06e810b02c2090458488b2802f01142b28019000a0074022844d23e6065410780070a9a11141e480290006112401783810d3a2d945f08be7002e10243d44079802e1e4a022c02900560114032c0070032153400e84470792112c0ca856b036608e42fb81cd015e02d41078b0b009202cc03280711a9233a428a8d3e80e3006c0ca820f00ca01e408682f7238a19142e782a500e236fc3c58d9680f306547ca8fe70f1640c2024c01d088e15341724045805600a400e84250032001400d8195000e153416191f3041e2c2c022812508860e641d083a90792120402480b70162005c0b987a90f261e643da87890f62095410c852706260a643a591310ef60b5432e82cb05621e8200bc019002e21cc41b8af917c210245f340178032065403d87d71086005c5da81ff177d012601480450ad20492022c019032a00148f9820f00562c2c014804500920654107801b000601e40178b65176a2f445df8bf10bee07fc15d81cd005a21b203cc01d0032001c2a6838708860e641d083a9079216545f08bdb16ca2f9c8a98bea80bf0074001833f0682458c8ae402b8036199c194802a8093065400c800523e6083c014801d161601246858ce900be2ff40ef85610c6a215c1d0821f109d017e674801d0006001c08084c6809300640ca800523e6083c5858045002a00a400e85430036000c003804900be19b42fb81cd068e00b403c810107d21924116903b202a407c204811680f30124153801b0a9a01e42c982f70c8e173c0b18071054a07fc6df4079832a083c032828d013a1e5202fc2a7003a0064003854d0792113c2ca8399045a156c8184049832a083c00e80050006153401c8799088602748ba859500c901160ca8019000a47cc1078029003a006c001854d008a1a74018844322ea16541ff80b102e6199c5858657051a02741538798808b00a400e8afb032a006400291f3041e01140b9802b04e501160ca820f0032006c3338b0b16ca2ed45d48bd1177e2fc415d81ff10da2a7c046886880631f0c3ca8017106900ae014801b030d00a600c8007005600740148447012a150c22280e5032a083c05880310d860f9c0f783ff10b6203442785fb10c500c600e8029088e00ac00c8007012a065410780b10062150c336844500f100c600e80290886000c024844700620064003802b012a150c336800500360dbc28f83e507e607bc8fa84fb08ae2a84082825d02b202c409883ff139e2142014c049003a000c16c802b0092011400380190a9a0f2400e819500be4ccc014839b041e02c403cc13100f22c2c12540798056001400d80070cc6199c99d827d0296041425784fa80bf006400e847b089d011600380190a9a0f2400e800500060654224850d089a0db404a85b1041e109c058917500890126015801d0a860064002801b000e153403c805f088a0f2402484af09f6029a024c0070032153400e84450792029422684490a86466400380190a9a0f2404a800306da0e04241801b032a083c2408663016204c40248007003215341e48381032a083c240800306da042c04488730f820cbc1358d30811300641c0819502ce02241248099043d029600d92b5003a150c0028007014d017e015801d000a001c05580a507ca0fcc02f91f4814b0654052820f0056006400e80ab088e02c42a1866d0886001400380b90296017c36186a103de0ffc42788570f2a218c14a8089094a087a05cc195005a443c2b540ab805600742a18019000a001c2a683c900be029e0a580dd0239017e0ca80a5041e01e4241802b0032006c2a8800309f645ec22b84af090220c43318b0b00be02c4098804999f22d9469b80491a9d017e00e844b0bee017a052c02b003a0064002912b23e60b4c01980ad067a4cf204cc4070712231a044c2e11a6d01e6015801d0a860d0a02fc2ff0ad500ae00e85430056017c1a5811c80bf03dc002817301ea006c2a88155000a05cc0b88195041600ac887801901ee0e1407a801d00361cec02f807919fa33e467f8cf30c9e2c2c4778449085d01e6002817101ea03dc0158195221e05cc105801b0e76017c03c807080bf017c03c808901324de40ff82a704d62efc0db883a81332204593886a81132fbc81c897f1f3d01e600c8385003a001c2a68b0b02161a6c2248445110221cc43c82530792102c2ed90b680bf00641c2801d000e153402f8b0b0216112422283c9090209ac69d8d0f0402094a02fcb651a9e33a468e81b704d620ea015c01901ee0e14002817301ea05c400e8551032a044401585ef0096082c1a8805f01e60ea4585807100f234dc68e826b0349) (ReplayFast.packedGroup 6 0xe00187528247000c8c24121800616a208cc0030241045e00191e2821f000c087411580062f12086c003031d020e00180828217000c8a0410980061da2083c00321e1041600190fe8203000c8f440ff800644fa07dc003246103de001913881eb000c8ce40f3800645e2075c00323d5038e001916881bb000c88c40c18006455a05fc0032245002e001800a8177080420380b6809300c400180bb124a012400189250d463aea018c0311e0d02ee2f8803281731b1c05bc73f246502d60658d6e81370d4c2af855b1db200bc76a403380663b340648d6e80c3157c76c403380663c040648d82806700cc025c0cb01ae35ca019c08d009600cc04d8061015502c60648d8080c3029c00c8477246a02cc1c38061173e03245b64061836e02c405a8a7501921adc6b88d7f0d92018205acefd1dea3b7c20386ef275902ce280930281633c0c0648d848137026c055c55f1b02032477f409b8136029e77c80a5819235ea04dc39508ee1c7c31593ab06d1023e2038fa8811b3ae40648d6c80e3156c797404b8066012c038808d011d02662af8fe8811f156c0658d7c811b0d4c017855f152901c6038808d0ab63c82046c353011300bc03cc55f1e4901c600c807100f1021e26f807b8906442203cc003124a157c2ad8f171e5a3cac7748477080e080491a8ba1131606dc241881280eb1cb42a3407180061634492855b1afa0314714400980060022025cec90032012c36e8ec08097000c4928042806700cc942803300960064783806d1e0a3b3c7878f111de609ac770805f1e1501b6779806b8b1a033c71040698c9e1c6a019c561006501861008af680671b7424c804b0065017e100806080af017c70c4033806600642b0805680cb12b400e40579d823b2c75b8ec50402015c02f8e190b1a3af4030c1a9080e475435b405f819e3ae202bc26b1d71006e00d83828087010c75b40539d6a1584767404b808a24c436e40498ac20fe2023c55f1e19011600180451d763c1c49283f8808b15840018ec1124a1b9a021c28b1d8500e6795828b1dd500ce2b08eb480631584760402f8006482a016c40d040a204a015c003234d009e00185c106b209fc98780270bdd00a60018554804f140430e85548033006477b401d8b7a49da00dc123070100660648d78802f43cc203875a801b000c1ab92ec800f09fc98d4005801a000e014801d000a110c0018447005e005c2a186d0800b006c00380190a9a0f240028029004e005c00e819507521a7c22780b5015e01240598107041e213c4b888708037001c00c854d079200140148027002e00740018449089a14342d8806506da109c438806d109e25c40834005804e0074021801b000a11342d8806503de098200dc029003a012c00c8007088e006c04b84290129006e0ca820f005200741d48003088e00bc222804b0086009c00b85430032006c43e802d06020cf40f5884f027a21a416f8031161600ac331931f016217c432681da8063009c3cc818b047e00a400a801d084a00647a9913101620a3c02b886a805b006400e8445088e009c3cc887d0052005400b801b0302199c0588b0b1ea5001601680430052009c00e81950a9a00c4438908f000a02bc107400580864d3c0f78019000a006c0038127238a237c0198095026604d445888db0c12253a019d34f004e21c400b801913b6014c1ff402d808600a40138017003a006400d8195000e15341e783c9006601240f7844f0b22423c1cd82fb012e12040f58341005a161c0c0866710da21ac0588b0b0e0609a467c4033879e00c400380190a9a0f240218029002a0074002811f00361654019844f024e0e8c8e2895310ca216c3ca8863007201d404a8947026604d4343885510c21c942384039804e213c00380190a9a0f3c1e480170136276c02340338a9a0f3c2ca8031000e00641e48029004e00740018195089602bc1b68953041e213a018c0430052005c00e80050036001c2ba81ef021a19248e282f1067a049c0a180af030100a600e8019000a006c0018195000e1534022803900be15ac7ee844b08860f24014820f0066275404a8175085226341a391750b2a1924086896d00d600c44a98c8b05ce023a014c0070032153400e803900be15ac22183c9089601140448027002e150c00d8837012e2be42408029161600ac3318069263e02c408c8b5480bf00e402282c70132009c43e80170032001408f801b000e017c3cc80970302199c40880b1161640d44404039808a0224013801d003200140018195000e15342d38449089a11142d885b500ca0db41e48873012e00e42408029279601c42429175109e06cc03083fe80e3000c003875c80cb00742268019000a0654003820f0b9605d404a402b802e0064003853f1615009e013801d000e07dc00c8097015e021c07d804500c9009e0fb8017003a006400d81950372009c02280710052022401582a7011a112c03c80b1036e2f547d28feb057601ea046c045002e006404680990162017c0c040998472089a046c01d0ad6113434e4079802e007400c80070a9a112c22180b10792060402f80788113007400c926e80e3009c022801903ee005c00d869b042601c4585872b0cc6199c19185e503e101c634d80270032007400180070a9a112422283c906da0222022c0170229009e00c801d000a000c003854d004e))))) (q (q (q (ReplayFast.packedGroup 6 0x6520b7c561007601c40b78177019232520bbc1bb00e200ec2b0817702de05e40648c0282f3170c27981df019e118c23086c50906132c00087291c4205e40bd8f0a837701c401d856102ee05bc2b88357185633340ef810b1e4e09ac3dc416f9df2170c279846308c21b1426580011de605bc39341798b8613cc96484630d8a029c7824177807615840388177014a02ec2e184f308c61b140538ee082ef00ec76f40a7894605e2038c35700e207ac5368b25165a13e420183ed014e05dc0f2806303763d247ab8f6f041a38da0f2c17706e601c40f58b2507d2108453641bb81a2179a0bbc0a7247e01c40f580a7164a0fb40bb81e51ed105de06b807103d6029c59686d8814f01c40f58b2507da29b420184f9165a0d5c10e80a700c615840bb81bb0ab63a0c10690a2814f2c941f68b2d06ae04042b0817701ae344c5e380a7208d087603881eb164a0fb45968a6d043a10640a0406381e6018c08a421d839e01c40f5835702022c941f68b2d03ca086c0f28487036e035c68a873520a9086e2b0900080e301c406b8212843333ac66f42178aba3e72109c0cb1b1501c60f5821300e108562ad9012842713e4109420d84020832109c03f23ea05c40e7c0d7019603446ad41658ae20d5c38c40718196035c0388571042607ac5368b2509f2010420183eb039e11a40b2818883d707ac02542138196035c0388215042607f408384f9008229b4201816583fe47d46e98165226e293a10ac0d71379084e06b81eb0f6d0836134848d14e5082e2af8cd283fb158468941918ac2331a038c0d703da06840388a6d164a10ec1f581fd03de38e410793590a9202f40688cb1183a39645c69379032107f659283eb04160522038c4fd03da07ac03881fd0002244a0fec57103fa0f2c105c9c126b107f62b8839708b2129c1c9837f077a0da451784d70f6507e60688e6a83db035c0f641f182ca47d20f6c561245907ae22881cc83cb270437541cf8b7e03da0e6c03b26d5060e2b081ce8077060c01d86c50306073406a80c70ac202fc6ed41db807615c43b886c30791073e2ad9098839b060c06a85610ae2056404292888397156c74141c98ac206ea0e0c40303ee204a0ddc55b208d06e62b09044834f15840cb41a58ac2156c85341838306035401f86c50259068e2ad90de833f156c6de41978abe42720cac55b204d060e0c1818f81a6031c64d41898ab6346a0c1c1830312063c06980c71815063e0be80d3018e2dcc06380d30d3e0fac0c5c55b1b9906262b0818781a606160638dc48307034c0c0c0c71b6505be1f2816e82fb06dc3c5417b881a4784889417980021ca20bbc55b200d05ce2ad8dfe82df1e8c989416d881a081452241698abe402a0b3c0d3016b035405a41638ac2157c697416183fe2cda0acc01107da4b04369837106d905562af855b218505462ad8c7e829f4d2448e41418ac205020a4c55b20a905062ad9086827f156c6a1413d8ab642ea09dc0d3018e03346ad41378ac2422209ac55f218d04ce2b0855f211504b606980b4824b157c83740eb8ab641aa05ac0c71b9502ae8358bcd014f06dc39a40998ac2426a043c98b010e14ba044c4e7080e08041dd81e9024a1c02030c201080e0182038c0cb1aed018687988130de20664899405784d6051a01cc30d0d6100ce007800a806300cc05d80330dae00e402b80311df204cc3ea4039806200e402b85bf001204b202bc057006700e4019802700c201b606b80a480c3012c77c4039807202ac04640398096029c01880390265010e1d08f828073012c01883530032018403680391d823b9c793828b01123c8201cc5c3001200e405a80428073170c0048039008704d404c80428073170c004835314ba11dc075898b0a5e002c25184df0c2e004422c934b0bae25941d0824704ae0da41a383cf23e215ac0d9803900e23b2201cc0430072067c20383b2826b026476440b5931601e626784b880db018401880191e323c5477185c300120a2c78b4061806200cc00c806100da0064019803100f202d205dc0cf024e354a05ac5c3038203dc315807504ee11dc155407980c21634036cee71e4e0a2c790406180c200249a285c300f101867648ec10b8600240214045840e48ea018c045126200c2022c6dd006300c40228ef3008f03246ba4045808a15840198057004f12bc0134045811a01840368045011a006405a8f051e1e3c4412f86991de63c2c327840700a6137c0238f0f1e223c2c32784e51aea198c12685d314bd01b6046806100da02d62b0808c813716f401540618ac23c1a029c707077500ce01980b500a600cc04d8eb51da604cc03040538066014a04dc0331d6a158404d8ece80d7156c77d4033809600ca024c40701764452019c0490066006403581351e523be47918ee70402033c57b8e270d8e203c05d8f14826b023403580ab026702cc1d08f83131504c62af8eec80d700642df800900d604b62f88098824f03140648e1e80d716fc0048ec11d6e3b1476183a704023af405d84070d8e1c048b083b7222630941e7924300220db437a8746809301240359284824b43d40cc93ac80d71b84024c049024a3c1c00c8ee11e16080434c8ef303ae1b1c05d806b1e09049602485611d823adc00c8ecb1d8a08040928ebd080e02dc3638af71d7104962c680568093012494286e10091) (ReplayFast.packedGroup 6 0x1b8c1dd401b8bda006a0f5c0d3208105de2b093dc82d3156c2b090a282cb15840b441618ac24122095c011122500ae2dd802a81ff00ec030c0d5006100e62ad8d64805b00ec030802d0072035c064812b0062157c65184f70a5e329a016c061007200ec09580310c06058407f824501ae0dcc064855b1bea4a3c239802d1bee108c0f881ea81ff05840308353007200ec095803101ae03240b28dc30b7e03fc0cf416584d636ec92484830bc636fa0b0c061007204ac0b2803b01ae058403a8223019e03247028107101e05da111c3950c0609ac06780c91bea467c0a3416181ae0d4c0b080c91be216fc07f822282c307fc301826b25fe033c35d86b722161b242ad80c9047e074c0a3912503b2102c2af82af1bde05848604225a022405c23b928e82cb00e406b80cf01920892030c039007604ac018824d047a0594125856101ae34a4924848300c234b2126c039007604ac301823d0482092c122c1ff0812035c067814704ce091488f91210c3e246a125c0390ac2035c124c0cf019208d2123cd5f095e37c2120c56101923762016cdf506b2492408084831bf22de40db802c847f37dc3858df4847b00e411dc561047303246da42378cfa19a211acdd71bb616346ae42259b6e36ec2c68d5883bb15846da41b38ada451497b83cf0b4e472a0b0d35124d24512085c1df03d103c60cb80ea8157156c11a40398216089401d812b006202ac1b993270312180c9bc8197036607740b081e10ebe1b1c91181e907ae43f488b9151010203c401c41dd8c0641ac83a9249090607748a841b39ff23fdc7fa85c32492016424181b7240a2eec1e783d30d3e3fba0cbc55b0965052620890528157042c0c482250216065c0a481b3039201d485c80aa83673fd47fb80750ab23fba0cbc197046e06cc2d3823b047a203c85c8239036e156c5e7423d8be2037a11dcff91fee159c1e783d307b23fbc9298c52836711a42f880df101e4d1c0d982398e6a03447394237a0aa415c2bb8ff0846b157c83b419788d2065c114c0cb1ba5065e14584b28217089401d812b021600c206fc55f01bd042e0cb8d1d0452108c68a9327021608dc68c9249090608d2085c56d021634740d0820f1a02080443a42379a3a3484245823580c23402114c56d06aa1c640edc55f1a3d065e2b681a104520dcc2048423046a065c085870b046e41b20cbc19720da13dc21a8232832f15b410281db0472065c83885c32492120c3178579002d065e0cb86c70e0248dc11081d9079e450c0cc85a70b45076e26f84f7261a076c83842399fea13dc21a92fa846b10242b681a1046a042c1078916846f08141078874846b102411a81ff046e41f4325848b0de2204c364819903a508de06580610916374a019c353006508d697d8ffd09162c0426f8434845315b41148235046e0d543858719024908de82984f7086a3ec211ac56d0b7e00ac38590528467157c83d4229845208be06587cc845b169c9b142298ada16ec0158410844f156c2af9032844b00ec0958031044e13dc92484831fe6345c30181ff044a05ec8288d170aea418c99381dd06f90896385858d0caa41847379067044a4bd2113c03b02f305e482f41dd8de21a0c3648741081a463c91b936300fe169418481dd230e1b6c1604225a1ee0582111c55b1bd5088620583b6825704ac0c741f1801e170c28f8b33106107362af85612125059e167845e8257034c0b381f1039a031c2e1812b036e373c02cd2af005a1aec241910b00b2118a095c12b018e2dca10ec55f1b81073601d81cc83e3034c0b381f1025e01d406680c7041b15846ae40758e160e9c03a847708e60aac22c85b5249618aa0f9c4ab24c2117c2a1841f252107c60b3858d025d07ae2b6845907420fc42d8844f161a16520f2c55f1d0d04ae069812a83b7065c380412b825600ec0e68409025206020e6c0c71b9106ee2b08e7e825704ac85c812f818e371a095c0c70076059c095812f0b1a07cc2018129019a3562097c5611bad04ae2b090830b1a033473f412983fe04bc88b8081025204ac890412f8d8e1c040979124832f081420490fd21ea1cfc8a892e1222106562b0908c82f7156c83041798196372205bc40d040a02da0b7c55b02dd05de2ad8e9a82df157c870412f825e0eea0b2c5611a4d05662b09002827f157c69c41078b7e0022052c55f20c901c62af90a480770424052813f03b600ec0388107074a4c1209fc03b00e202942b88159020f3dac0e68ec1165a2482052c0710076029409f8357039a3b0427c8117019e38f2052c071007607347608a6d0806010427c813f014a33940ff81071f2209ac0f891e6827f00ec0388f5c814b00ec0388f4c807701c401d80a509f22c9459683ed14da18840c140a58ac200ec27c8a6d164a188409f816500e20d5c08b855b019e1a2201dc13f267200ec03880a502cb04fc01f807102ca29b459284f90c4241b47fa8561208a249c1f686ad225206dc0868bcc82cb04fc99c803b00e23be209fc13f010a01c401d813f02ca2c9459683ed030505962b0857102b23c1a09fc0710ac205bc5368b2509f218840b28d2907d604fa0b2c0710ac205bc27c8a6d164a18840b28c7707d61aca0b2c0710ac205bc0bb84f914da2c94310804106ae05941f5817d0ab600cc5f4416582ca065a0bbc4f914da2c94310900507d6)) (q (ReplayFast.packedGroup 6 0x3902039c4f50212152c38a935300e5026e04d81f3019e163465541f381360b4c04d80e50565026e03284cd000206ec06781f30d8a0b5404d822b0b1a3912115c20504d6469435b86b90e821d1411542d585aa163471842d58b1a38dc0f285590b7a38fc2b792aa83e7033c00e81f31c75026e7ba85590aba3e6c04d8fa08377033c0dd858d0ac2156c0f2809b1d0501ce039845c821338ac27a92ab08c20efc25e838080cb019408482a3a09215847b0410980ca05fc0848161858e3372084c06502c205fc08482d51ece3cdc16c8e350106133475c8f6505463d1a16cc205019a3ae427a86551eca193c2f0821905af120c2de846285ab0194163817e859b15bc01442c78432072404dc56f01350a8e16385aa842f034c765416182fe042403281611eae15647af856f255616f4965416182c2133404181fd042e1eb44de85611cd61a64166904c842f03942b082a280cb033c10b82d500ca32aa16ac217019e0b4e2b08cb300cb01940b14217819e0b541698f6f1c82019410b42d385aa033c0bf810906aa1334041800b05ae034c9b88e1905a63b2216bce471eea01948d142d582fe0b54041856124f10b56067817f0212133404182d50ac21a6416b80d31e1d0b5e0698e211dc20b36166917a85ab15840698f1085a745ec15d82cd88063f820ddc01d059a12b40dd42cda4ee16f40e64109821205fa164c0cf1eb505fe2c6801d05920074067817e859339fc2b08e3a858f100c8bd42c59b32155c6ca42c3a1f22bda160c67324110af60678f64856f03146c541a5834a1742159c561019e32ca158c0cf1c890ab60ed8cdc8557031c01841e5855615840f242ab9c86157471b421981be280a0b1c163043109a6134921e80e319dc15580711ed90aae2ae85611f2d0aa61018680854f3bec0668e72854b04ec6b942a39cd60334779429f9cee03146e8428d851a396214ec559209908d615d85fe80eb03246d1401d803a0a7411a84cd00ea15647f7828b20990a7611a870b0b1a39cc0628dcc846b01d42c6845106e6033c0648d550ac208d214cc4730e5109a639b8268852f0fac3bc429587ca0eb2093c0c7024d0a4e06a804a851313d43c0426786b2048a026c04d04cd0a1e1438e56803b00741d7828904d30e9c13442918ab642a2147c0130015072e2b081c9019e072a146c0c51b650a261448f470b1a033c7194289875e07cc2b08fef019e396a143c0c51b610a062b08fc284fb080c367426d8ab23e6a124cf6f1fc23dca00ec01d075e07ce256935d083e45ea040c0d30061007600e808101d903be2058fe081db033c0648d548103007426683af04d20922026c0cf0192355a00ec04d095a020490f801d1405020602684ad243e007406f404d809a337471a8f67099a3d947b0840b0406473c3a387430d0a1d1404080ed01de18a2026c3af009a04ec018404d875e09b402685c10be20e9c0f942778f9249fc91b404d849a03d41d7855f009a347c31584770e5a107a026c27704fa080c20586cf239e137c3a4852f0ce60134637427d9cf203146e942779cf603146ea427384061f2493f804c84df39ac0628dc484db13341d7816104d318ac98c841f087e1dfc15542679c9203146d04265882e4902130cc63020a2f1a12dc4f7022d094e01e8032848b11dc91a41bd819205ca07fc0d7034d03a62ad895a812b48b4822402d81fe0914924848309ee0d64016803d007603a404a8075006614bc1208253037a09840648265036e096c0678d6684cb2dac5bf82690445098613080c51d1909860678d5e837b00ec07f82532492120c0de826104ca06dc12d80c51ce909960628b8c84c32dcc6e781b704b708042038812837b06f412bc0c51cd9094e0528239819208e2120c0bf022d08e62af8dfa812b03fc1229249090613dc1ac802d04720904129856101922dd40db80cf012a3572129c4f706b2041408b82498ac203240678d5c848308e412284510ac2092211cc0e9005a03fc1229249090613dc1ac8253047208f42b08bc7036e02541204239807603fc11c81bd0ac241042c68240837b371c0de870b1ba60a2c6e6425389ee0d640828117049b08f42b08241818a39aa11ec5611b8908e612087be844b15840678e7e838339bc0bfc0c51b9103a607f82452492120c27b8359005a00f401d822502fe00cc297823d25f62f040db8095038203a406484071b7d07062af8e6482ff089407f82452492120c27b8359005a26f41268bbd036e02540bf82690d7a08e204ac03d02e203cc08a811700b6024c0e08094849b00b407f824506b213dc4de8105022e08fe06780c91ab1089607f824508a208fc03a855f044908fe2b0823e848b091401680ff007a061c019824d04a6095c0db80c9017e096660885131c01095e0648b7a84ab03246fa4253849a0914127c0c91b75093606b8245805a03fc01e8187006607b41228bcd036e41b428980bf18d1092e0628e70848b00b407f803d0066032c5b980bf036e302c2898dce83db3fd40658db2830f07b40c381ed037108fe80083550abe156c805802f200d088e203820114e5061e2b08c3081ff00ec018802d030e03fc03a822301a6031c6e48dcf017e101c60587cd060e14bc4c58dcd09be120c1ec83b4847b157c2ad9021060e4072111c0d3025d03fe07f803b025b04b401841878ac200ec0c3803083e3) (q (ReplayFast.packedGroup 6 0x40c0678cdc834b39140818caa819b020c0d281e5019a38d20f2c0cf01a638620d2c2fd2672088c13680b905fa020c111804903ca0ac42e0804905fa088c04181e506b200a42b781a50be201c20f2c2890a9616f40f2428986b200a42b7828883cb1cf420186f303c90a2606785e684db0d642ae85591f420a247cd425b85760bfa005c03f0015020e0418f5b01060a62102c35904b5020e111808305fa08140464217895e0ad494a8530840b13d416480410d8a0b8408c81031b3603247b2410382060bfa08cccdd0192325a081c2bb0171020e041800505fa02140464025804a040a05cc3590ab20b34963408586b213d408b408381060a647ad405b82e200dc8f7811505de016c16583190125020e11182fd0092020c1478119010a081414d80b9174e3ae466e8f3707120de44e340b981a63ad465f8201081a02e48c74085810a13d42f582c904da1b6208cc119011908161028f6700763cda102c2170076034c75a4119851e010427a86c5059204647b28f6719ba3cdc10282d7060104660648d9d0576325c5b7840d231e486c08c428f85da0d6401f828e8107020c16d85eb09ea023216dc6d905ee021416d826d84da0c0e15d80c91b360bfc64b408381060232180c30105760862180c16305ff10347f042db85b60bb6031808d96520232031c35909ea018a170c2c51ecd0b6e0099314859b3d7c144c5bd0599088e024926c80c7018c14491af09461dc2109c2a1263506fe5368091028d03f613f82b51fca03f429a802522ee05c410840fd84fe3f9401280fc828f010427c91f4827342fc0df4119980a325c04e91808107004c04140db888e48648f940d989be0b22024c0491ec20bb4024c049028e3d1a024c1190446051c6c582ff028e04647ad82130092000c66e861304ba0dcc9938423040601541078a531b1600cc06d89cb01b204e4164c4af261d012608c804904472ca401840498592084c0a38d8b05c23cdc06c85c10092137c0628463095e38d206cc1471e6e08041098d8b010e0974203811906e63d941118e3505b6108c1078a5301b22f0c4ce42db817e0b6a170cba71b160b847b282f705ff031471a42f784fe12bc98042e19b16031471a80f518660b8416d8cdc85c3101c101809d00fe1a0c34286f10e8e1f241be925d1ecd0b6e20381ef09be13dc1dd91091ece1c04241864f0eb21dac13185dc8593051c08c8f5a84e31bdc38491908427051c1098f5c8447125c138822284870afc0294213828e084a0bfc20323a5051e17080ed0232020408c82fb05920b6c0728373010e0bdc211820f04ba047c20380c9192e361c1018a53048605fc0a342f785b602fc06481ef1b0e137c27b8a0116610b6e16d808100aa03d420380c916de325c6028203013a01fc34191170de21b1c8798af7090649246ce42db85b60202174cbad05cb0aec327805285b705c405f8407019207bc26f84f72212367424182bb00a614c43278d9a8593046414cc0c91b2107be1a9811683c716ec2b6890e82a7035c7a6411982323d840a98f9503c6046416d415385f6054c164411982320fac0f78f4705320bdc45d815c853300fc1a78cdc83df046417d81e382ba00061f588bb25ce000414c415d85aa0fac14b819308b22ccc0a6c3a506d104660a6811905f6054e16f82e4829b046450481190aae496a08ec11d02e20d2436f80fc8233054c0a68011023105366c58f5f1e8e07bc61981e30aae3d8c98e8f6705d2180c6198d8b1e8e0b7c12f829b1d7205740a689c285fb0bec17bc2131eb9054e0a982f705ca054c16f82fb8192035c6c942f79b160bdc16f82e882a7054c17ccf6105db03246cb415382a63cdc0648d8682a700ec1768153058b03246ce415385da0b9417182ed05760b141f5856f040200ec02092c52536249c14b840309be064c30684590bea054a162c0c905890bb67b18d8b0aae3d7c17682f7818e3ae2176c3eb0ade362c96282e981963d72173c04100650b9606480d31ad90b8e7a382e18192362216fc4f50a5d0b7610081a885b7365c0658f8c80d3125c0344205881a08148e942d9881a4d8a16ac3eb14ba1dfc94d42d3a50647ca151d1fd05450b3e2b7803f0ee21a841e442c98aae3e72151c771078d0a0e27d91ee84b3035c071424f819236a2071c01b0b0206ec151801b0592093c14180c901c60b3c16981b704b10b4e00d8b7a859f032400d8da881c7004407142c9849e006c141855f059204ac3158395080603240708c11268a17c41678e071c0a0aec7f08e00859f006c7018ca3268a099470386bf05760da41e7834c8593156c00d80c91bfd0a0e2b08282849f006c12741f3a1720a8c0f9922d0ac2084a0f9c01b03e64112163c1df07aa07d2151d0b905450b0e24181108547035c151801b019215846c942b3819e3a02151c0d70507006c6184269936e17a498d422ba74e0e120f9c5611eb906160c28ef283770ebc040417f84020b0a088c171007a03cc4a1876b0222007c141831f012505862808171059d022e2b1859880df022c0374109a49228e4947401d8ade1d3200dc01b0039026e27b843480e70b2471d401d84d20072032c41324dd007600e809b00ca058468b406580ca026c084858d1c69019604d82a301360194000817f0d8a04247b382d91e6e01cc066c0cd1d7104260bf82c70137026c0dd80cf0b1a) (ReplayFast.packedGroup 6 0x92a048c021075e001c02980e31eba02640dc402180a60084064905e804305ac0038053003a4a3401081b50305014e1498007007a03040298023039d014e0658007012205ac06b8dcf1ba637246ea864f09ce03446ad8283055e014c2b084030c56371204cc007072a4a8401e80070702026427d828923e902661c0838304ca4a8401e81f302e24b5c0738a13068e10cc12192a50f460da2048c293000e008494684b1039d01be2b08290804310641158419070204449464007800e00846f480c920a5008600380cb1515001e010806f000e04b203fc407017101be0108061000f01bc003827f1ce203246b1406f82e200f401084fb00bb47bc11a814502b60922003c05d039e001c0d2405d8042032c06b8dd31b9e37540478dc880b7156c871402180b6017401081e50ac207ac782405b80ba0794010805b0ab637ac0638f1680bb008402e804905261584945405d8042016c02482930ab619fa02dc03f09fe249a011c0fd03490086010802300b63df42ad90c1001a04d202dc02325ca09ec010805d0ade016c03f81cf1e810176024802102d20a3c011c021262a008c7be855b218215bc3a785c500ba04da011c021262a0124011856f0e9e171402e806f07de024404c856101a23a12048c76315ce09e4081406fa62a01fc048801280bb15bc1f5829726920532011c0490042008c950816880474c5402e801326224c6c104802304260a12011c38d038e00fc98a817100fe052c1e191f3004602bc398405d804201240d18253023a073a02dc03f06ae15bc94e83ef0bd600340f38597143e043c0ad806f028500861ab8021020a016c0d2816b2542157c2b081cf0306003484e405b80b60084950816b00ba15842be8dd680bb4a840b5856103964a7420181cf1d02427c85086f32089016e01092a1262a2b9c13c827506ae016c05680e508b201741de81030bf201c2081c1e70b2e16543a785b3153a171202ec03f23e601741e440ad878644ac8f98207035602b496f80a30ad501fe08193148043008408d807f01230244167931104124c6c10982a88123071c98d829926220824086803f0536024407383450ee20aa62fa8284853710041e442998a860ea405789e9006901fe08d931500260a5c2fa807e852f1dc401f935907910a3e2fa828f08b217c41d092cc851f17d49ac411b8ade00840b5811b0ab61a92144c1750122289a08dc1cf00434c540108103823a00fc98881c7020647cc1e4801f0236250a081c771264a0eac081411d80424c5400981a515ce09d408e8415121e310c2e24021807e05c40a593150786284c89591f3040e008c08e80af00424b7c2b5411d8212150c08e427f818a033c6e5426d85e218da0a5c14b028a0bbc124ca0f0595090e0a5916d028908d60b8803d23ca47ba111c4cf261106d61c881b483cb01249128f78834b05c413f853114264ac20b5c04905fa006c09ccd8f01923d62094c5571ef504660718f80822b0e44315851b08b1044e37c926306c9044601e817126663e0a084c2d32255040e089803481cb0fa4374400b86b2002a06cc2d5010b4a6c14b8193084101fe48785f90b8901ce04d810880930be402482e280c7018c0424025895e09fc7f2802505ed015e2de8475137d0126076804905fa01cc08180e500ae01fc088804905fa01cc02b810301ca01fc04682030c06101c228811f2492120c3179109249a43cc00b830907a20362088c5590e16339a03fc603080e11447ab8cdf040601fc8fb84830c5e442492690f3002e0c2415c850701b31bc43588a6880ff0ebc26f84f70bfe0ae4018405780e6040c17e80490222101c06c840700ae0b2426f83bb0e021c24339873f222e03942ac82e10232080c29982a900fe0b6492786530ca205ac8c9918680af0694072840700ae0b2426f83bb0e0243f45308b59175e08d45d34057880e015c08c83030406045202bcced1ece3e8c7a2812900ad044602482fd00e6101c08180d90222069425782b51fca14c41928138834b0d6408c808d05c204041818c331eca462c8e487c881b33d5c7ba8cdf0576092406c85fe8223101c088811905ee080c1708303022b2e9c7b291d714c104467ab8f7519be0aec17b82488207040c076c0ed056e38d2081c2fd06b2040c0828111040a0232088c2fd00e6101c1d78111006204540dd8f67135a3cda08ac3af0062101c01380d31ece02e47b2411185fa0d640818105044601cc0248115022230cc1ea8219249a17c4161411186b204440d285c1095e4be44a184d70be22782088c105080e1764088848303ca3d1417284df022d079610092b8822b0bf41ac80f3020601cc20380fd0106137c1dd87010e7e04547b38f650d52473a08ac115034b03246cd408386b2020a08ac40705ca0b12081c22300e60bf40248103011a13dc924928f23de0b24665855914724cd45048f5e8207101c1d782e1020600c414d80b9031a13b4598870121fa29845d280271759040e20383590206045426f83bb22121c0424190fd21ea1dac530826305ba2e9208ac0f300b6004a081c2e1080e0bdc06684df07761c0487e8a6105d22e9a066c35923de045417782cb067e0d0413c831922be06ba05cc64f09da090a041d1ef022a0bbc19a82ca80e7020c039808304460bf4066808d008213d4362826d02061e3c2b785e7019e02e2081c1a5057a)))) (q (q (ReplayFast.packedGroup 6 0xc024801d09ea01aa00ec03f0b824c3c23083670f4610541e34003800e004c00580490046034c06780c9003a00c4001820c803b001c00980c9019e002c00e8048801700940058027004a03ea011c0490026001c06780c900460bdc10682f70192033c6b380870073157c6b44023800e004c06480cf00920bdc6b0801d80720066167854309aa47fa009c019000e006c00980231fe2416c00e828b0e164152011c013004601247fc89bd0026007400c83af000e021c1468db301c20aaa011c01900260074011804505160a72022c0070046004c00e80490e162662011c0070026006400e80490ab6008c01bc70b0155008e29783071316137c03d90748027007400c8013075e001c0408359020a006c924928f040a008a009c019075e007404080070036492494780fb0046038423b80128047132c25c401d80320ebc00e80070036008c7ac801b0abe156c2b0905920aa01e482040238046011400c83af000e012400e855f0ab6158401b83af00620634382876709da031c6e98db305a2476a022c049003a00640038045075e157c2ad8561006e15842af826f010e0a7a022c0070106137c024801d0032011400384df0092007400c83af0abe156c2b0808b0906442401b408b82e2001c00d834902ce150c2a5841b01fa4a84084404586b20054001931103ee158482482611fde101c0854037a0ea41ec03c904880470124003801d00320ebc2af855b0ac2420483c8079209d007600c801d011605ac00385610abe006c01180c91bad008e1d7801b00f203246f7401d8116008c00c816b075e001c2af8561006e101c00e8031008a01e4807936d2019011681f936d207900de81b80792011007601e816b0ac2157c0228019000e101c0618165201e40343798e5b02e21d8c96b815f06a2137c321803707761c0439f91cf03ee4c4400e40c3875e01e4060c0c91b81008e00c83af0102001c0b585610abe006401180c3019a03040648e0c819b03246f040c1880e0aec9508055003a07dc57b91210d8e137c39f80cf0106030475740c381923852011c16b0ac2022c00c83af000e030c011807924d5008e0038019080e021c0648de3019e0b946ae84df0045030e0b585610186032470840c3800e006404380c91bc9022e00c83af000e15cc1ac80290b7a022a060c407239d022e0b5805d8ab6157c0648e0a8033001c060870b000e030407380191eb6157c2b090652086022c0e040198182039c00c80070036030c0ac80c101ce0064003801b0186073406080e70032001c00d80c3044a030402280e70ec64b5c1a8864300ba020401bc00706b2041401b85bd02e203340ad810302ce0bac565405d8182039c00c80070036030c02e84df0106020202ec561212e42548488c75057601740474019800e006c06080e70186157c00380c101ce01e486c80cf1d2a436c95080070036030c86a8c8520420aec8e880d30d9600643b381ef09be476a03cc01b131601e4045c47714ba24ac2de80450ec64b5c1a886430bae0bcc17582f5020602cc1b1808a820705c40a140e7800e1c2c0b5855f02d615bc003815d01ce03f61ac812301bd039e003815d02d615bc073856106b2048c85640e78ac2001c0ae80fd01ce034c78640fd8ac215bc01f801b06b2018c27a873d124e00a420185bd02ee04cc74386f3215d039e003856f04cd03861ac9249251e13dc0b882050946090451140c181c20302072c0491eb10386003801b0abe012409440c1818203847c3855b21a10386003801b01c202ac003855b019e3a9403180d31e5903860248f7e8183038407280c1263a05ea072c0c1263a001c0748477251e0202070c0c1263a001c00d80c380923dda060c16b0ac205ac06080070b7a0d642b980288183001c060855b039203246ee40c186b216f4014803f08ee17e43b880b926b20f1a05cc3c10eee1162056d08d01c64112030d31d02c9012e98e8132800f012c03082fd000e17c40d3400780c20bf402580070b7e002405c404b80c20bf4060804b0372001c0f181248097018417e80c3034e012c0608007015a0202061c2fd0182030c06ac55f01c1030603082fd017303ac03081bd05f9018602580d701820bf411785f101720182061c1e3000d030606b819705f9004e022803d02e21d8c96b854506a2050c0ad80128173001c056c63d0b7615b402280ad036206bc10481c50a8a28ca056c63d0b760a842a2838e8097012c17e80ad000e02be98e81a6815b012c17e80ad007e001c493814f05fa13e42af8e03018e3c92056c007263a05ba025c0d505fa012c05c800706ae02b4596802f0abe02ba05cc00700960bf498a801301820e3401f857109f2051c0df80b902ea473430085bf0a8a09b431640c186ae157c056802f015d02e60a381bf02e24802057c5611e1902b698e807080970354003857106ae4dbc003804b007e00cc95081bf00390266389904c812715bc0a040919fea038c80d408f8576474202ed2b323b5014e04881191eb90086827904d011e410a00ec02102e20072011c03d02e20172010c1b1144e0c8400ec03d0186024c19981ac800f001c029802102d600746e581bb004500760b58021000e014c00e82aa8123065407181b8803b00740c184190c55008600380530042364c6e580e3004737d400e81728043014c003802101c600f406080910046) (ReplayFast.packedGroup 6 0x104045808480bb0104042401d80ba1584032806b00ba00740028061010e01da022c359008901ae02e801d000201842ad856100d60324650406b8b7a0d6416f80290ade34aa032c0c91939018602e80c901ae328a02ec01d000a017403080650c26156c2b080cf019201ac6ee870b1bbe096c6f2406b9bc60bdc6ae40658c2608ea030c01d00ba16f4000800500c21584035806d01d21c2c8489097019e0aec17f806480db0d6402086c509ea00a4231856f090601bc050816880d70b7c4c5847709064a3c0648dfd057618bc6fc4065a12a0bdc73f4061803a01742de80010ab61584030900306b200a42b7900680c30b7c0648db880bb0004002805501ae15840648ddb16f603d460881df013a0184700405b86ae13e40ea843480ab032406b8dba803b00742af80c9194d007606a801d0abe015402d80c9019e38546b482bb05ee384c0778e0c80b7156c2af80c90e16382a02ac55f0181007600e8238804f004406e401d8002007402a816309ea009c2f58070804f059430a855f0ac201c45ee8c7b004e15bc0ef86cd046e4b1202ac01d01fd009e857808f18f50076000801d000a0dcc0208615010a017200ec005000201041b980d7003a02140b7401d808213e4493816e801b032406b8b7a800300740028027001a00c43db82931df23bf4662800100d500360c78055003a0014032800d00b6031c3098dc8801b019402a801d00da003410b855b054d01b6002801d00aa0194063802700da4c742b08699209e413417f904880db0b540c54065803a02d2000c37300020d3c06c4061881a080c2c79236804f00740138ede80b7031c11e4055803a031c3e640278302007600e80d30062035c666820b0ab6333c16a8190803b0204002801d01a6009c02d8561019201546c282bb1afe18bc241898b1ae9015606480551ae9016e069855f0161015698986c5014e02ea013c0d3003a009c48a82d50dc9009e0698130803b034c036400981a602ea002c0050272012c002c005003a371c0638ef5001203d403e4009803a00146e380c51cda34547f8805500124174632802705ee416c0ef905704ee157c828855b0ac2416482a82d520810156002801d0291009e002801d0ac20154820401d800a00740648c9e803b0014013805b003a034c064803125a2379c6db8c0f0abe37bc1228dd7058e37b200ec027000a0024064801d1bce36dc6f98df1057603bc6f6405b800a0092013c00500b6018401380610126099a030c0c901a6009416f8d7680b7001409980c901a600946bb855b008213d44938dea803b009417b8018800b007403c801d000a04ac2b0803580360252002c561003a00140308009003600d482f907318d202b40ef827f1ce2203c838827720d900d602880d1006a410c73584e7127a413413e9048806b032c3158dc91816100c27381df03d2080c6e74005803a001400d8035037100160308009003a158402d800500ca02f403d803518c641240fc81df013a080c49e86630132255c4a890bf26ad00d690f80350df217c4055407b978e30bc0e740798036274468c4061803a018202dc12b2459014e0658b7280a3032c6ea401d803a035c00d80c91945007603c801d001201442b0801b019e035c74e8c2f213501462b0801b00a2035c029893d022a0aca029c2bb231e1b1c39f8203003600d484f80cf2546473c740818309be100c4e0856f0cda0f12028c01b01ae4284089805a806b006c1ca8c2f25324c2200ec01d01ae158400d9004800b006c13489b7038e4c6c1cf932101f200d42b580051599007603c801b243e30bc08984cf096e17c41134009803a00247ac804b80360bf200ec009003a01f4004801d0ab641541a9802f1f610076004804b003a4d140c4401d80964d1400481c900964d1400d8009003a42e4090817b122618ac0088403032e2f34835845518d1012e004821900960ebc041404b80120294004807b04310026004816a804715b420582030366076491b81f50d8e0f3c39f822d25a500260298023009616ec2ad8d3500120142025c053027e008e029802301ae012c2dd809b0e160024218409b827a0504048c0111255012e011805302aa1c2c099801124a20fdc1d2847f22b501160ea809a8047008c06b805302821c2c218402381ae014c0118c7d0e160542011c0d70046014c00e80d3019e03240188de7008a1c2c012404580aa2ddc02292491bd60a2c1234045a176011422a402380a6008c17d80d30c2a3af2011c0530096035c2b8835700a6034c01183eb00022c9478a408b87d62c92029c08b0122035c00d80528123035c048801b1ed645f42ea409181ae006c057408b81ae01ec071801b04a9020e00d862b0e5e107a00ec01d1fe20074030c01b03d9008e38c8154803b00747a5801b02a50076011806104360d4c2af801d202d018600d80d70121008e011806100f7006c2b880f7072a487c61785bf044501e600d80c901ae038c6fa4045965e34ca013c56101ae4212012c0c901ae37a2011d31d03f5007601782148033033c0648d5e80173fcc16f8ede8007012400c80070026002c001824c8033001c009800300320124005801d0046157c2f8907a8047021c06287cc803b39d42af80871ced006600c80070026002c09d40198006001c009800b0382000c0248013000e007400c81c8803b4c5400380130032)) (q (ReplayFast.packedGroup 6 0x10243384063804e00ec03191030036009c03580011fa5018e013806900c501ae013806900c6009c01d8069060e11dc94785bd0036088438090fd0a5e117c04884df090600c40008377009d01a623b92e680c700040294027812211dc2de845f0086009a027cfd1189236940278f3a804f297499c847706d20c1c0ab852f1462025c9478a5925f2004c0fb83cf09be00c40b5805300b20ee4384867303a6009a01fc079003600fc82e801b007e03246f9403f82d6024423b80630dee00fc4c5861b06d100fe01f85f907e2116201fc5bd08ee018c37b806508be120c1bd838706d20ff42a185bd08ee018c37b80650be2006c22f848306f60df41c380b3007e156c30740658b7a11dc13385f901721182031c2450be2018c03282c5223a06dc53a80c91c2d01960648b8480c700247ff4061805a017e2af805a80bb157402dcdad01923eea02cca7903c22622025c04b0201014e7da80c91b4d01461278fb680970d640b58353030d00be0178094808b016c03b4041994e032468f403b800201e401acc99019233ba013c0c71b3d008600382f70025007e2ad82808013007c2b08021006a0022010c009025600240f98027003e002400d802100a606dc2898060804f002400d8027025631a2013c00900360dcc03e801f0012006c0db851320d9007e0258009801215847ac8009003b158402440178ed6007c241924723e500260b58017001202542ad8051208d002600480171a2605ac016904f2082410c10c9049003a0224822401d8b7a016404181990581005e00e8149003a009c0b5801701220914632817d1791009e00e8fb102d5007600b800902d6156c00e803b0ade1d94013826700ca0084173817d00dd009e00e800902d6156c01d802d00ba0974004816b002e009c0ff802d0342097c107855f14a2420415f8efe8077373406580c720d63bec16f80aa803b00240b58017004e07fc0d0801d007601140bc8409041e108c0308a5300be077c0cc80210d820044020405fa38605b41c3935b05e649443cd40458c26024412280448077002400b816b004e07fc0d0825d041e108c9938a52804f066c0ce86b4803b05ac2ad90611b9a032c04080aa802f002464d8017003a05ac2ad8d1b05aa076a00bc0091936345468b8017003b032c68c4017855a021c68e40098012009c04a8017021a00748368bcd036e144c63491b501d5007605f806500c2032c01082530a2e2dca00bc01d017e0d4c016801700c9009e00482fc802f13ec08b4009801200ec035904d20823d5c016904f002e41240348e6b00c6009a00bcf57005a413c826904320920264100806900be01fc00b8e6b04c618ec018406b8a5e11dc035852f131605ac016850108ee17e401f406b84ce17e405c403f88b212e401b877680770864004806b007e039401d80ab0abe15bc1f58927210241fc96284df011e070c77f406b801205ac016806b04a600c4047855f2102419482c807f20fd01ae05f816b0abe41ec637851717a500260358009004e018c13740098be21704042816b00124be423982cf0155021601f84f508c211cc151406b80d601e6016816a80d717c410c85f102d601e4007808500d5023e119816a80f305ac1ac855f00f1021697c84af02c20b22041c4090dee1c240f89150810341ac3098d1a80fb414c0f98bcc80b7035c02d407380fa0324039405b8192016a039c0d31aed016e039805a80fb04bc77a407b84ae371a03ccdd101e6031c77f407780ee032c14980f3193501de02d80f31a3101ce0798ca280e300a4039406d9b0609ac87d8d7e80a7035c02940658526016e02d8dcb018e3be202dc0c901a635ea02ac05503d900a61ac8028808f19cc1384045979605f46334041a23a09c2013c027030900de2a180da801700ec01840098012002a001c0030001004e0098000800f001c00040298b8200a2002c55b0abe382a000c005009200040e3931b26220c7c10882310ad60ea4051402f81ae30c2013c0d3008d00869108c68803b073c036400b824e0a92000c01d001607f40108001003a002c68e8005010e076a010c01d001607f400e800b1a32000400283af06e64c9c0108d231f5234842af85f11a3d00861a9800b003a157c2ad8d1f005e346a000c01d0016345c00e800b03fa007400580050002157c2ad8d1f0082346a005c005006e009c005801d000200842b084092092011482782190b7a09bc7f782f7040641348e986e30d9d011602280de8043001400e800b004e00dc2b083af2092411410c805b0be2008202dc0231fdd00de01b8027001600742b0904300a315bc07e4037804e002c00e80010ac200148219049208a0d5c2b7840d01be016c2dc904f209a122c8e982031fdd009e005801d0391002e002801d000200dc00580650c2617c41a9802f00a241b48388ff520e609dc0ef802718d10146114862700a101be0298bcc80cb001400580370c260192036c27f1ce1002e01b8005003a000408f837300da262c23b82df09064a3c83485f120ce4cac831817f001501b60028001003a00dc032817900830dcc020856f2536108414a8193013e17344874065803a03c2030d20720d900de01b8061003a0004032806b05ee03d42af90811ff641ec83f827318dd01ae2af829e806f019400e803680cb0074092801d045d018600e8001000a0dcc2af80ab20ca) (q (ReplayFast.packedGroup 5 0x35c40018d6f0016361415d855b1afa15bc014806c800b032400d80050056363a002c0c9000a0b8c2b08022800b00140fb8003019e032400d80111b0e157c2b0805b000200cc10f8057225647049014011800a0804002804901921584008800107f500462af8e0c800b0324002801116de157c2b08b8100022dd2008c0110192004c000804b009207740168001019215846f28c0d03be009c00085610be2378a009c0cf0192004c01c8d5480270324009821d1b11004e02580110192004c07d8205006a0aec0eb86c721fa43d40d48263002e2a62009c0c902d601e42b0855f006a378402082bb05ce003c89280471bf5004600180c90042361a002c049003a000c002856100263e9a002c01d002a000c06480190022001400f401d819205ac413802d0d6e1b242b08023003a075a011c55f004636d200cc019000603246c380190006008606480131301006600d80370042006201bc01d03ae1b1c87a80c900362ddc064801b1b4a209c0b5401d8576032401a8001003637cc00e8de4806b38542af8d9c806739f40018e4a8057157c2b08dd7003600046f7400580020012013c1d10011006600c807a804b00940a4402380023702009c00100bd004601580230026008c013802b0022261a015c02d004f009c17e40138056035c02e8013049d00ae0088074804f00442b6807080471c2c00340138ada099a008c3530026022c013805300560964011801101ae3f3a015c16b06a6004c01380230ada3ecc015805e8047008c013c02d00220bf2011c3530026177c1a981070026009c02d891d08f20044045805306e63edc7ef8fad0046033c01a8e4f007a05c401989230685009e2af816a80230d4c008801383aa004a008c00100c205aa000c03f00ca0044000803b1f69000601380651316000430180370d2602ca01bc011007e009c1e7898b0122091429784df07721bfc33d8043094611641f8803702d601346238bb1006a01648fc404d807e006c0048ff10c263402021c28d0012013201fc091007e08fc01f80271316128c22c83f102d603240cf403f804e0f3c032898b00020aec01f84a30a5e116426f83f102d60324033895504a100fe00082bb004e0f3c03280ed0192033c2978d611802137c8b74027804e262a01dc0091fe5009e23b804306d1000600080118be2004a000c001007e16f423b801b1fae0044297845f0946009c02980871fd5009e23b80b904cd004601f8287000300fc034830708ee4a3c00d8027007600441c393030062000426f809100a6184c027401180220f3c0314011804e00ec034830708ee4a3c00d9259131614bc008848309be00c40008053009e) (ReplayFast.packedGroup 3 0x16b000e00140058001000606dc0088009057603248808e008013001c0048001002203247034003801a0004009800306a6003c022401382d600040c3400382d600042b0802f0012001c0058001000a00440648e070576449436390b9000602dc700401181ae001a004c0790009001e0028009001500160028001000d0036000800d00dd002e0008054800b177c000805080070094000c0030002006c00280a8800701240008003000a00244de400380060004002898680030044000816b000a002c02f401182d6000400d8003000a3ec2005c00925f5001606980050062032400d8073011a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35352 : (runProg 6 (evenMask 217) (s35352,get4 s35352 0) p35352).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h67 h74 h82 h85 h89 h110 h111 h115 h116 h119 h124
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u124 (R u112 (R u96 Z3309 96) 112) 124)
  have good : Claims4 f s35352 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z4170,(R Z7643 u85 85),(R u65 Z20 65)⟩,⟨Z1161,Z5213,Z1161,Z1161⟩,⟨(R Z1976 u110 110),(R Z6901 u74 74),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R u124 Z3101 124) u128 128),(R (R Z7274 u74 74) u119 119),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4418,(R Z7731 u89 89),(R (R Z326 u3 3) u5 5)⟩,⟨(R Z1407 u89 89),(R Z5986 u89 89),(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R (R Z2188 u74 74) u110 110),(R Z7005 u119 119),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨Z3384,Z7355,Z3384,Z3384⟩⟩,⟨⟨(R Z561 u73 73),Z4690,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z1572,(R Z6390 u82 82),Z1572,Z1572⟩,⟨(R (R Z2345 u110 110) u111 111),(R (R Z7107 u85 85) u89 89),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3663,(R Z7442 u89 89),Z3663,Z3663⟩⟩,⟨⟨(R Z775 u111 111),Z4927,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z6761 u74 74),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u50 Z2753 50),(R Z7199 u74 74),(R u50 Z2753 50),(R u50 Z2753 50)⟩,⟨Z3883,(R Z7539 u82 82),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z179,Z4222,(R Z7664 u85 85),Z179⟩,⟨(R u32 Z1215 32),Z5258,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2028 u111 111) u119 119),Z6927,(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,⟨Z3150,Z7297,Z3150,Z3150⟩⟩,⟨⟨Z375,Z4484,Z7753,Z375⟩,⟨(R u124 (R u96 Z1446 96) 124),Z6081,(R u124 (R u96 Z1446 96) 124),(R u124 (R u96 Z1446 96) 124)⟩,⟨Z2218,(R Z7045 u74 74),Z2218,Z2218⟩,⟨Z3454,Z7381,Z3454,Z3454⟩⟩,⟨⟨(R u9 Z619 9),Z4749,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1604 96),(R Z6554 u119 119),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2406 48),(R Z7126 u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3716,Z7469,Z3716,Z3716⟩⟩,⟨⟨Z936,Z5057,Z936,Z936⟩,⟨(R u116 Z1856 116),Z6788,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2807,(R (R Z7216 u74 74) u89 89),Z2807,Z2807⟩,⟨Z4006,(R Z7565 u82 82),Z4006,Z4006⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4278,(R Z7688 u89 89),(R u65 Z238 65)⟩,⟨Z1255,Z5330,Z1255,Z1255⟩,⟨(R u112 Z2065 112),(R Z6956 u82 82),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3193,(R (R Z7316 u82 82) u119 119),Z3193,Z3193⟩⟩,⟨⟨Z404,Z4550,(R Z7787 u119 119),Z404⟩,⟨Z1489,(R (R Z6190 u74 74) u89 89),Z1489,Z1489⟩,⟨(R u48 Z2247 48),Z7069,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3510,(R Z7404 u82 82),Z3510,Z3510⟩⟩,⟨⟨Z660,Z4778,Z660,Z660⟩,⟨(R u96 Z1645 96),(R Z6717 u82 82),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2471 48),Z7151,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3821,(R Z7498 u82 82),Z3821,Z3821⟩⟩,⟨⟨(R u116 Z1022 116),Z5083,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1905,(R Z6826 u85 85),Z1905,Z1905⟩,⟨(R u113 Z2933 113),(R (R Z7235 u74 74) u85 85),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z4060,Z7590,Z4060,Z4060⟩⟩⟩,⟨⟨⟨Z288,Z4350,(R Z7707 u89 89),Z288⟩,⟨(R (R Z1359 u74 74) u82 82),Z5658,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨(R Z2134 u73 73),(R Z6981 u85 85),(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z3250,(R Z7338 u85 85),Z3250,Z3250⟩⟩,⟨⟨Z475,Z4618,Z7824,Z475⟩,⟨(R u32 Z1531 32),(R Z6293 u82 82),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2301,(R Z7086 u82 82),Z2301,Z2301⟩,⟨Z3614,(R Z7424 u85 85),Z3614,Z3614⟩⟩,⟨⟨(R Z721 u110 110),Z4904,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1749,Z6739,Z1749,Z1749⟩,⟨(R u50 (R u49 Z2532 49) 50),(R Z7180 u74 74),(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,⟨Z3861,(R (R (R Z7518 u82 82) u89 89) u119 119),Z3861,Z3861⟩⟩,⟨⟨Z1102,Z5160,Z1102,Z1102⟩,⟨Z1948,(R Z6852 u119 119),Z1948,Z1948⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7254 u74 74),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z4106,Z7615,Z4106,Z4106⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4190,(R (R Z7648 u85 85) u119 119),(R u65 Z30 65)⟩,⟨Z1191,Z5218,Z1191,Z1191⟩,⟨Z1990,(R (R Z6905 u74 74) u85 85),Z1990,Z1990⟩,⟨Z3115,(R (R Z7283 u74 74) u119 119),Z3115,Z3115⟩⟩,⟨⟨Z334,Z4434,(R Z7737 u119 119),Z334⟩,⟨Z1411,Z6026,Z1411,Z1411⟩,⟨Z2199,(R Z7018 u119 119),Z2199,Z2199⟩,⟨Z3393,Z7360,Z3393,Z3393⟩⟩,⟨⟨Z567,Z4714,Z567,Z567⟩,⟨(R u32 Z1576 32),(R (R Z6449 u85 85) u89 89),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2351 48),(R Z7113 u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3670,Z7448,Z3670,Z3670⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4931,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1822,Z6766,Z1822,Z1822⟩,⟨Z2774,(R (R (R Z7203 u74 74) u82 82) u85 85),Z2774,Z2774⟩,⟨Z3974,(R Z7545 u82 82),Z3974,Z3974⟩⟩⟩,⟨⟨⟨Z185,Z4230,(R (R Z7669 u85 85) u119 119),Z185⟩,⟨(R u32 Z1221 32),Z5263,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2035 48),(R Z6935 u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3154,Z7302,Z3154,Z3154⟩⟩,⟨⟨Z380,Z4498,Z7762,Z380⟩,⟨(R u96 Z1456 96),(R Z6114 u82 82),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2225,Z7053,Z2225,Z2225⟩,⟨Z3462,(R Z7392 u119 119),Z3462,Z3462⟩⟩,⟨⟨(R u9 Z630 9),Z4758,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1608 96),Z6581,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2410 48),Z7130,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3737,Z7473,Z3737,Z3737⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5061,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u116 Z1863 116),(R (R Z6802 u82 82) u119 119),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R Z2862 u52 52),(R Z7220 u74 74),(R Z2862 u52 52),(R Z2862 u52 52)⟩,⟨Z4018,(R Z7569 u85 85),Z4018,Z4018⟩⟩⟩,⟨⟨⟨Z263,Z4294,(R (R Z7693 u89 89) u119 119),Z263⟩,⟨Z1309,Z5441,Z1309,Z1309⟩,⟨(R u112 Z2073 112),Z6962,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z3208 u110 110) u128 128),(R Z7321 u89 89),(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z4562,(R Z7792 u119 119),(R u9 (R u1 Z414 1) 9)⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z6198 u74 74),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2260 48),Z7073,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3521,(R Z7409 u82 82),Z3521,Z3521⟩⟩,⟨⟨(R Z669 u73 73),Z4799,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1650 96),Z6721,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R u112 (R (R Z2487 u110 110) u111 111) 112) u128 128),(R Z7163 u119 119),(R (R u112 (R (R Z2487 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2487 u110 110) u111 111) 112) u128 128)⟩,⟨Z3825,(R (R Z7502 u82 82) u85 85),Z3825,Z3825⟩⟩,⟨⟨(R u116 Z1034 116),Z5100,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1920,(R Z6830 u89 89),Z1920,Z1920⟩,⟨(R u50 Z2964 50),(R (R Z7240 u74 74) u89 89),(R u50 Z2964 50),(R u50 Z2964 50)⟩,⟨Z4068,Z7595,Z4068,Z4068⟩⟩⟩,⟨⟨⟨Z294,Z4370,(R Z7711 u89 89),Z294⟩,⟨Z1374,Z5733,Z1374,Z1374⟩,⟨Z2145,(R Z6985 u89 89),Z2145,Z2145⟩,⟨(R (R (R Z3262 u111 111) u119 119) u128 128),(R Z7342 u85 85),(R (R (R Z3262 u111 111) u119 119) u128 128),(R (R (R Z3262 u111 111) u119 119) u128 128)⟩⟩,⟨⟨Z519,Z4632,Z7846,Z519⟩,⟨(R u32 Z1535 32),(R (R Z6354 u82 82) u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2313,(R (R Z7091 u82 82) u119 119),Z2313,Z2313⟩,⟨Z3618,(R Z7429 u85 85),Z3618,Z3618⟩⟩,⟨⟨Z745,Z4908,Z745,Z745⟩,⟨(R Z1759 u114 114),Z6747,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u124 (R u116 Z2674 116) 124),(R Z7185 u74 74),(R u124 (R u116 Z2674 116) 124),(R u124 (R u116 Z2674 116) 124)⟩,⟨Z3871,(R Z7522 u82 82),Z3871,Z3871⟩⟩,⟨⟨Z1141,Z5183,Z1141,Z1141⟩,⟨Z1954,Z6864,Z1954,Z1954⟩,⟨(R u124 Z3035 124),(R Z7258 u74 74),(R u124 Z3035 124),(R u124 Z3035 124)⟩,⟨Z4126,(R Z7627 u119 119),Z4126,Z4126⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4198,(R Z7653 u85 85),(R u65 Z68 65)⟩,⟨(R (R Z1198 u85 85) u119 119),Z5225,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2002,(R Z6910 u74 74),Z2002,Z2002⟩,⟨Z3134,(R (R Z7289 u74 74) u119 119),Z3134,Z3134⟩⟩,⟨⟨Z346,Z4450,(R Z7744 u119 119),Z346⟩,⟨(R u32 Z1418 32),(R Z6035 u74 74),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2206,Z7030,Z2206,Z2206⟩,⟨Z3399,Z7369,Z3399,Z3399⟩⟩,⟨⟨Z599,Z4734,Z599,Z599⟩,⟨(R u32 Z1580 32),(R Z6498 u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2361 48),(R Z7117 u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3677,Z7452,Z3677,Z3677⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4938,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1845,Z6771,Z1845,Z1845⟩,⟨(R Z2781 u114 114),(R (R Z7207 u74 74) u82 82),(R Z2781 u114 114),(R Z2781 u114 114)⟩,⟨Z3984,(R Z7550 u82 82),Z3984,Z3984⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4248,(R (R Z7678 u85 85) u119 119),(R Z190 u67 67)⟩,⟨(R u96 Z1236 96),Z5269,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2044 48),(R Z6946 u82 82),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3158,(R Z7307 u82 82),Z3158,Z3158⟩⟩,⟨⟨Z389,Z4518,Z7769,Z389⟩,⟨Z1473,Z6150,Z1473,Z1473⟩,⟨Z2235,(R Z7057 u89 89),Z2235,Z2235⟩,⟨Z3467,Z7396,Z3467,Z3467⟩⟩,⟨⟨Z646,Z4768,Z646,Z646⟩,⟨(R u32 Z1632 32),Z6641,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2458 48),Z7135,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3758,Z7482,Z3758,Z3758⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z5065,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1873,(R Z6807 u89 89),Z1873,Z1873⟩,⟨(R u116 Z2878 116),(R Z7226 u74 74),(R u116 Z2878 116),(R u116 Z2878 116)⟩,⟨Z4034,(R Z7578 u89 89),Z4034,Z4034⟩⟩⟩,⟨⟨⟨Z275,Z4318,(R Z7697 u89 89),Z275⟩,⟨Z1317,Z5510,Z1317,Z1317⟩,⟨Z2083,Z6969,Z2083,Z2083⟩,⟨Z3225,(R Z7328 u119 119),Z3225,Z3225⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z4582,Z7809,(R u9 (R u1 Z421 1) 9)⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z6214 u74 74),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2275 112),(R Z7078 u119 119),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3564,Z7415,Z3564,Z3564⟩⟩,⟨⟨Z680,Z4812,Z680,Z680⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z6727 u119 119),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u113 Z2519 113),(R Z7169 u119 119),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3829,(R (R Z7509 u82 82) u85 85),Z3829,Z3829⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5133,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1929,(R (R Z6835 u89 89) u119 119),Z1929,Z1929⟩,⟨(R u124 Z2985 124),(R (R Z7245 u74 74) u89 89),(R u124 Z2985 124),(R u124 Z2985 124)⟩,⟨Z4078,Z7600,Z4078,Z4078⟩⟩⟩,⟨⟨⟨Z298,Z4386,(R Z7716 u89 89),Z298⟩,⟨Z1380,Z5757,Z1380,Z1380⟩,⟨Z2162,(R Z6990 u89 89),Z2162,Z2162⟩,⟨Z3320,(R Z7346 u89 89),Z3320,Z3320⟩⟩,⟨⟨(R u9 Z528 9),Z4650,(R u9 Z528 9),(R u9 Z528 9)⟩,⟨(R u96 Z1549 96),(R Z6362 u82 82),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2319,Z7097,Z2319,Z2319⟩,⟨Z3645,(R Z7433 u85 85),Z3645,Z3645⟩⟩,⟨⟨Z761,Z4913,Z761,Z761⟩,⟨(R Z1763 u114 114),(R Z6751 u74 74),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u113 Z2724 113),(R (R Z7190 u74 74) u85 85),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3875,(R Z7528 u82 82),Z3875,Z3875⟩⟩,⟨⟨(R Z1145 u85 85),Z5197,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1962,(R Z6880 u119 119),Z1962,Z1962⟩,⟨(R u124 (R u116 Z3080 116) 124),(R Z7263 u74 74),(R u124 (R u116 Z3080 116) 124),(R u124 (R u116 Z3080 116) 124)⟩,⟨Z4142,(R (R Z7634 u85 85) u89 89),Z4142,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z4210,(R Z7659 u85 85),Z159⟩,⟨(R u32 Z1206 32),Z5239,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2016,(R Z6915 u74 74),Z2016,Z2016⟩,⟨Z3140,(R Z7293 u82 82),Z3140,Z3140⟩⟩,⟨⟨(R Z352 u67 67),Z4470,Z7749,(R Z352 u67 67)⟩,⟨(R u32 Z1430 32),Z6061,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2211,(R Z7040 u74 74),Z2211,Z2211⟩,⟨Z3437,Z7376,Z3437,Z3437⟩⟩,⟨⟨(R Z614 u74 74),Z4738,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1600 96),(R Z6525 u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2402 48),(R Z7121 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3704,Z7459,Z3704,Z3704⟩⟩,⟨⟨(R u50 Z896 50),Z4960,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R u116 Z1850 116),Z6777,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R Z2786 u114 114),(R (R Z7212 u74 74) u82 82),(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3994,(R Z7559 u82 82),Z3994,Z3994⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4262,(R (R Z7683 u85 85) u119 119),(R u65 Z225 65)⟩,⟨(R u96 Z1244 96),Z5298,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2050 48),(R Z6951 u82 82),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3182,(R Z7311 u82 82),Z3182,Z3182⟩⟩,⟨⟨Z398,Z4534,Z7775,Z398⟩,⟨Z1483,(R Z6170 u74 74),Z1483,Z1483⟩,⟨(R Z2240 u111 111),Z7061,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3503,(R (R Z7400 u82 82) u89 89),Z3503,Z3503⟩⟩,⟨⟨Z653,Z4773,Z653,Z653⟩,⟨(R u32 Z1639 32),Z6702,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2464 48),Z7142,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3762,(R Z7491 u82 82),Z3762,Z3762⟩⟩,⟨⟨Z1010,Z5069,Z1010,Z1010⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6817,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2921 113),(R (R Z7230 u74 74) u85 85),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z4052,(R (R Z7584 u89 89) u119 119),Z4052,Z4052⟩⟩⟩,⟨⟨⟨Z283,Z4334,(R Z7702 u89 89),Z283⟩,⟨(R (R Z1355 u82 82) u89 89),Z5601,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2112,(R Z6974 u85 85),Z2112,Z2112⟩,⟨Z3233,(R (R Z7332 u85 85) u89 89),Z3233,Z3233⟩⟩,⟨⟨(R u9 Z462 9),Z4598,Z7815,(R u9 Z462 9)⟩,⟨(R u32 Z1521 32),(R Z6246 u85 85),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u124 (R u112 Z2285 112) 124),(R Z7082 u82 82),(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,⟨Z3591,Z7420,Z3591,Z3591⟩⟩,⟨⟨Z697,Z4854,Z697,Z697⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6734 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u50 (R u49 Z2528 49) 50),(R (R Z7176 u74 74) u85 85),(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,⟨Z3852,(R (R Z7513 u82 82) u89 89),Z3852,Z3852⟩⟩,⟨⟨Z1095,Z5146,Z1095,Z1095⟩,⟨Z1934,Z6843,Z1934,Z1934⟩,⟨Z2999,(R Z7249 u74 74),Z2999,Z2999⟩,⟨Z4094,Z7605,Z4094,Z4094⟩⟩⟩,⟨⟨⟨Z309,Z4398,(R Z7726 u89 89),Z309⟩,⟨Z1403,Z5951,Z1403,Z1403⟩,⟨Z2176,Z6996,Z2176,Z2176⟩,⟨Z3339,(R Z7351 u89 89),Z3339,Z3339⟩⟩,⟨⟨Z548,Z4670,Z548,Z548⟩,⟨(R u96 Z1559 96),(R Z6373 u82 82),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2341,(R Z7103 u119 119),Z2341,Z2341⟩,⟨Z3654,(R Z7437 u89 89),Z3654,Z3654⟩⟩,⟨⟨Z771,Z4922,Z771,Z771⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6756 u74 74),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u50 Z2747 50),(R Z7194 u74 74),(R u50 Z2747 50),(R u50 Z2747 50)⟩,⟨Z3879,(R Z7532 u82 82),Z3879,Z3879⟩⟩,⟨⟨Z1149,Z5203,Z1149,Z1149⟩,⟨(R Z1971 u110 110),(R Z6890 u89 89),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u124 (R u116 Z3092 116) 124),(R (R Z7268 u74 74) u119 119),(R u124 (R u116 Z3092 116) 124),(R u124 (R u116 Z3092 116) 124)⟩,⟨Z4158,(R (R (R Z7639 u85 85) u89 89) u119 119),Z4158,Z4158⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4174,(R Z7644 u85 85),(R u65 Z22 65)⟩,⟨Z1164,Z5214,Z1164,Z1164⟩,⟨Z1977,(R Z6902 u74 74),Z1977,Z1977⟩,⟨Z3105,(R Z7275 u74 74),Z3105,Z3105⟩⟩,⟨⟨Z328,Z4422,Z7733,Z328⟩,⟨(R Z1408 u89 89),(R Z5987 u89 89),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2189,Z7011,Z2189,Z2189⟩,⟨Z3385,Z7357,Z3385,Z3385⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4694,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1573 32),(R Z6397 u82 82),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R Z2346 u110 110),(R Z7108 u85 85),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3665,(R Z7443 u89 89),Z3665,Z3665⟩⟩,⟨⟨Z777,Z4928,Z777,Z777⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z6762 u74 74),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨Z2754,(R Z7200 u74 74),Z2754,Z2754⟩,⟨Z3884,(R Z7541 u82 82),Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z180,Z4224,(R Z7665 u85 85),Z180⟩,⟨(R u32 Z1216 32),Z5259,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2029 u111 111) u119 119),Z6930,(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨Z3151,Z7298,Z3151,Z3151⟩⟩,⟨⟨Z377,Z4486,(R Z7759 u119 119),Z377⟩,⟨(R u96 Z1450 96),Z6090,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2219,(R Z7046 u74 74),Z2219,Z2219⟩,⟨Z3455,Z7382,Z3455,Z3455⟩⟩,⟨⟨Z621,Z4751,Z621,Z621⟩,⟨(R u96 Z1605 96),Z6557,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2407 48),(R Z7127 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3719,(R Z7470 u119 119),Z3719,Z3719⟩⟩,⟨⟨Z941,Z5058,Z941,Z941⟩,⟨Z1857,Z6792,Z1857,Z1857⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7217 u74 74),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z4008,(R Z7566 u82 82),Z4008,Z4008⟩⟩⟩,⟨⟨⟨Z247,Z4282,(R Z7689 u89 89),Z247⟩,⟨(R u9 Z1257 9),Z5368,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨(R u112 Z2067 112),(R Z6958 u82 82),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3202,(R Z7317 u82 82),Z3202,Z3202⟩⟩,⟨⟨Z405,Z4554,Z7788,Z405⟩,⟨Z1490,(R Z6193 u74 74),Z1490,Z1490⟩,⟨(R u48 Z2249 48),(R Z7070 u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3514,(R Z7406 u82 82),Z3514,Z3514⟩⟩,⟨⟨(R Z665 u73 73),Z4779,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1646 96),Z6718,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2481 112),Z7153,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3822,(R Z7499 u82 82),Z3822,Z3822⟩⟩,⟨⟨Z1023,Z5091,Z1023,Z1023⟩,⟨Z1911,(R Z6827 u85 85),Z1911,Z1911⟩,⟨(R u113 Z2936 113),(R (R Z7236 u74 74) u85 85),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z4062,Z7592,Z4062,Z4062⟩⟩⟩,⟨⟨⟨Z291,Z4354,(R (R Z7708 u89 89) u119 119),Z291⟩,⟨Z1360,Z5712,Z1360,Z1360⟩,⟨(R Z2135 u73 73),(R Z6982 u89 89),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R (R (R Z3258 u111 111) u119 119) u128 128),(R (R Z7339 u85 85) u119 119),(R (R (R Z3258 u111 111) u119 119) u128 128),(R (R (R Z3258 u111 111) u119 119) u128 128)⟩⟩,⟨⟨Z478,Z4622,Z7826,Z478⟩,⟨(R u32 Z1532 32),(R Z6306 u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2308,(R Z7087 u82 82),Z2308,Z2308⟩,⟨Z3615,(R Z7425 u85 85),Z3615,Z3615⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4905,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨Z1751,Z6740,Z1751,Z1751⟩,⟨(R u124 (R u116 Z2671 116) 124),(R Z7181 u74 74),(R u124 (R u116 Z2671 116) 124),(R u124 (R u116 Z2671 116) 124)⟩,⟨Z3866,(R (R Z7519 u82 82) u89 89),Z3866,Z3866⟩⟩,⟨⟨Z1105,Z5163,Z1105,Z1105⟩,⟨Z1950,Z6854,Z1950,Z1950⟩,⟨(R u124 Z3028 124),(R Z7255 u74 74),(R u124 Z3028 124),(R u124 Z3028 124)⟩,⟨Z4114,Z7616,Z4114,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),Z4192,(R Z7649 u85 85),(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨(R Z1195 u85 85),Z5220,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1993,(R (R Z6906 u74 74) u89 89),Z1993,Z1993⟩,⟨Z3121,(R Z7284 u74 74),Z3121,Z3121⟩⟩,⟨⟨Z335,Z4438,Z7738,Z335⟩,⟨(R Z1412 u89 89),Z6029,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2203,(R Z7027 u119 119),Z2203,Z2203⟩,⟨Z3394,Z7363,Z3394,Z3394⟩⟩,⟨⟨Z588,Z4718,Z588,Z588⟩,⟨(R u32 Z1577 32),(R (R Z6450 u85 85) u89 89),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2352 48),(R (R Z7114 u85 85) u119 119),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3672,(R Z7449 u119 119),Z3672,Z3672⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4932,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1840,(R Z6767 u85 85),Z1840,Z1840⟩,⟨Z2775,(R (R (R Z7204 u74 74) u82 82) u89 89),Z2775,Z2775⟩,⟨Z3976,(R Z7547 u82 82),Z3976,Z3976⟩⟩⟩,⟨⟨⟨Z187,Z4234,(R Z7670 u85 85),Z187⟩,⟨(R u96 Z1229 96),Z5264,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2038 48),Z6939,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3155,(R Z7303 u119 119),Z3155,Z3155⟩⟩,⟨⟨Z382,Z4506,(R Z7763 u119 119),Z382⟩,⟨(R u124 (R u96 Z1457 96) 124),(R Z6115 u82 82),(R u124 (R u96 Z1457 96) 124),(R u124 (R u96 Z1457 96) 124)⟩,⟨Z2229,(R Z7054 u82 82),Z2229,Z2229⟩,⟨Z3463,(R Z7393 u119 119),Z3463,Z3463⟩⟩,⟨⟨(R u9 Z631 9),Z4760,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨Z1624,Z6590,Z1624,Z1624⟩,⟨(R u48 Z2411 48),Z7132,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3739,(R Z7479 u119 119),Z3739,Z3739⟩⟩,⟨⟨Z967,Z5062,Z967,Z967⟩,⟨(R u116 Z1864 116),(R Z6803 u82 82),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2864,(R (R Z7223 u74 74) u119 119),Z2864,Z2864⟩,⟨Z4022,(R Z7570 u85 85),Z4022,Z4022⟩⟩⟩,⟨⟨⟨Z267,Z4298,(R Z7694 u89 89),Z267⟩,⟨Z1312,Z5459,Z1312,Z1312⟩,⟨(R u112 Z2074 112),Z6963,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3210 u110 110) u128 128),Z7322,(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z4566,(R Z7799 u119 119),(R u9 (R u1 Z415 1) 9)⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z6202 u74 74),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2269 112),Z7074,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3522,(R Z7410 u82 82),Z3522,Z3522⟩⟩,⟨⟨(R Z670 u73 73),Z4803,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1652 96),Z6722,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2515 113),Z7166,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3826,(R (R Z7503 u82 82) u85 85),Z3826,Z3826⟩⟩,⟨⟨(R u116 Z1035 116),Z5107,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1922,(R Z6831 u89 89),Z1922,Z1922⟩,⟨Z2965,(R (R Z7241 u74 74) u89 89),Z2965,Z2965⟩,⟨Z4070,Z7596,Z4070,Z4070⟩⟩⟩,⟨⟨⟨Z295,Z4374,(R Z7713 u89 89),Z295⟩,⟨Z1375,Z5743,Z1375,Z1375⟩,⟨Z2146,(R Z6987 u89 89),Z2146,Z2146⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7343 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z522,Z4634,(R Z7851 u119 119),Z522⟩,⟨(R u96 Z1546 96),(R (R Z6357 u82 82) u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2314,(R Z7092 u82 82),Z2314,Z2314⟩,⟨Z3619,(R (R Z7430 u85 85) u119 119),Z3619,Z3619⟩⟩,⟨⟨Z747,Z4910,Z747,Z747⟩,⟨Z1760,(R Z6748 u74 74),Z1760,Z1760⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R Z7186 u74 74),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,⟨Z3872,(R Z7524 u82 82),Z3872,Z3872⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5185,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1956,(R Z6874 u119 119),Z1956,Z1956⟩,⟨Z3037,(R Z7260 u74 74),Z3037,Z3037⟩,⟨Z4130,(R Z7629 u119 119),Z4130,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u82 82),Z4200,(R Z7655 u85 85),(R (R Z87 u74 74) u82 82)⟩,⟨(R (R Z1200 u85 85) u119 119),Z5230,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z2004,(R Z6912 u74 74),Z2004,Z2004⟩,⟨Z3135,(R Z7290 u74 74),Z3135,Z3135⟩⟩,⟨⟨(R Z347 u67 67),Z4454,Z7745,(R Z347 u67 67)⟩,⟨(R u32 Z1419 32),(R Z6045 u82 82),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2207,(R Z7032 u119 119),Z2207,Z2207⟩,⟨Z3432,Z7370,Z3432,Z3432⟩⟩,⟨⟨Z600,Z4735,Z600,Z600⟩,⟨(R u32 Z1581 32),(R Z6502 u89 89),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2362 48),(R Z7118 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3680,Z7453,Z3680,Z3680⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4956,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1846,Z6774,Z1846,Z1846⟩,⟨(R Z2782 u114 114),(R (R Z7208 u74 74) u82 82),(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z3986,(R Z7551 u82 82),Z3986,Z3986⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4250,(R Z7679 u85 85),(R Z191 u67 67)⟩,⟨(R u96 Z1238 96),Z5272,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2045 48),(R (R Z6948 u82 82) u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3179,(R (R Z7308 u82 82) u85 85),Z3179,Z3179⟩⟩,⟨⟨Z391,Z4522,Z7771,Z391⟩,⟨Z1475,(R Z6153 u119 119),Z1475,Z1475⟩,⟨(R Z2236 u111 111),Z7058,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3495,Z7397,Z3495,Z3495⟩⟩,⟨⟨Z647,Z4769,Z647,Z647⟩,⟨(R u32 Z1634 32),Z6686,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2460 48),Z7138,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3759,(R Z7484 u119 119),Z3759,Z3759⟩⟩,⟨⟨Z989,Z5066,Z989,Z989⟩,⟨(R (R Z1892 u33 33) u53 53),Z6809,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u116 Z2879 116),(R (R (R Z7227 u74 74) u85 85) u89 89),(R u116 Z2879 116),(R u116 Z2879 116)⟩,⟨Z4042,(R Z7579 u89 89),Z4042,Z4042⟩⟩⟩,⟨⟨⟨Z276,Z4322,(R Z7698 u89 89),Z276⟩,⟨Z1327,Z5513,Z1327,Z1327⟩,⟨Z2084,(R (R Z6971 u85 85) u89 89),Z2084,Z2084⟩,⟨Z3226,Z7329,Z3226,Z3226⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z4586,Z7811,(R u9 (R u1 Z423 1) 9)⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z6221 u74 74),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2279 112),Z7079,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3572,Z7416,Z3572,Z3572⟩⟩,⟨⟨Z692,Z4816,Z692,Z692⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6729,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2520 113),(R Z7173 u74 74),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3830,(R (R Z7510 u82 82) u85 85),Z3830,Z3830⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5141,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1930,(R Z6836 u89 89),Z1930,Z1930⟩,⟨(R u124 Z2988 124),(R (R Z7246 u74 74) u89 89),(R u124 Z2988 124),(R u124 Z2988 124)⟩,⟨Z4080,(R Z7601 u119 119),Z4080,Z4080⟩⟩⟩,⟨⟨⟨Z299,Z4390,(R Z7717 u89 89),Z299⟩,⟨Z1383,Z5759,Z1383,Z1383⟩,⟨Z2164,(R Z6991 u89 89),Z2164,Z2164⟩,⟨Z3328,(R Z7348 u89 89),Z3328,Z3328⟩⟩,⟨⟨Z531,Z4654,Z531,Z531⟩,⟨(R u96 Z1556 96),(R Z6365 u82 82),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2338,Z7098,Z2338,Z2338⟩,⟨Z3647,(R Z7434 u89 89),Z3647,Z3647⟩⟩,⟨⟨Z762,Z4915,Z762,Z762⟩,⟨Z1765,(R (R Z6753 u74 74) u89 89),Z1765,Z1765⟩,⟨(R (R Z2731 u85 85) u119 119),(R (R Z7191 u74 74) u89 89),(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩,⟨Z3876,(R Z7529 u82 82),Z3876,Z3876⟩⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z5198,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z1963,(R Z6887 u82 82),Z1963,Z1963⟩,⟨(R u124 Z3081 124),(R Z7264 u74 74),(R u124 Z3081 124),(R u124 Z3081 124)⟩,⟨Z4146,(R (R Z7635 u85 85) u89 89),Z4146,Z4146⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z4212,(R Z7660 u85 85),Z160⟩,⟨(R u32 Z1209 32),Z5241,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2024 u111 111) u119 119),(R Z6918 u82 82),(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,⟨Z3141,Z7294,Z3141,Z3141⟩⟩,⟨⟨Z353,Z4474,(R Z7750 u119 119),Z353⟩,⟨(R u96 Z1440 96),Z6062,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2212,(R (R Z7042 u74 74) u89 89),Z2212,Z2212⟩,⟨Z3439,Z7378,Z3439,Z3439⟩⟩,⟨⟨Z616,Z4740,Z616,Z616⟩,⟨(R u96 Z1601 96),Z6534,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2403 48),(R Z7123 u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3707,Z7460,Z3707,Z3707⟩⟩,⟨⟨(R u50 Z898 50),Z4961,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨Z1851,Z6778,Z1851,Z1851⟩,⟨Z2795,(R (R Z7213 u74 74) u82 82),Z2795,Z2795⟩,⟨Z3996,(R Z7560 u82 82),Z3996,Z3996⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4266,(R (R Z7684 u85 85) u119 119),(R u65 Z227 65)⟩,⟨(R u96 Z1245 96),Z5303,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2058 112),(R Z6952 u82 82),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3184,(R Z7312 u82 82),Z3184,Z3184⟩⟩,⟨⟨Z400,Z4536,Z7777,Z400⟩,⟨Z1484,(R Z6174 u74 74),Z1484,Z1484⟩,⟨(R Z2241 u111 111),(R Z7064 u119 119),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3505,(R Z7401 u82 82),Z3505,Z3505⟩⟩,⟨⟨Z654,Z4774,Z654,Z654⟩,⟨(R u32 Z1642 32),Z6706,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2466 48),Z7143,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3763,(R Z7492 u82 82),Z3763,Z3763⟩⟩,⟨⟨(R Z1014 u52 52),Z5071,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R Z6818 u85 85) u89 89),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2924 113),(R (R Z7231 u74 74) u85 85),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z4054,(R Z7585 u89 89),Z4054,Z4054⟩⟩⟩,⟨⟨⟨Z284,Z4338,(R Z7703 u89 89),Z284⟩,⟨(R (R Z1356 u74 74) u89 89),Z5603,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2121,(R Z6975 u85 85),Z2121,Z2121⟩,⟨Z3234,(R Z7333 u85 85),Z3234,Z3234⟩⟩,⟨⟨(R u9 Z465 9),Z4602,Z7816,(R u9 Z465 9)⟩,⟨(R u32 Z1522 32),(R Z6250 u89 89),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2286 112),(R (R Z7083 u82 82) u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3594,Z7421,Z3594,Z3594⟩⟩,⟨⟨Z705,Z4860,Z705,Z705⟩,⟨Z1712,Z6735,Z1712,Z1712⟩,⟨(R u50 (R u49 Z2529 49) 50),(R (R Z7177 u74 74) u89 89),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,⟨Z3854,(R (R Z7514 u82 82) u89 89),Z3854,Z3854⟩⟩,⟨⟨Z1096,Z5147,Z1096,Z1096⟩,⟨Z1941,(R Z6844 u119 119),Z1941,Z1941⟩,⟨Z3018,(R Z7250 u74 74),Z3018,Z3018⟩,⟨Z4098,(R Z7608 u119 119),Z4098,Z4098⟩⟩⟩,⟨⟨⟨Z310,Z4402,(R (R Z7727 u89 89) u119 119),Z310⟩,⟨Z1404,Z5954,Z1404,Z1404⟩,⟨(R Z2183 u110 110),Z6998,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3372,(R Z7352 u89 89),Z3372,Z3372⟩⟩,⟨⟨Z557,Z4674,Z557,Z557⟩,⟨(R u96 Z1560 96),(R Z6381 u82 82),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R (R Z2342 u110 110) u111 111),Z7104,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3658,(R Z7439 u89 89),Z3658,Z3658⟩⟩,⟨⟨(R Z772 u111 111),Z4923,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6757 u74 74),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2748,(R Z7195 u74 74),Z2748,Z2748⟩,⟨Z3880,(R Z7534 u82 82),Z3880,Z3880⟩⟩,⟨⟨Z1151,Z5206,Z1151,Z1151⟩,⟨(R Z1972 u110 110),Z6896,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u124 (R u116 Z3093 116) 124),(R Z7269 u74 74),(R u124 (R u116 Z3093 116) 124),(R u124 (R u116 Z3093 116) 124)⟩,⟨Z4160,(R (R Z7640 u85 85) u89 89),Z4160,Z4160⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4182,(R Z7645 u85 85),(R u65 Z23 65)⟩,⟨Z1167,Z5216,Z1167,Z1167⟩,⟨Z1988,(R (R Z6903 u74 74) u82 82),Z1988,Z1988⟩,⟨Z3108,(R Z7276 u74 74),Z3108,Z3108⟩⟩,⟨⟨Z329,Z4426,Z7734,Z329⟩,⟨(R Z1409 u89 89),(R Z6014 u119 119),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2191,Z7013,Z2191,Z2191⟩,⟨Z3388,(R Z7358 u119 119),Z3388,Z3388⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4702,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1574 32),(R Z6398 u82 82),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2349 48),(R Z7109 u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3666,Z7444,Z3666,Z3666⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4929,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z6763 u74 74),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z2763,(R Z7201 u74 74),Z2763,Z2763⟩,⟨Z3885,(R (R Z7542 u82 82) u119 119),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z181,Z4226,(R Z7666 u85 85),Z181⟩,⟨(R u32 Z1218 32),Z5261,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2030,(R Z6932 u82 82),Z2030,Z2030⟩,⟨Z3152,Z7299,Z3152,Z3152⟩⟩,⟨⟨Z378,Z4490,Z7760,Z378⟩,⟨(R u96 Z1451 96),(R Z6102 u74 74),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2223,(R (R Z7049 u74 74) u119 119),Z2223,Z2223⟩,⟨Z3456,Z7389,Z3456,Z3456⟩⟩,⟨⟨Z622,Z4754,Z622,Z622⟩,⟨(R u96 Z1606 96),Z6558,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2408 48),Z7128,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3733,Z7471,Z3733,Z3733⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5059,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u116 Z1858 116),(R Z6793 u82 82),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7218 u74 74),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z4010,(R (R Z7567 u85 85) u89 89),Z4010,Z4010⟩⟩⟩,⟨⟨⟨Z261,Z4286,(R Z7690 u89 89),Z261⟩,⟨(R u9 Z1266 9),Z5423,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨(R u112 Z2070 112),(R Z6959 u85 85),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z3205 u110 110) u128 128),(R Z7318 u82 82),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z4556,Z7790,(R u9 (R u1 Z408 1) 9)⟩,⟨Z1502,(R Z6194 u74 74),Z1502,Z1502⟩,⟨(R u48 Z2253 48),(R Z7071 u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3515,(R (R Z7407 u82 82) u119 119),Z3515,Z3515⟩⟩,⟨⟨(R Z666 u73 73),Z4782,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1648 96),(R Z6719 u85 85),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2483 112),(R Z7154 u119 119),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3823,(R Z7500 u82 82),Z3823,Z3823⟩⟩,⟨⟨(R u116 Z1024 116),Z5092,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1918,(R Z6828 u85 85),Z1918,Z1918⟩,⟨(R Z2942 u89 89),(R (R Z7238 u74 74) u89 89),(R Z2942 u89 89),(R Z2942 u89 89)⟩,⟨Z4064,(R Z7593 u119 119),Z4064,Z4064⟩⟩⟩,⟨⟨⟨Z292,Z4362,(R Z7709 u89 89),Z292⟩,⟨Z1362,Z5720,Z1362,Z1362⟩,⟨Z2136,(R Z6983 u89 89),Z2136,Z2136⟩,⟨(R (R Z3259 u119 119) u128 128),(R Z7340 u85 85),(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩⟩,⟨⟨Z512,Z4626,(R Z7828 u119 119),Z512⟩,⟨(R u32 Z1533 32),Z6313,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2310,(R Z7088 u82 82),Z2310,Z2310⟩,⟨Z3616,(R Z7426 u85 85),Z3616,Z3616⟩⟩,⟨⟨Z724,Z4906,Z724,Z724⟩,⟨Z1753,(R Z6744 u119 119),Z1753,Z1753⟩,⟨(R u124 (R u116 Z2672 116) 124),(R Z7183 u74 74),(R u124 (R u116 Z2672 116) 124),(R u124 (R u116 Z2672 116) 124)⟩,⟨Z3868,(R (R Z7520 u82 82) u89 89),Z3868,Z3868⟩⟩,⟨⟨Z1114,Z5173,Z1114,Z1114⟩,⟨Z1951,Z6858,Z1951,Z1951⟩,⟨(R u124 Z3031 124),(R Z7256 u74 74),(R u124 Z3031 124),(R u124 Z3031 124)⟩,⟨Z4122,Z7617,Z4122,Z4122⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4194,(R Z7650 u85 85),(R u65 Z62 65)⟩,⟨(R (R Z1196 u85 85) u119 119),Z5222,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z1996,(R Z6907 u74 74),Z1996,Z1996⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7287 u74 74) u119 119),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z336,Z4442,Z7741,Z336⟩,⟨Z1413,Z6030,Z1413,Z1413⟩,⟨Z2204,Z7028,Z2204,Z2204⟩,⟨Z3395,Z7367,Z3395,Z3395⟩⟩,⟨⟨Z590,Z4730,Z590,Z590⟩,⟨(R u32 Z1578 32),(R Z6482 u85 85),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2359 48),(R Z7115 u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3674,Z7450,Z3674,Z3674⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4933,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1843 u52 52),(R Z6768 u89 89),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2776,(R (R Z7205 u74 74) u82 82),Z2776,Z2776⟩,⟨Z3978,(R (R Z7548 u82 82) u119 119),Z3978,Z3978⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4238,(R Z7671 u85 85),(R Z188 u67 67)⟩,⟨(R u96 Z1232 96),Z5266,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2039 48),Z6941,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3156,Z7305,Z3156,Z3156⟩⟩,⟨⟨Z383,Z4510,Z7766,Z383⟩,⟨(R u124 (R u96 Z1458 96) 124),(R Z6126 u89 89),(R u124 (R u96 Z1458 96) 124),(R u124 (R u96 Z1458 96) 124)⟩,⟨Z2230,Z7055,Z2230,Z2230⟩,⟨Z3464,(R Z7394 u119 119),Z3464,Z3464⟩⟩,⟨⟨Z634,Z4761,Z634,Z634⟩,⟨(R u32 Z1628 32),Z6602,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2456 48),(R Z7133 u119 119),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3741,Z7480,Z3741,Z3741⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z5063,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1866,(R Z6804 u82 82),Z1866,Z1866⟩,⟨(R Z2865 u52 52),(R Z7224 u74 74),(R Z2865 u52 52),(R Z2865 u52 52)⟩,⟨Z4026,(R Z7571 u85 85),Z4026,Z4026⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4310,(R Z7695 u89 89),(R (R Z270 u2 2) u5 5)⟩,⟨Z1315,Z5464,Z1315,Z1315⟩,⟨(R u112 Z2076 112),Z6966,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3211,Z7323,Z3211,Z3211⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z4570,Z7801,(R u9 (R u1 Z417 1) 9)⟩,⟨(R Z1515 u89 89),(R Z6205 u74 74),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2273 112),Z7075,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3524,(R Z7412 u89 89),Z3524,Z3524⟩⟩,⟨⟨Z676,Z4805,Z676,Z676⟩,⟨(R u96 Z1653 96),Z6723,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2517 113),(R Z7167 u119 119),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3827,(R (R Z7505 u82 82) u85 85),Z3827,Z3827⟩⟩,⟨⟨(R Z1036 u82 82),Z5116,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1923,(R Z6832 u89 89),Z1923,Z1923⟩,⟨Z2978,(R (R Z7243 u74 74) u89 89),Z2978,Z2978⟩,⟨Z4072,Z7597,Z4072,Z4072⟩⟩⟩,⟨⟨⟨Z296,Z4378,(R (R Z7714 u89 89) u119 119),Z296⟩,⟨Z1376,Z5745,Z1376,Z1376⟩,⟨Z2156,(R (R Z6988 u89 89) u119 119),Z2156,Z2156⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7344 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u9 Z524 9),Z4642,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨(R u96 Z1547 96),(R (R Z6358 u82 82) u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2315,(R Z7094 u82 82),Z2315,Z2315⟩,⟨Z3620,(R Z7431 u85 85),Z3620,Z3620⟩⟩,⟨⟨Z748,Z4911,Z748,Z748⟩,⟨(R Z1761 u114 114),(R Z6749 u74 74),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u113 Z2712 113),(R (R Z7188 u74 74) u82 82),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3873,(R Z7526 u82 82),Z3873,Z3873⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z5186,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z1957,(R Z6878 u119 119),Z1957,Z1957⟩,⟨Z3044,(R (R Z7261 u74 74) u119 119),Z3044,Z3044⟩,⟨Z4134,Z7630,Z4134,Z4134⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z4202,(R (R Z7656 u85 85) u119 119),Z141⟩,⟨Z1201,Z5236,Z1201,Z1201⟩,⟨Z2007,(R (R Z6913 u74 74) u119 119),Z2007,Z2007⟩,⟨Z3137,(R Z7291 u74 74),Z3137,Z3137⟩⟩,⟨⟨(R Z348 u67 67),Z4462,Z7746,(R Z348 u67 67)⟩,⟨(R u32 Z1424 32),(R Z6046 u82 82),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2208,(R Z7038 u74 74),Z2208,Z2208⟩,⟨Z3433,Z7374,Z3433,Z3433⟩⟩,⟨⟨(R Z612 u74 74),Z4736,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1582 32),(R Z6514 u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2363 48),(R Z7119 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3683,Z7454,Z3683,Z3683⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4957,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u116 Z1847 116),(R Z6775 u119 119),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R Z2783 u114 114),(R (R Z7210 u74 74) u82 82),(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z3990,(R (R Z7557 u82 82) u119 119),Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4254,(R Z7681 u85 85),(R Z192 u67 67)⟩,⟨(R u96 Z1241 96),Z5280,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2047 48),(R Z6949 u82 82),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3180,(R (R Z7309 u82 82) u89 89),Z3180,Z3180⟩⟩,⟨⟨Z392,Z4526,Z7773,Z392⟩,⟨Z1476,(R Z6155 u119 119),Z1476,Z1476⟩,⟨(R Z2237 u111 111),Z7059,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3500,(R Z7398 u82 82),Z3500,Z3500⟩⟩,⟨⟨Z648,Z4770,Z648,Z648⟩,⟨(R u32 Z1637 32),(R Z6690 u119 119),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2461 48),Z7140,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3760,(R Z7485 u119 119),Z3760,Z3760⟩⟩,⟨⟨Z990,Z5067,Z990,Z990⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z6814 u119 119),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u116 Z2885 116),(R (R Z7228 u74 74) u85 85),(R u116 Z2885 116),(R u116 Z2885 116)⟩,⟨Z4046,(R Z7580 u89 89),Z4046,Z4046⟩⟩⟩,⟨⟨⟨Z277,Z4326,(R Z7700 u89 89),Z277⟩,⟨Z1330,Z5543,Z1330,Z1330⟩,⟨(R (R Z2104 u33 33) u57 57),(R Z6972 u85 85),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z3228,Z7330,Z3228,Z3228⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z4590,(R Z7812 u119 119),(R u9 (R u1 Z424 1) 9)⟩,⟨Z1519,(R Z6230 u74 74),Z1519,Z1519⟩,⟨(R u124 (R u112 Z2280 112) 124),Z7080,(R u124 (R u112 Z2280 112) 124),(R u124 (R u112 Z2280 112) 124)⟩,⟨Z3575,Z7418,Z3575,Z3575⟩⟩,⟨⟨Z694,Z4817,Z694,Z694⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6732,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R Z7174 u74 74) u82 82),(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,⟨Z3831,(R (R Z7511 u82 82) u85 85),Z3831,Z3831⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5143,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1931,(R Z6837 u89 89),Z1931,Z1931⟩,⟨Z2991,(R (R Z7247 u74 74) u89 89),Z2991,Z2991⟩,⟨Z4082,Z7603,Z4082,Z4082⟩⟩⟩,⟨⟨⟨Z300,Z4392,(R (R Z7723 u89 89) u119 119),Z300⟩,⟨Z1394,Z5800,Z1394,Z1394⟩,⟨Z2165,Z6993,Z2165,Z2165⟩,⟨Z3335,(R (R Z7349 u89 89) u119 119),Z3335,Z3335⟩⟩,⟨⟨Z544,Z4658,Z544,Z544⟩,⟨(R u96 Z1557 96),(R Z6366 u82 82),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2339,Z7099,Z2339,Z2339⟩,⟨Z3649,(R Z7435 u89 89),Z3649,Z3649⟩⟩,⟨⟨Z764,Z4916,Z764,Z764⟩,⟨Z1770,(R Z6754 u74 74),Z1770,Z1770⟩,⟨Z2734,(R Z7192 u74 74),Z2734,Z2734⟩,⟨Z3877,(R Z7530 u82 82),Z3877,Z3877⟩⟩,⟨⟨(R Z1147 u82 82),Z5200,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨Z1966,Z6888,Z1966,Z1966⟩,⟨(R u124 (R u116 Z3086 116) 124),(R Z7265 u74 74),(R u124 (R u116 Z3086 116) 124),(R u124 (R u116 Z3086 116) 124)⟩,⟨Z4150,(R (R Z7636 u85 85) u89 89),Z4150,Z4150⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z4214,(R Z7662 u85 85),Z161⟩,⟨(R u32 Z1210 32),Z5242,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2025 u111 111),(R Z6921 u89 89),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z3145,(R Z7295 u85 85),Z3145,Z3145⟩⟩,⟨⟨Z354,Z4478,Z7751,Z354⟩,⟨(R u96 Z1444 96),Z6065,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2214,(R Z7043 u74 74),Z2214,Z2214⟩,⟨Z3451,(R Z7379 u119 119),Z3451,Z3451⟩⟩,⟨⟨(R Z617 u74 74),Z4743,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1602 96),Z6538,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2404 48),(R (R Z7124 u89 89) u119 119),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3708,Z7466,Z3708,Z3708⟩⟩,⟨⟨(R u50 Z901 50),Z4971,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R u116 Z1852 116),(R Z6781 u85 85),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2796,(R (R Z7214 u74 74) u82 82),Z2796,Z2796⟩,⟨Z3998,(R (R Z7561 u82 82) u119 119),Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4270,(R Z7685 u85 85),(R u65 Z231 65)⟩,⟨(R u96 Z1247 96),Z5305,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2061 112),(R Z6954 u82 82),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3189,(R Z7313 u82 82),Z3189,Z3189⟩⟩,⟨⟨Z401,Z4538,(R Z7778 u119 119),Z401⟩,⟨Z1485,(R (R Z6177 u74 74) u82 82),Z1485,Z1485⟩,⟨Z2242,Z7066,Z2242,Z2242⟩,⟨Z3506,(R Z7402 u82 82),Z3506,Z3506⟩⟩,⟨⟨Z658,Z4775,Z658,Z658⟩,⟨(R u96 Z1643 96),Z6710,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2467 48),Z7147,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3764,(R Z7493 u82 82),Z3764,Z3764⟩⟩,⟨⟨(R Z1015 u52 52),Z5072,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1899,(R Z6819 u85 85),Z1899,Z1899⟩,⟨(R u113 Z2927 113),(R (R Z7233 u74 74) u85 85),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z4056,(R Z7586 u89 89),Z4056,Z4056⟩⟩⟩,⟨⟨⟨Z286,Z4342,(R Z7704 u89 89),Z286⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z5606,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R Z2131 u73 73),(R Z6977 u85 85),(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z3235,(R Z7334 u85 85),Z3235,Z3235⟩⟩,⟨⟨Z471,Z4606,Z7817,Z471⟩,⟨(R u32 Z1523 32),Z6285,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u124 (R u112 Z2287 112) 124),(R (R Z7084 u82 82) u89 89),(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,⟨Z3595,Z7422,Z3595,Z3595⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4863,(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨Z1723,(R Z6736 u85 85),Z1723,Z1723⟩,⟨(R u50 (R u49 Z2530 49) 50),(R Z7178 u74 74),(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,⟨Z3855,(R (R Z7515 u82 82) u89 89),Z3855,Z3855⟩⟩,⟨⟨Z1100,Z5152,Z1100,Z1100⟩,⟨Z1943,Z6845,Z1943,Z1943⟩,⟨(R (R (R Z3021 u51 51) u57 57) u60 60),(R Z7252 u74 74),(R (R (R Z3021 u51 51) u57 57) u60 60),(R (R (R Z3021 u51 51) u57 57) u60 60)⟩,⟨Z4100,Z7611,Z4100,Z4100⟩⟩⟩,⟨⟨⟨Z320,Z4406,(R (R Z7728 u89 89) u119 119),Z320⟩,⟨Z1405,Z5955,Z1405,Z1405⟩,⟨(R (R Z2184 u74 74) u110 110),Z7002,(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨Z3378,Z7353,Z3378,Z3378⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4678,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1561 96),(R (R Z6386 u82 82) u119 119),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R (R Z2343 u110 110) u111 111),Z7105,(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨Z3660,(R (R Z7440 u89 89) u119 119),Z3660,Z3660⟩⟩,⟨⟨(R Z773 u111 111),Z4924,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6759 u74 74),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2749,(R Z7197 u74 74),Z2749,Z2749⟩,⟨Z3881,(R (R Z7535 u82 82) u119 119),Z3881,Z3881⟩⟩,⟨⟨Z1159,Z5211,Z1159,Z1159⟩,⟨(R Z1974 u110 110),(R Z6897 u119 119),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u124 Z3094 124),(R Z7271 u74 74),(R u124 Z3094 124),(R u124 Z3094 124)⟩,⟨Z4162,(R (R Z7641 u85 85) u89 89),Z4162,Z4162⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4186,(R Z7647 u85 85),(R u65 Z29 65)⟩,⟨Z1180,Z5217,Z1180,Z1180⟩,⟨Z1989,(R Z6904 u74 74),Z1989,Z1989⟩,⟨Z3109,(R Z7277 u74 74),Z3109,Z3109⟩⟩,⟨⟨Z330,Z4430,Z7736,Z330⟩,⟨(R Z1410 u89 89),Z6022,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2198,Z7017,Z2198,Z2198⟩,⟨Z3392,Z7359,Z3392,Z3392⟩⟩,⟨⟨Z565,Z4706,Z565,Z565⟩,⟨(R u32 Z1575 32),(R Z6433 u119 119),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2350 48),(R Z7110 u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3668,Z7446,Z3668,Z3668⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4930,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1818,(R Z6765 u82 82),Z1818,Z1818⟩,⟨Z2764,(R (R Z7202 u74 74) u82 82),Z2764,Z2764⟩,⟨Z3886,(R Z7543 u82 82),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z184,Z4228,(R Z7668 u85 85),Z184⟩,⟨(R u32 Z1219 32),Z5262,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2032 48),(R Z6934 u85 85),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3153,Z7300,Z3153,Z3153⟩⟩,⟨⟨Z379,Z4494,Z7761,Z379⟩,⟨(R u124 (R u96 Z1452 96) 124),Z6111,(R u124 (R u96 Z1452 96) 124),(R u124 (R u96 Z1452 96) 124)⟩,⟨Z2224,(R Z7050 u74 74),Z2224,Z2224⟩,⟨Z3460,Z7390,Z3460,Z3460⟩⟩,⟨⟨Z628,Z4757,Z628,Z628⟩,⟨(R u96 Z1607 96),Z6569,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2409 48),Z7129,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3735,Z7472,Z3735,Z3735⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5060,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u116 Z1860 116),(R (R Z6795 u82 82) u89 89),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2840,(R Z7219 u74 74),Z2840,Z2840⟩,⟨Z4014,(R Z7568 u85 85),Z4014,Z4014⟩⟩⟩,⟨⟨⟨Z262,Z4290,(R Z7692 u89 89),Z262⟩,⟨Z1307,Z5432,Z1307,Z1307⟩,⟨(R u112 Z2071 112),(R Z6960 u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3207 u110 110) u128 128),(R Z7319 u82 82),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z4558,(R Z7791 u119 119),(R u9 (R u1 Z411 1) 9)⟩,⟨Z1508,(R Z6197 u74 74),Z1508,Z1508⟩,⟨(R u48 Z2255 48),Z7072,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3519,(R Z7408 u82 82),Z3519,Z3519⟩⟩,⟨⟨(R Z667 u73 73),Z4785,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1649 96),(R Z6720 u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2485 112),Z7157,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3824,(R (R (R Z7501 u82 82) u85 85) u89 89),Z3824,Z3824⟩⟩,⟨⟨(R u116 Z1025 116),Z5097,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1919,(R Z6829 u89 89),Z1919,Z1919⟩,⟨Z2946,(R (R Z7239 u74 74) u89 89),Z2946,Z2946⟩,⟨Z4066,Z7594,Z4066,Z4066⟩⟩⟩,⟨⟨⟨Z293,Z4366,(R Z7710 u89 89),Z293⟩,⟨Z1371,Z5723,Z1371,Z1371⟩,⟨Z2144,(R Z6984 u89 89),Z2144,Z2144⟩,⟨(R (R (R Z3261 u111 111) u119 119) u128 128),(R Z7341 u85 85),(R (R (R Z3261 u111 111) u119 119) u128 128),(R (R (R Z3261 u111 111) u119 119) u128 128)⟩⟩,⟨⟨Z518,Z4630,Z7832,Z518⟩,⟨(R u32 Z1534 32),(R Z6350 u82 82),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2312,(R Z7090 u82 82),Z2312,Z2312⟩,⟨Z3617,(R Z7427 u85 85),Z3617,Z3617⟩⟩,⟨⟨Z735,Z4907,Z735,Z735⟩,⟨Z1756,Z6745,Z1756,Z1756⟩,⟨(R u116 Z2673 116),(R (R Z7184 u74 74) u119 119),(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3870,(R (R Z7521 u82 82) u89 89),Z3870,Z3870⟩⟩,⟨⟨Z1137,Z5176,Z1137,Z1137⟩,⟨Z1953,(R Z6859 u119 119),Z1953,Z1953⟩,⟨(R u124 Z3032 124),(R Z7257 u74 74),(R u124 Z3032 124),(R u124 Z3032 124)⟩,⟨Z4124,(R Z7623 u119 119),Z4124,Z4124⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4196,(R Z7651 u85 85),(R u65 Z65 65)⟩,⟨(R (R Z1197 u85 85) u119 119),Z5224,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z2001,(R Z6908 u74 74),Z2001,Z2001⟩,⟨Z3133,(R (R Z7288 u74 74) u119 119),Z3133,Z3133⟩⟩,⟨⟨Z340,Z4446,Z7743,Z340⟩,⟨(R u32 Z1414 32),(R Z6034 u74 74),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2205,Z7029,Z2205,Z2205⟩,⟨Z3397,Z7368,Z3397,Z3397⟩⟩,⟨⟨Z591,Z4733,Z591,Z591⟩,⟨(R u32 Z1579 32),(R Z6494 u89 89),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2360 48),(R Z7116 u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3675,Z7451,Z3675,Z3675⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4935,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1844 u52 52),Z6770,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2780,(R (R Z7206 u74 74) u82 82),Z2780,Z2780⟩,⟨Z3982,(R Z7549 u82 82),Z3982,Z3982⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4246,(R Z7672 u85 85),(R Z189 u67 67)⟩,⟨(R u96 Z1235 96),Z5267,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2041 48),Z6945,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3157,Z7306,Z3157,Z3157⟩⟩,⟨⟨Z386,Z4514,Z7767,Z386⟩,⟨Z1466,(R Z6127 u89 89),Z1466,Z1466⟩,⟨Z2231,(R Z7056 u85 85),Z2231,Z2231⟩,⟨Z3465,Z7395,Z3465,Z3465⟩⟩,⟨⟨(R u9 Z637 9),Z4763,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u32 Z1630 32),Z6618,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2457 48),Z7134,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3756,Z7481,Z3756,Z3756⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z5064,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1871,(R Z6805 u82 82),Z1871,Z1871⟩,⟨(R Z2866 u52 52),(R Z7225 u74 74),(R Z2866 u52 52),(R Z2866 u52 52)⟩,⟨Z4030,(R Z7573 u85 85),Z4030,Z4030⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4314,(R Z7696 u89 89),(R (R Z272 u2 2) u5 5)⟩,⟨Z1316,Z5501,Z1316,Z1316⟩,⟨Z2079,(R Z6967 u119 119),Z2079,Z2079⟩,⟨Z3222,Z7325,Z3222,Z3222⟩⟩,⟨⟨(R u9 (R u1 Z420 1) 9),Z4574,(R Z7808 u119 119),(R u9 (R u1 Z420 1) 9)⟩,⟨(R Z1516 u85 85),(R Z6206 u74 74),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u124 (R u112 Z2274 112) 124),Z7077,(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,⟨Z3525,Z7413,Z3525,Z3525⟩⟩,⟨⟨Z679,Z4808,Z679,Z679⟩,⟨(R u96 Z1655 96),Z6726,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2518 113),(R Z7168 u119 119),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3828,(R (R (R Z7508 u82 82) u85 85) u119 119),Z3828,Z3828⟩⟩,⟨⟨Z1044,Z5122,Z1044,Z1044⟩,⟨Z1924,(R Z6834 u89 89),Z1924,Z1924⟩,⟨(R u124 Z2984 124),(R (R (R Z7244 u74 74) u89 89) u119 119),(R u124 Z2984 124),(R u124 Z2984 124)⟩,⟨Z4074,Z7598,Z4074,Z4074⟩⟩⟩,⟨⟨⟨Z297,Z4382,(R Z7715 u89 89),Z297⟩,⟨Z1377,Z5746,Z1377,Z1377⟩,⟨Z2159,(R Z6989 u89 89),Z2159,Z2159⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7345 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u9 Z525 9),Z4646,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨(R u96 Z1548 96),(R Z6361 u82 82),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2318,(R Z7096 u89 89),Z2318,Z2318⟩,⟨Z3644,(R Z7432 u85 85),Z3644,Z3644⟩⟩,⟨⟨Z749,Z4912,Z749,Z749⟩,⟨(R Z1762 u114 114),(R (R Z6750 u74 74) u82 82),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u113 Z2713 113),(R Z7189 u74 74),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3874,(R (R Z7527 u82 82) u119 119),Z3874,Z3874⟩⟩,⟨⟨(R (R Z1144 u82 82) u85 85),Z5194,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z1960,(R Z6879 u119 119),Z1960,Z1960⟩,⟨(R Z3051 u115 115),(R Z7262 u74 74),(R Z3051 u115 115),(R Z3051 u115 115)⟩,⟨Z4138,(R (R Z7633 u85 85) u89 89),Z4138,Z4138⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z4206,(R Z7657 u85 85),Z158⟩,⟨(R u32 Z1203 32),Z5237,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2010,(R Z6914 u74 74),Z2010,Z2010⟩,⟨Z3139,(R Z7292 u74 74),Z3139,Z3139⟩⟩,⟨⟨(R Z349 u67 67),Z4466,Z7747,(R Z349 u67 67)⟩,⟨(R u32 Z1425 32),(R Z6058 u89 89),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2209,(R (R Z7039 u74 74) u82 82),Z2209,Z2209⟩,⟨Z3434,Z7375,Z3434,Z3434⟩⟩,⟨⟨(R Z613 u74 74),Z4737,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1599 96),(R Z6522 u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2364 48),(R Z7120 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3684,Z7456,Z3684,Z3684⟩⟩,⟨⟨Z894,Z4958,Z894,Z894⟩,⟨Z1848,Z6776,Z1848,Z1848⟩,⟨(R Z2785 u114 114),(R (R (R Z7211 u74 74) u82 82) u119 119),(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z3992,(R Z7558 u82 82),Z3992,Z3992⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4258,(R (R Z7682 u85 85) u119 119),(R u65 Z221 65)⟩,⟨(R u96 Z1242 96),Z5293,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2048 48),(R Z6950 u82 82),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3181,(R Z7310 u82 82),Z3181,Z3181⟩⟩,⟨⟨Z395,Z4530,Z7774,Z395⟩,⟨Z1477,Z6159,Z1477,Z1477⟩,⟨(R Z2238 u111 111),Z7060,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3501,(R (R Z7399 u82 82) u85 85),Z3501,Z3501⟩⟩,⟨⟨Z652,Z4771,Z652,Z652⟩,⟨(R u32 Z1638 32),(R Z6698 u119 119),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2462 48),(R Z7141 u119 119),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3761,(R (R Z7490 u82 82) u89 89),Z3761,Z3761⟩⟩,⟨⟨Z992,Z5068,Z992,Z992⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6816,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2890 u119 119) u128 128),(R (R Z7229 u74 74) u85 85),(R (R Z2890 u119 119) u128 128),(R (R Z2890 u119 119) u128 128)⟩,⟨Z4050,(R Z7581 u89 89),Z4050,Z4050⟩⟩⟩,⟨⟨⟨Z281,Z4330,(R (R Z7701 u89 89) u119 119),Z281⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z5583,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨Z2110,(R Z6973 u85 85),Z2110,Z2110⟩,⟨Z3232,Z7331,Z3232,Z3232⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z4594,(R Z7813 u119 119),(R u9 (R u1 Z426 1) 9)⟩,⟨(R u32 Z1520 32),(R Z6237 u82 82),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2281 112),Z7081,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3589,(R Z7419 u119 119),Z3589,Z3589⟩⟩,⟨⟨Z695,Z4825,Z695,Z695⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6733,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R Z7175 u74 74),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z3832,(R (R Z7512 u82 82) u89 89),Z3832,Z3832⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5144,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1932,(R Z6838 u89 89),Z1932,Z1932⟩,⟨(R Z2997 u114 114),(R Z7248 u74 74),(R Z2997 u114 114),(R Z2997 u114 114)⟩,⟨Z4090,Z7604,Z4090,Z4090⟩⟩⟩,⟨⟨⟨Z308,Z4394,(R Z7724 u89 89),Z308⟩,⟨Z1395,(R Z5887 u74 74),Z1395,Z1395⟩,⟨Z2170,Z6994,Z2170,Z2170⟩,⟨Z3337,(R Z7350 u89 89),Z3337,Z3337⟩⟩,⟨⟨Z545,Z4666,Z545,Z545⟩,⟨(R u96 Z1558 96),(R Z6370 u82 82),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2340,Z7102,Z2340,Z2340⟩,⟨Z3651,(R Z7436 u89 89),Z3651,Z3651⟩⟩,⟨⟨Z767,Z4921,Z767,Z767⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6755 u74 74),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u50 Z2746 50),(R Z7193 u74 74),(R u50 Z2746 50),(R u50 Z2746 50)⟩,⟨Z3878,(R Z7531 u82 82),Z3878,Z3878⟩⟩,⟨⟨Z1148,Z5202,Z1148,Z1148⟩,⟨Z1969,(R Z6889 u85 85),Z1969,Z1969⟩,⟨(R u124 (R u116 Z3087 116) 124),(R Z7267 u74 74),(R u124 (R u116 Z3087 116) 124),(R u124 (R u116 Z3087 116) 124)⟩,⟨Z4154,(R (R Z7638 u85 85) u89 89),Z4154,Z4154⟩⟩⟩⟩,⟨⟨⟨⟨Z178,Z4218,(R (R Z7663 u85 85) u119 119),Z178⟩,⟨(R u32 Z1212 32),Z5253,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R Z2027 u111 111) u119 119),Z6925,(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,⟨Z3147,(R Z7296 u89 89),Z3147,Z3147⟩⟩,⟨⟨Z366,Z4482,Z7752,Z366⟩,⟨(R u96 Z1445 96),Z6066,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2217,(R Z7044 u74 74),Z2217,Z2217⟩,⟨Z3452,Z7380,Z3452,Z3452⟩⟩,⟨⟨Z618,Z4746,Z618,Z618⟩,⟨(R u96 Z1603 96),Z6541,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2405 48),(R Z7125 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3715,Z7467,Z3715,Z3715⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5007,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u116 Z1854 116),(R Z6782 u89 89),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2797,(R (R Z7215 u74 74) u85 85),Z2797,Z2797⟩,⟨Z4002,(R (R Z7562 u82 82) u119 119),Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4274,(R Z7686 u85 85),(R u65 Z233 65)⟩,⟨Z1250,Z5306,Z1250,Z1250⟩,⟨(R u112 Z2064 112),(R (R Z6955 u82 82) u119 119),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3191,(R Z7315 u82 82),Z3191,Z3191⟩⟩,⟨⟨Z403,Z4546,Z7781,Z403⟩,⟨Z1486,(R (R Z6185 u74 74) u85 85),Z1486,Z1486⟩,⟨(R u48 Z2243 48),(R Z7068 u82 82),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3509,(R Z7403 u82 82),Z3509,Z3509⟩⟩,⟨⟨Z659,Z4777,Z659,Z659⟩,⟨(R u96 Z1644 96),(R Z6714 u74 74),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2469 48),(R Z7148 u119 119),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3820,(R (R Z7497 u82 82) u119 119),Z3820,Z3820⟩⟩,⟨⟨Z1021,Z5077,Z1021,Z1021⟩,⟨Z1900,(R (R Z6825 u85 85) u119 119),Z1900,Z1900⟩,⟨(R u113 Z2930 113),(R (R (R Z7234 u74 74) u85 85) u119 119),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z4058,Z7589,Z4058,Z4058⟩⟩⟩,⟨⟨⟨Z287,Z4346,(R Z7705 u89 89),Z287⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z5607,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R Z2133 u73 73),(R (R Z6978 u85 85) u119 119),(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z3236,(R Z7336 u85 85),Z3236,Z3236⟩⟩,⟨⟨Z472,Z4614,(R Z7823 u119 119),Z472⟩,⟨(R u32 Z1530 32),Z6287,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2295,(R Z7085 u82 82),Z2295,Z2295⟩,⟨Z3613,(R (R Z7423 u85 85) u89 89),Z3613,Z3613⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4868,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨(R u50 Z1724 50),(R Z6737 u89 89),(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z7179 u74 74),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3856,(R (R Z7517 u82 82) u89 89),Z3856,Z3856⟩⟩,⟨⟨Z1101,Z5158,Z1101,Z1101⟩,⟨Z1945,Z6851,Z1945,Z1945⟩,⟨(R (R (R Z3023 u51 51) u57 57) u60 60),(R (R Z7253 u74 74) u119 119),(R (R (R Z3023 u51 51) u57 57) u60 60),(R (R (R Z3023 u51 51) u57 57) u60 60)⟩,⟨Z4102,(R Z7614 u119 119),Z4102,Z4102⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4414,(R Z7730 u89 89),(R (R Z323 u3 3) u5 5)⟩,⟨Z1406,(R Z5962 u74 74),Z1406,Z1406⟩,⟨(R (R Z2185 u74 74) u110 110),Z7004,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨Z3380,Z7354,Z3380,Z3380⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4686,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨Z1570,(R Z6389 u82 82),Z1570,Z1570⟩,⟨(R (R Z2344 u110 110) u111 111),Z7106,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3661,(R Z7441 u89 89),Z3661,Z3661⟩⟩,⟨⟨(R Z774 u111 111),Z4926,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R Z1812 u115 115),(R (R Z6760 u74 74) u119 119),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨Z2750,(R (R Z7198 u74 74) u119 119),Z2750,Z2750⟩,⟨Z3882,(R Z7536 u82 82),Z3882,Z3882⟩⟩,⟨⟨Z1160,Z5212,Z1160,Z1160⟩,⟨(R Z1975 u110 110),Z6898,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u124 (R u116 Z3098 116) 124),(R Z7273 u74 74),(R u124 (R u116 Z3098 116) 124),(R u124 (R u116 Z3098 116) 124)⟩,⟨Z4166,(R (R Z7642 u85 85) u89 89),Z4166,Z4166⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35352 ok35352)

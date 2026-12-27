import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s24903 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 1144030862041055267) (lf 286731) (lf 286731)) (node (lf 1417261) (lf 9298239994716249522262) (lf 1417261) (lf 1417261)) (node (lf 14027432081) (lf 90169483231246) (lf 14027432081) (lf 14027432081)) (lf 3318163)) (node (node (lf 1171471) (lf 6198817661073102192664) (lf 1171471) (lf 1171471)) (node (lf 64324987297813) (lf 141298384551956) (lf 64324987297813) (lf 64324987297813)) (node (lf 8389369885) (lf 891795197376643094) (lf 8389369885) (lf 8389369885)) (lf 3506477)) (node (node (lf 819742003801809042) (lf 9297996768450533867548) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 17114325179) (lf 2105462) (lf 17114325179) (lf 17114325179)) (node (lf 8255299691) (lf 11141038118) (lf 8255299691) (lf 8255299691)) (lf 3482023)) (node (node (lf 105014032031895) (lf 8043699245025388494892) (lf 105014032031895) (lf 105014032031895)) (node (lf 99740291233317385788735498) (lf 747672312853348360) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826975031351) (lf 129750157590610) (lf 69826975031351) (lf 69826975031351)) (lf 954848888546943004))) (node (node (node (lf 145137145610249) (lf 1144050653250650147) (lf 145137145610249) (lf 145137145610249)) (node (lf 1433647) (lf 1157502079175065608) (lf 1433647) (lf 1433647)) (node (lf 65426781003799) (lf 1044913185855520782) (lf 65426781003799) (lf 65426781003799)) (lf 3211535)) (node (node (lf 927828394321764490) (lf 8043555118842196099096) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8120639543) (lf 88520753037334) (lf 8120639543) (lf 8120639543)) (node (lf 6376054815) (lf 111061009776666) (lf 6376054815) (lf 6376054815)) (lf 3547567)) (node (node (lf 50029725442059) (lf 6420223629252828135454) (lf 50029725442059) (lf 50029725442059)) (node (lf 1564849) (lf 141300801110090) (lf 1564849) (lf 1564849)) (node (lf 131957301805228) (lf 13556662346) (lf 131957301805228) (lf 131957301805228)) (lf 3539321)) (node (node (lf 1319057) (lf 9298113871936450363438) (lf 1319057) (lf 1319057)) (node (lf 14027432139) (lf 909801899304763400) (lf 14027432139) (lf 14027432139)) (lf 69827377979499) (lf 783718698635870248))) (node (node (node (lf 1812045835) (lf 6862891436130552741904) (lf 1812045835) (lf 1812045835)) (node (lf 1450033) (lf 1157507577001721868) (lf 1450033) (lf 1450033)) (node (lf 1777879) (lf 11140382740) (lf 1777879) (lf 1777879)) (lf 3408153)) (node (node (lf 97316511015053) (lf 6641539521041959993372) (lf 97316511015053) (lf 97316511015053)) (node (lf 1414164371881811994) (lf 11140382753) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 761937) (lf 84670583586842) (lf 761937) (lf 761937)) (lf 3195219)) (node (node (lf 8043492070650799079562) (lf 7600896314765679738910) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 680003) (lf 141303082811500) (lf 680003) (lf 680003)) (node (lf 132507191861423) (lf 15570223208) (lf 132507191861423) (lf 132507191861423)) (lf 3506559)) (node (node (lf 1324083581899038754) (lf 9371873831031705026614) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 61028197523471) (lf 84671790792716) (lf 61028197523471) (lf 61028197523471)) (lf 114852675792889672121417788) (lf 981880382318731310))) (node (node (node (lf 42334217805837) (lf 8043618164838932889616) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879653521) (lf 141296640409612) (lf 11879653521) (lf 11879653521)) (node (lf 122610245001371) (lf 8559982887014198624278) (lf 122610245001371) (lf 122610245001371)) (lf 3260709)) (node (node (lf 1243039680132513813) (lf 8043555121041219354652) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12685058205) (lf 17248632906) (lf 12685058205) (lf 12685058205)) (node (lf 9445732885817342951584) (lf 909817292601770020) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3162467)) (node (node (lf 8117414157133615939724) (lf 9371927861033094037534) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1908945) (lf 7305586267904576503816) (lf 1908945) (lf 1908945)) (node (lf 132507057856689) (lf 1062958371898753094) (lf 132507057856689) (lf 132507057856689)) (lf 711652306357305368)) (node (node (lf 92919941079177) (lf 8855365009061525962828) (lf 92919941079177) (lf 92919941079177)) (node (lf 131405532684431) (lf 7453376395475658784780) (lf 131405532684431) (lf 131405532684431)) (lf 2105473) (lf 954865381221548067)))) (node (node (node (node (lf 1204357) (lf 1144031961552699427) (lf 1204357) (lf 1204357)) (node (lf 90673421238059478307602444) (lf 9372063002007264231514) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 50033618231379) (lf 108861181181966) (lf 50033618231379) (lf 50033618231379)) (lf 3449251)) (node (node (lf 43433863553039) (lf 6862900447727854010392) (lf 43433863553039) (lf 43433863553039)) (node (lf 12685058213) (lf 108862456250388) (lf 12685058213) (lf 12685058213)) (node (lf 14832853149) (lf 82471291879446) (lf 14832853149) (lf 14832853149)) (lf 3391797)) (node (node (lf 1253401) (lf 9371864809538799108124) (lf 1253401) (lf 1253401)) (node (lf 12819226783) (lf 1157536168196784198) (lf 12819226783) (lf 12819226783)) (node (lf 68727060930637) (lf 1044926379995054118) (lf 68727060930637) (lf 68727060930637)) (lf 3277173)) (node (node (lf 7010483411371519295630) (lf 9298140892434703007788) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 119860593524939) (lf 127552476479496) (lf 119860593524939) (lf 119860593524939)) (node (lf 2039929) (lf 130849803452498) (lf 2039929) (lf 2039929)) (lf 1116978477548199964))) (node (node (node (lf 84122371432581) (lf 5829855753602429288464) (lf 84122371432581) (lf 84122371432581)) (node (lf 91277957943850287122137102) (lf 9127075848) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 122060287959238) (lf 78073245089806) (lf 122060287959238) (lf 122060287959238)) (lf 3457297)) (node (node (lf 1187857) (lf 9371765728147973521432) (lf 1187857) (lf 1187857)) (node (lf 8120639513) (lf 88520753332246) (lf 8120639513) (lf 8120639513)) (node (lf 14967070927) (lf 130852219371546) (lf 14967070927) (lf 14967070927)) (lf 3293511)) (node (node (lf 50031738707979) (lf 9371702681051725103134) (lf 50031738707979) (lf 50031738707979)) (node (lf 1548465) (lf 141303082745938) (lf 1548465) (lf 1548465)) (node (lf 69826572574827) (lf 13556940874) (lf 69826572574827) (lf 69826572574827)) (lf 3277179)) (node (node (lf 29140078370853) (lf 9372026949020989390894) (lf 29140078370853) (lf 29140078370853)) (node (lf 13758980237) (lf 1071931485487513608) (lf 13758980237) (lf 13758980237)) (lf 68727731871803) (lf 1144006672785104936))) (node (node (node (lf 5033385995) (lf 9371648630159615164432) (lf 5033385995) (lf 5033385995)) (node (lf 3288702993) (lf 10805673996) (lf 3288702993) (lf 3288702993)) (node (lf 16711885013) (lf 15570108436) (lf 16711885013) (lf 16711885013)) (lf 3522841)) (node (node (lf 7674638256168252850312) (lf 7600770212876601507868) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4094124077) (lf 91270270304294) (lf 4094124077) (lf 4094124077)) (node (lf 1827025) (lf 11006525476) (lf 1827025) (lf 1827025)) (lf 3342675)) (node (node (lf 8043618172539877081226) (lf 9150422816960100646942) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14228750468) (lf 141303217078382) (lf 14228750468) (lf 14228750468)) (node (lf 131957436039342) (lf 15838658668) (lf 131957436039342) (lf 131957436039342)) (lf 756683906732064784)) (node (node (lf 100067236446375) (lf 9372062982216054931510) (lf 100067236446375) (lf 100067236446375)) (node (lf 131405666967755) (lf 738667310205927436) (lf 131405666967755) (lf 131405666967755)) (lf 140754468700348) (lf 1144009971319988270))) (node (node (node (lf 86321394720901) (lf 8043744265628499492880) (lf 86321394720901) (lf 86321394720901)) (node (lf 12282405011) (lf 9529729038) (lf 12282405011) (lf 12282405011)) (node (lf 999920078253801626) (lf 7453223278585886048278) (lf 999920078253801626) (lf 999920078253801626)) (lf 3211559)) (node (node (lf 47832447049751) (lf 8043564128240474112028) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228341815) (lf 15570108449) (lf 4228341815) (lf 4228341815)) (node (lf 197920146980969) (lf 90167738777636) (lf 197920146980969) (lf 197920146980969)) (lf 3309923)) (node (node (lf 34636696870935) (lf 9371729708147047514152) (lf 34636696870935) (lf 34636696870935)) (node (lf 1908873) (lf 7305604282303086018568) (lf 1908873) (lf 1908873)) (node (lf 9445818463007429755056) (lf 1071967769371230282) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 819738698689306648)) (node (node (lf 128105521160359) (lf 9371927886321861476428) (lf 128105521160359) (lf 128105521160359)) (node (lf 8781650092566125265038) (lf 909804098462236684) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1056881) (lf 1144016568389754938)))) (node (node (node (node (lf 11074084997) (lf 1117012562409111587) (lf 11074084997) (lf 11074084997)) (node (lf 130304812884133) (lf 9372081032898448162936) (lf 130304812884133) (lf 130304812884133)) (node (lf 1744981) (lf 129751902421006) (lf 1744981) (lf 1744981)) (lf 3383707)) (node (node (lf 9961593105863934074890) (lf 8043492068447412797464) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 11437260579666835849238) (lf 141303082745876) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 16980353229) (lf 738675009471676442) (lf 16980353229) (lf 16980353229)) (lf 3391803)) (node (node (lf 84628054252200188107194376) (lf 8043744272225569259548) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 516153) (lf 1157555959406379078) (lf 516153) (lf 516153)) (node (lf 13429734148749316948012) (lf 111063962566726) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3252619)) (node (node (lf 1318945) (lf 9371756733043346669614) (lf 1318945) (lf 1318945)) (node (lf 119860593516682) (lf 9127772168) (lf 119860593516682) (lf 119860593516682)) (node (lf 113643749955258445950812216) (lf 130850071953518) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 1144000075715338268))) (node (node (node (lf 10268778629) (lf 6715299469142098378768) (lf 10268778629) (lf 10268778629)) (node (lf 131404458746023) (lf 88519813513224) (lf 131404458746023) (lf 131404458746023)) (node (lf 999917878962077846) (lf 891795194289242132) (lf 999917878962077846) (lf 999917878962077846)) (lf 3195157)) (node (node (lf 26939175854089) (lf 7896134288639582126104) (lf 26939175854089) (lf 26939175854089)) (node (lf 16711622839) (lf 1157552657918656538) (lf 16711622839) (lf 16711622839)) (node (lf 17114587351) (lf 7453376403172240179226) (lf 17114587351) (lf 17114587351)) (lf 3260747)) (node (node (lf 102815008792731) (lf 6862972508620426952734) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515681) (lf 17247977554) (lf 1515681) (lf 1515681)) (node (lf 62129856700463) (lf 15838576722) (lf 62129856700463) (lf 62129856700463)) (lf 3441021)) (node (node (lf 99517413531813) (lf 8043618184630142189620) (lf 99517413531813) (lf 99517413531813)) (node (lf 14832738445) (lf 1044909888528777224) (lf 14832738445) (lf 14832738445)) (lf 13946306041455445884986) (lf 927836086473351212))) (node (node (node (lf 10403045515) (lf 7526983229984559317008) (lf 10403045515) (lf 10403045515)) (node (lf 7583703057) (lf 141296640081932) (lf 7583703057) (lf 7583703057)) (node (lf 1794139) (lf 966676) (lf 1794139) (lf 1794139)) (lf 3391773)) (node (node (lf 1269907) (lf 8855148809891132719132) (lf 1269907) (lf 1269907)) (node (lf 4094009373) (lf 141298385207334) (lf 4094009373) (lf 4094009373)) (node (lf 1810641) (lf 11006804004) (lf 1810641) (lf 1810641)) (lf 3318163)) (node (node (lf 51129237069837) (lf 8043699237328807100446) (lf 51129237069837) (lf 51129237069837)) (node (lf 179226167271490) (lf 76974940848136) (lf 179226167271490) (lf 179226167271490)) (node (lf 62129856946281) (lf 15972909166) (lf 62129856946281) (lf 62129856946281)) (lf 963849490866397200)) (node (node (lf 1384489) (lf 8043708259921224646714) (lf 1384489) (lf 1384489)) (node (lf 122609439695047) (lf 111060070252556) (lf 122609439695047) (lf 122609439695047)) (lf 115457138711704186634747998) (lf 954863182198259747))) (node (node (node (lf 112711552868493) (lf 6198808653873847435288) (lf 112711552868493) (lf 112711552868493)) (node (lf 12550856851) (lf 1157533965415399438) (lf 12550856851) (lf 12550856851)) (node (lf 6241869909) (lf 111060741341206) (lf 6241869909) (lf 6241869909)) (lf 3326247)) (node (node (lf 1252047979033116695) (lf 8043600157037493141532) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4228309039) (lf 15839010924) (lf 4228309039) (lf 4228309039)) (node (lf 16712081641) (lf 90168141725732) (lf 16712081641) (lf 16712081641)) (lf 3309929)) (node (node (lf 52231030431771) (lf 8855364989270316662824) (lf 52231030431771) (lf 52231030431771)) (node (lf 58829979639883) (lf 90169080578056) (lf 58829979639883) (lf 58829979639883)) (node (lf 68727329169461) (lf 1071967769908330570) (lf 68727329169461) (lf 68727329169461)) (lf 1080947480969109528)) (node (node (lf 128105521160357) (lf 8855392031758801862734) (lf 128105521160357) (lf 128105521160357)) (node (lf 5436448785) (lf 1071933684510769164) (lf 5436448785) (lf 5436448785)) (lf 2105585) (lf 1135019264605519907)))) (node (node (node (node (lf 1351813) (lf 1135039055815114819) (lf 1351813) (lf 1351813)) (node (lf 1062946280693858444) (lf 141302814277665) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1761367) (lf 9530458126) (lf 1761367) (lf 1761367)) (lf 3293449)) (node (node (lf 96217938911371) (lf 6420223625954293252120) (lf 96217938911371) (lf 96217938911371)) (node (lf 12819292327) (lf 10066599958) (lf 12819292327) (lf 12819292327)) (node (lf 6376087631) (lf 747682206042079258) (lf 6376087631) (lf 6376087631)) (lf 3440961)) (node (node (lf 972878685320454280) (lf 9371927859933582409756) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1056817) (lf 141300532723782) (lf 1056817) (lf 1056817)) (node (lf 132507057627309) (lf 130855172161606) (lf 132507057627309) (lf 132507057627309)) (lf 3424633)) (node (node (lf 270353) (lf 8043708253324154880046) (lf 270353) (lf 270353)) (node (lf 59928551710733) (lf 891787500929466376) (lf 59928551710733) (lf 59928551710733)) (lf 140754200363192) (lf 1080950779504255006))) (node (node (node (lf 11342651529) (lf 8855121781696298680336) (lf 11342651529) (lf 11342651529)) (node (lf 1071953480082833550) (lf 88519813840904) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8120901717) (lf 10334978068) (lf 8120901717) (lf 8120901717)) (lf 3211543)) (node (node (lf 82209907429036952849072140) (lf 9372080980121890029592) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416524441) (lf 11007172644) (lf 12416524441) (lf 12416524441)) (node (lf 17114587295) (lf 909811795043631130) (lf 17114587295) (lf 17114587295)) (lf 3457357)) (node (node (lf 120407060603019) (lf 6863008537417445982238) (lf 120407060603019) (lf 120407060603019)) (node (lf 2105505) (lf 127554154348648) (lf 2105505) (lf 2105505)) (node (lf 13503521126143666798638) (lf 999506) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3359103)) (node (node (lf 98967322140804) (lf 9372026952319524274228) (lf 98967322140804) (lf 98967322140804)) (node (lf 61028197556295) (lf 9395404812) (lf 61028197556295) (lf 61028197556295)) (lf 68727329366109) (lf 1135001672419401772))) (node (node (node (lf 15944059559947) (lf 7895981161854204739600) (lf 15944059559947) (lf 15944059559947)) (node (lf 16174686383) (lf 88520082227212) (lf 16174686383) (lf 16174686383)) (node (lf 67626072694811) (lf 127550328815636) (lf 67626072694811) (lf 67626072694811)) (lf 3408159)) (node (node (lf 46732801187861) (lf 6862945485923151052828) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685107373) (lf 13288874054) (lf 12685107373) (lf 12685107373)) (node (lf 2105561) (lf 891802894092255268) (lf 2105561) (lf 2105561)) (lf 3473761)) (node (node (lf 103914386186381) (lf 8043744273325080887326) (lf 103914386186381) (lf 103914386186381)) (node (lf 1712327) (lf 891787497707831304) (lf 1712327) (lf 1712327)) (node (lf 132507192107241) (lf 909835981883523142) (lf 132507192107241) (lf 132507192107241)) (lf 1134986279256350736)) (node (node (lf 57727112224777) (lf 9150566947541339553850) (lf 57727112224777) (lf 57727112224777)) (node (lf 122609439694991) (lf 130851279847436) (lf 122609439694991) (lf 122609439694991)) (lf 140754603065566) (lf 1116992771199623222))) (node (node (node (lf 7527046280383705464964) (lf 6862891440528599253016) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 102266796671122) (lf 1157555955648282638) (lf 102266796671122) (lf 102266796671122)) (node (lf 8389369941) (lf 130851950936086) (lf 8389369941) (lf 8389369941)) (lf 3522857)) (node (node (lf 118209782161559) (lf 7822257242551085383708) (lf 118209782161559) (lf 118209782161559)) (node (lf 8523341855) (lf 17248927854) (lf 8523341855) (lf 8523341855)) (node (lf 136355549880488) (lf 127554489745446) (lf 136355549880488) (lf 136355549880488)) (lf 3244399)) (node (node (lf 86441664369572614550798358) (lf 8043618180232095678508) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 99740291233317385855918146) (lf 747672310437429256) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1675407238955171892) (lf 127551134302290) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 1143997876691820568)) (node (node (lf 8560081976655523119240) (lf 9372026966613175435342) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 16174948559) (lf 82472901722126) (lf 16174948559) (lf 16174948559)) (lf 3227907) (lf 1144027563506122787))))) (node (node (node (node (node (lf 548875) (lf 1080981565829988387) (lf 548875) (lf 548875)) (node (lf 33538124849165) (lf 9372026971011221946454) (lf 33538124849165) (lf 33538124849165)) (node (lf 1974481) (lf 738668409717555214) (lf 1974481) (lf 1974481)) (lf 3326211)) (node (node (lf 43431850270731) (lf 6346391613663047041048) (lf 43431850270731) (lf 43431850270731)) (node (lf 11363716799950966136868) (lf 270356) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14832853205) (lf 891795197779296278) (lf 14832853205) (lf 14832853205)) (lf 3522861)) (node (node (lf 963857191877664914) (lf 9371783744745506291740) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12819292335) (lf 999457) (lf 12819292335) (lf 12819292335)) (node (lf 7449960523) (lf 11141070886) (lf 7449960523) (lf 7449960523)) (lf 3506545)) (node (node (lf 122606218076311) (lf 9371864818334892130348) (lf 122606218076311) (lf 122606218076311)) (node (lf 120410416455883) (lf 108860778528776) (lf 120410416455883) (lf 120410416455883)) (node (lf 1684415537923153974) (lf 129750291808338) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 963856087936163868))) (node (node (node (lf 145138219352073) (lf 1144050653250650179) (lf 145138219352073) (lf 145138219352073)) (node (lf 26941189316623) (lf 725157614459142152) (lf 26941189316623) (lf 26941189316623)) (node (lf 65426780905495) (lf 1062927584633438222) (lf 65426780905495) (lf 65426780905495)) (lf 3244303)) (node (node (lf 927837190414786698) (lf 7600842268271616311320) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 8120639541) (lf 1157552657650221078) (lf 8120639541) (lf 8120639541)) (node (lf 6375989279) (lf 10335436826) (lf 6375989279) (lf 6375989279)) (lf 3211591)) (node (node (lf 50031738724379) (lf 6862945487022662680606) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564833) (lf 141300801126474) (lf 1564833) (lf 1564833)) (node (lf 138554371571884) (lf 127556905664586) (lf 138554371571884) (lf 138554371571884)) (lf 3187075)) (node (node (lf 303139) (lf 8855419035764380090414) (lf 303139) (lf 303139)) (node (lf 130306155323595) (lf 909801899438981128) (lf 130306155323595) (lf 130306155323595)) (lf 69827377979483) (lf 963862685005709347))) (node (node (node (lf 5033271307) (lf 7600761199080276983824) (lf 5033271307) (lf 5033271307)) (node (lf 3288719405) (lf 738678858970333196) (lf 3288719405) (lf 3288719405)) (node (lf 16711885015) (lf 13288128532) (lf 16711885015) (lf 16711885015)) (lf 3424537)) (node (node (lf 6493974569610265067656) (lf 6715326497336932417564) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12685107355) (lf 11141390374) (lf 12685107355) (lf 12685107355)) (node (lf 106390194915959185433296928) (lf 91270471270436) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3227987)) (node (node (lf 8043618172539944263826) (lf 7896044219945569435678) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 1745101) (lf 129753177604204) (lf 1745101) (lf 1745101)) (node (lf 140203773255855) (lf 15570255976) (lf 140203773255855) (lf 140203773255855)) (lf 3539327)) (node (node (lf 1324087979945549858) (lf 9371900852629469298742) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 61029271330831) (lf 7305604284502109274124) (lf 61029271330831) (lf 61029271330831)) (lf 114852675792886373586534460) (lf 1080959575597277230))) (node (node (node (lf 9887652997286160605194) (lf 7600977371862391160848) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 16174686377) (lf 88520215658510) (lf 16174686377) (lf 16174686377)) (node (lf 122060556427466) (lf 693636813771980822) (lf 122060556427466) (lf 122060556427466)) (lf 3309861)) (node (node (lf 1237015) (lf 9297933718055750565916) (lf 1237015) (lf 1237015)) (node (lf 16980091061) (lf 671777) (lf 16980091061) (lf 16980091061)) (node (lf 194620672196642) (lf 909817292870205476) (lf 194620672196642) (lf 194620672196642)) (lf 3195235)) (node (node (lf 990895282853224588) (lf 9372026940224896368670) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1712265) (lf 8559964864919107715080) (lf 1712265) (lf 1712265)) (node (lf 9445818464107210014928) (lf 108859839397958) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 774702703288090648)) (node (node (lf 128104447402149) (lf 9371900864724097204300) (lf 128104447402149) (lf 128104447402149)) (node (lf 8781650092566125297862) (lf 891789700221157388) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1056895) (lf 981886979388497978)))) (node (node (node (node (lf 1204363) (lf 1144031961552699459) (lf 1204363) (lf 1204363)) (node (lf 97318390243469) (lf 9298276037806919712880) (lf 97318390243469) (lf 97318390243469)) (node (lf 1522263958689046594) (lf 111060204470286) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 3482023)) (node (node (lf 25840603750411) (lf 7526983234382605828120) (lf 25840603750411) (lf 25840603750411)) (node (lf 103366442524836) (lf 141300532297748) (lf 103366442524836) (lf 103366442524836)) (node (lf 14832804045) (lf 90170288537626) (lf 14832804045) (lf 14832804045)) (lf 3424565)) (node (node (lf 13745439023113) (lf 7896134290838605381660) (lf 13745439023113) (lf 13745439023113)) (node (lf 17114325167) (lf 108862456348742) (lf 17114325167) (lf 17114325167)) (node (lf 68727060930605) (lf 1062940778772971558) (lf 68727060930605) (lf 68727060930605)) (lf 3309941)) (node (node (lf 8191210140627843104918) (lf 9372026947921477763116) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 981897982156300426) (lf 129751499767816) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 66528440393833) (lf 130850071887954) (lf 66528440393833) (lf 66528440393833)) (lf 1116978477548462108))) (node (node (node (lf 92918464454789) (lf 6198790635077291409424) (lf 92918464454789) (lf 92918464454789)) (node (lf 97318524477583) (lf 10805641224) (lf 97318524477583) (lf 97318524477583)) (node (lf 999917878962077846) (lf 78073513525262) (lf 999917878962077846) (lf 999917878962077846)) (lf 3490065)) (node (node (lf 9346855575561) (lf 8043618169236979400728) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416639157) (lf 10335035418) (lf 12416639157) (lf 12416639157)) (node (lf 17114587355) (lf 10335715354) (lf 17114587355) (lf 17114587355)) (lf 3342663)) (node (node (lf 10404368998033204142090) (lf 6862963501421172195358) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1548449) (lf 17247928402) (lf 1548449) (lf 1548449)) (node (lf 62129856929839) (lf 13556957258) (lf 62129856929839) (lf 62129856929839)) (lf 3375485)) (node (node (lf 1315075283132653602) (lf 9372062977818008420398) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 130306960629963) (lf 74774710206472) (lf 130306960629963) (lf 130306960629963)) (lf 69827243630683) (lf 783720897659125804))) (node (node (node (lf 9597722763) (lf 6198817656675055681552) (lf 9597722763) (lf 9597722763)) (node (lf 7583703085) (lf 17248124940) (lf 7583703085) (lf 7583703085)) (node (lf 14564368537) (lf 15838576660) (lf 14564368537) (lf 14564368537)) (lf 3244315)) (node (node (lf 7674638256168252833928) (lf 7822131141761518780444) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4094124061) (lf 141298384912422) (lf 4094124061) (lf 4094124061)) (node (lf 2105567) (lf 127554355527716) (lf 2105567) (lf 2105567)) (lf 3391829)) (node (node (lf 1286173) (lf 9297996769550045495326) (lf 1286173) (lf 1286173)) (node (lf 1630279) (lf 17247977588) (lf 1630279) (lf 1630279)) (node (lf 1144046262788145326) (lf 15838691436) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 774698305241579536)) (node (node (lf 11678318759) (lf 9372080996614564446262) (lf 11678318759) (lf 11678318759)) (node (lf 114912858300559) (lf 91268860657676) (lf 114912858300559) (lf 114912858300559)) (lf 1153060608667254972) (lf 954862082686615587))) (node (node (node (lf 112709673787525) (lf 9372026932528314974224) (lf 112709673787525) (lf 112709673787525)) (node (lf 1499317) (lf 10805690382) (lf 1499317) (lf 1499317)) (node (lf 120960977551514) (lf 738672810448420886) (lf 120960977551514) (lf 120960977551514)) (lf 3227943)) (node (node (lf 1252030385236410391) (lf 6862999529118679597084) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 4228341807) (lf 15570575464) (lf 4228341807) (lf 4228341807)) (node (lf 1621361844068098088) (lf 90167872995364) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3342691)) (node (node (lf 52228882915351) (lf 9371765736944066543656) (lf 52228882915351) (lf 52228882915351)) (node (lf 1044953874766020744) (lf 8559982879317617229832) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 68727597867093) (lf 111058459705418) (lf 68727597867093) (lf 68727597867093)) (lf 954846689523687448)) (node (node (lf 128104447402121) (lf 9372026965513663807564) (lf 128104447402121) (lf 128104447402121)) (node (lf 7583965263) (lf 909804098730672140) (lf 7583965263) (lf 7583965263)) (lf 2105599) (lf 981896874993221667)))) (node (node (node (node (lf 1122437) (lf 1135026961187029027) (lf 1122437) (lf 1122437)) (node (lf 130303739076749) (lf 88520082333708) (lf 130303739076749) (lf 130303739076749)) (node (lf 64327135158293) (lf 130851414065166) (lf 64327135158293) (lf 64327135158293)) (lf 3178761)) (node (node (lf 9961593105864873598986) (lf 8855148807692109463576) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 11437512784544570728470) (lf 17247928340) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 14832738461) (lf 91269800181786) (lf 14832738461) (lf 14832738461)) (lf 3350935)) (node (node (lf 119307280507017) (lf 8855419025868775440412) (lf 119307280507017) (lf 119307280507017)) (node (lf 516145) (lf 108862456643654) (lf 516145) (lf 516145)) (node (lf 13429788191944845393964) (lf 13288226886) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3277175)) (node (node (lf 270367) (lf 8043618181331607306286) (lf 270367) (lf 270367)) (node (lf 1679437) (lf 9127804936) (lf 1679437) (lf 1679437)) (lf 113643749955258445145505848) (lf 837756396606275614))) (node (node (node (lf 11342520453) (lf 7526956208386795044880) (lf 11342520453) (lf 11342520453)) (node (lf 131403384938639) (lf 1157552656710696968) (lf 131403384938639) (lf 131403384938639)) (node (lf 122060220711062) (lf 82471291109396) (lf 122060220711062) (lf 122060220711062)) (lf 3277077)) (node (node (lf 26939175837705) (lf 8043744270026546003992) (lf 26939175837705) (lf 26939175837705)) (node (lf 12416622761) (lf 141297579884570) (lf 12416622761) (lf 12416622761)) (node (lf 14967038111) (lf 891797394118197274) (lf 14967038111) (lf 14967038111)) (lf 3293515)) (node (node (lf 102814874558611) (lf 7600842271570151194654) (lf 102814874558611) (lf 102814874558611)) (node (lf 2105529) (lf 1157554862176436328) (lf 2105529) (lf 2105529)) (node (lf 69826438324303) (lf 15972810834) (lf 69826438324303) (lf 69826438324303)) (lf 3473789)) (node (node (lf 99517145063557) (lf 9371864822732938641460) (lf 99517145063557) (lf 99517145063557)) (node (lf 15906480269) (lf 6051171644292049518604) (lf 15906480269) (lf 15906480269)) (lf 13946297033705294348346) (lf 1080958476085461027))) (node (node (node (lf 13624270987) (lf 7895918111459421437968) (lf 13624270987) (lf 13624270987)) (node (lf 11879702701) (lf 1157552656979132428) (lf 11879702701) (lf 11879702701)) (node (lf 67626341195803) (lf 999444) (lf 67626341195803) (lf 67626341195803)) (lf 3440925)) (node (node (lf 29139004497941) (lf 9150296715071022415900) (lf 29139004497941) (lf 29139004497941)) (node (lf 8389107757) (lf 91270270631974) (lf 8389107757) (lf 8389107757)) (node (lf 2105565) (lf 11006820388) (lf 2105565) (lf 2105565)) (lf 3375457)) (node (node (lf 85837127663781805736280084) (lf 9371864810638310735902) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1468220762757849154) (lf 78074452492296) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 111225898279995991998988336) (lf 966772) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 1080943082922598416)) (node (node (lf 22542605918217) (lf 8043735281518988918842) (lf 22542605918217) (lf 22542605918217)) (node (lf 131405532717255) (lf 9395912716) (lf 131405532717255) (lf 131405532717255)) (lf 115457138711704186634616894) (lf 963870381587218467))) (node (node (node (lf 112711552966797) (lf 6346382606463792283672) (lf 112711552966797) (lf 112711552966797)) (node (lf 1532087) (lf 909815644944941070) (lf 1532087) (lf 1532087)) (node (lf 6241869901) (lf 10067001366) (lf 6241869901) (lf 6241869901)) (lf 3424553)) (node (node (lf 100615582834835) (lf 9371765730346996776988) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228309023) (lf 17248911468) (lf 4228309023) (lf 4228309023)) (node (lf 136905372803241) (lf 108862791794726) (lf 136905372803241) (lf 136905372803241)) (lf 3342697)) (node (node (lf 34636696838159) (lf 9372026945722454507560) (lf 34636696838159) (lf 34636696838159)) (node (lf 50033081278475) (lf 738665111182671880) (lf 50033081278475) (lf 50033081278475)) (node (lf 1675407239156768852) (lf 111058862653514) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 1080947480969371672)) (node (node (lf 128104447385737) (lf 8855419053356566134862) (lf 128104447385737) (lf 128104447385737)) (node (lf 7583965201) (lf 76973733462028) (lf 7583965201) (lf 7583965201)) (lf 3162371) (lf 1135019264605519939)))) (node (node (node (node (lf 1122313) (lf 1144046255204073539) (lf 1122313) (lf 1122313)) (node (lf 1062952877965025420) (lf 141303082745889) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 48934106587159) (lf 909805195557945358) (lf 48934106587159) (lf 48934106587159)) (lf 3326217)) (node (node (lf 113811198697611) (lf 6420241640352802766872) (lf 113811198697611) (lf 113811198697611)) (node (lf 12282290327) (lf 10805755926) (lf 12282290327) (lf 12282290327)) (node (lf 8523604059) (lf 8560036932408750424090) (lf 8523604059) (lf 8523604059)) (lf 3473729)) (node (node (lf 1269787) (lf 9372026939125384740892) (lf 1269787) (lf 1269787)) (node (lf 96718788214909369626001440) (lf 111061479604298) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 139104127393965) (lf 13288505414) (lf 139104127393965) (lf 139104127393965)) (lf 3449251)) (node (node (lf 1319071) (lf 9298086850338686091310) (lf 1319071) (lf 1319071)) (node (lf 12249124504285802504266) (lf 891787501197901832) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 140754200232120) (lf 1116979577059827742))) (node (node (node (lf 756688309946753156) (lf 9297843639466133225488) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1071961176731410574) (lf 725157614727577612) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5973385241) (lf 1044919782924828692) (lf 5973385241) (lf 5973385241)) (lf 3277079)) (node (node (lf 82209907429036952849072136) (lf 6198817663272125448220) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16711622825) (lf 17248321572) (lf 16711622825) (lf 16711622825)) (node (lf 778333) (lf 1062934181703204890) (lf 778333) (lf 778333)) (lf 3490125)) (node (node (lf 120407194820755) (lf 8043600158137004769310) (lf 120407194820755) (lf 120407194820755)) (node (lf 9445588753034933305504) (lf 141302814425192) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 13503584176538449985582) (lf 129757942218856) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3383707)) (node (node (lf 98967590576260) (lf 9372080995515052818484) (lf 98967590576260) (lf 98967590576260)) (node (lf 43435743043599) (lf 909804095509004300) (lf 43435743043599) (lf 43435743043599)) (lf 68727329366077) (lf 1144008871808360492))) (node (node (node (lf 24740957921293) (lf 9371720687753653223440) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879686313) (lf 141296640360460) (lf 11879686313) (lf 11879686313)) (node (lf 67626072629275) (lf 129749620506644) (lf 67626072629275) (lf 67626072629275)) (lf 3490079)) (node (node (lf 1243022086335823893) (lf 8043537106642709839900) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 12685107357) (lf 17248600134) (lf 12685107357) (lf 12685107357)) (node (lf 1777825) (lf 891802894360690724) (lf 1777825) (lf 1777825)) (lf 3490145)) (node (node (lf 121506572230797) (lf 8855419026968287068190) (lf 121506572230797) (lf 121506572230797)) (node (lf 1777863) (lf 909801896485748744) (lf 1777863) (lf 1777863)) (node (lf 132507192107217) (lf 909835984567877702) (lf 132507192107217) (lf 132507192107217)) (lf 1134986279256612880)) (node (node (lf 89464347826477860678565896) (lf 9298140900131284402234) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 131405532717199) (lf 9396191244) (lf 131405532717199) (lf 131405532717199)) (lf 140754603065534) (lf 1144014369366392867))) (node (node (node (lf 7527046286980976582794) (lf 7526974227183351070744) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1482805) (lf 88520216444942) (lf 1482805) (lf 1482805)) (node (lf 6241820701) (lf 10067279894) (lf 6241820701) (lf 6241820701)) (lf 3375405)) (node (node (lf 100615985488019) (lf 8043618171436002656284) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819325111) (lf 950305) (lf 12819325111) (lf 12819325111)) (node (lf 7449976939) (lf 129753513033766) (lf 7449976939) (lf 7449976939)) (lf 3285391)) (node (node (lf 86441664369572614550798350) (lf 9297996777246626889772) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 99739700883462732043010058) (lf 8560036922513145774088) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69827109511255) (lf 127551268520018) (lf 69827109511255) (lf 69827109511255)) (lf 1143997876692082712)) (node (node (lf 8560118005452542083208) (lf 9372081009808703979598) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14027448465) (lf 6051225688587089690638) (lf 14027448465) (lf 14027448465)) (lf 3252619) (lf 963886874261880867))))) (node (node (node (node (node (lf 141841429446666) (lf 1117010363385823267) (lf 141841429446666) (lf 141841429446666)) (node (lf 59926403915789) (lf 9372081014206750490710) (lf 59926403915789) (lf 59926403915789)) (node (lf 1712273) (lf 91268994875406) (lf 1712273) (lf 1712273)) (lf 3350935)) (node (node (lf 25840603766799) (lf 6420178589958019465240) (lf 25840603766799) (lf 25840603766799)) (node (lf 93091568025198314593222676) (lf 1318932) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14832853197) (lf 909809593604456470) (lf 14832853197) (lf 14832853197)) (lf 3457327)) (node (node (lf 963870386017198226) (lf 7600977378459460927516) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12819292319) (lf 1319034) (lf 12819292319) (lf 12819292319)) (node (lf 8255266891) (lf 909818389697478694) (lf 8255266891) (lf 8255266891)) (lf 3539313)) (node (node (lf 122606218076303) (lf 8855364991469339918380) (lf 122606218076303) (lf 122606218076303)) (node (lf 113813212455051) (lf 111059801817096) (lf 113813212455051) (lf 113813212455051)) (node (lf 1684412239320891446) (lf 129750560243794) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 981870486713819164))) (node (node (node (lf 145138219417609) (lf 1144052852273938499) (lf 145138219417609) (lf 145138219417609)) (node (lf 61026049777679) (lf 88519813005320) (lf 61026049777679) (lf 61026049777679)) (node (lf 119311441649815) (lf 1071934784022396942) (lf 119311441649815) (lf 119311441649815)) (lf 3408145)) (node (node (lf 927837191354318991) (lf 8043564126041450856472) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3825541145) (lf 1157554856673509398) (lf 3825541145) (lf 3825541145)) (node (lf 8523603999) (lf 127553684439066) (lf 8523603999) (lf 8523603999)) (lf 3227975)) (node (node (lf 50029859659787) (lf 8043537107742221467678) (lf 50029859659787) (lf 50029859659787)) (node (lf 2105535) (lf 141300801159242) (lf 2105535) (lf 2105535)) (node (lf 1135039063399170220) (lf 129755928952906) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3219847)) (node (node (lf 319523) (lf 9371927869829187059758) (lf 319523) (lf 319523)) (node (lf 14832738507) (lf 1044909887320637448) (lf 14832738507) (lf 14832738507)) (lf 69827377979451) (lf 1080956277062172707))) (node (node (node (lf 1812062219) (lf 7895909104260166680592) (lf 1812062219) (lf 1812062219)) (node (lf 3288719401) (lf 1157515273583230988) (lf 3288719401) (lf 3288719401)) (node (lf 14564384921) (lf 13556596756) (lf 14564384921) (lf 14564384921)) (lf 3473689)) (node (node (lf 7674566190327676371080) (lf 6862900449926877265948) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12819325083) (lf 17248337958) (lf 12819325083) (lf 12819325083)) (node (lf 1827037) (lf 108862657576996) (lf 1827037) (lf 1827037)) (lf 3277139)) (node (node (lf 8043618172539944263818) (lf 8043618172535514284062) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1679493) (lf 141303217045614) (lf 1679493) (lf 1679493)) (node (lf 139654084813006) (lf 130857722298476) (lf 139654084813006) (lf 139654084813006)) (lf 684626310546522128)) (node (node (lf 1324087980348203042) (lf 8043744286519220420662) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 100949364644900102929432590) (lf 90169349013516) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 140754468831452) (lf 1116988373153112110))) (node (node (node (lf 9887797121270329483274) (lf 7896125277042280857616) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 16174686353) (lf 141296773791758) (lf 16174686353) (lf 16174686353)) (node (lf 999920078253801626) (lf 90170020102166) (lf 999920078253801626) (lf 999920078253801626)) (lf 3326245)) (node (node (lf 30238650343447) (lf 9371720694350722990108) (lf 30238650343447) (lf 30238650343447)) (node (lf 12684992669) (lf 1318994) (lf 12684992669) (lf 12684992669)) (node (lf 1908841) (lf 1044925280483426340) (lf 1908841) (lf 1908841)) (lf 3228003)) (node (node (lf 1302559) (lf 9372080983420424912926) (lf 1302559) (lf 1302559)) (node (lf 1908953) (lf 6125012661583527231496) (lf 1908953) (lf 1908953)) (node (lf 9445818464107209818288) (lf 1044946171204354122) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 783709902542848024)) (node (node (lf 97318121824393) (lf 8855419052257054507084) (lf 97318121824393) (lf 97318121824393)) (node (lf 8191291231262545068174) (lf 909804096046317580) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1056893) (lf 1080966172667043898)))) (node (node (node (node (lf 9799024772) (lf 1080983764853276707) (lf 9799024772) (lf 9799024772)) (node (lf 130304007577765) (lf 9372063014101892137072) (lf 130304007577765) (lf 130304007577765)) (node (lf 1522266157712302146) (lf 9530130446) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 3514795)) (node (node (lf 43433863536651) (lf 7600770210677578252312) (lf 43433863536651) (lf 43433863536651)) (node (lf 1499191) (lf 111061479538708) (lf 1499191) (lf 1499191)) (node (lf 16980353237) (lf 7453223280784909303834) (lf 16980353237) (lf 16980353237)) (lf 3359031)) (node (node (lf 84628054252200188107210772) (lf 8043708243428550230044) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 17114325151) (lf 1157552660871446598) (lf 17114325151) (lf 17114325151)) (node (lf 62129722466349) (lf 1071947978161930278) (lf 62129722466349) (lf 62129722466349)) (lf 3342709)) (node (node (lf 8191210140627843104910) (lf 9372080991117006307372) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 113263389532298) (lf 130851011411976) (lf 113263389532298) (lf 113263389532298)) (node (lf 66528306077785) (lf 8188231762) (lf 66528306077785) (lf 66528306077785)) (lf 1134992876326117404))) (node (node (node (lf 9731907717) (lf 6346364587667236257808) (lf 9731907717) (lf 9731907717)) (node (lf 131403519221927) (lf 891801246032773128) (lf 131403519221927) (lf 131403519221927)) (node (lf 122060287959190) (lf 693636807732150292) (lf 122060287959190) (lf 122060287959190)) (lf 3522833)) (node (node (lf 26939175854093) (lf 7896125281440327368728) (lf 26939175854093) (lf 26939175854093)) (node (lf 12416639145) (lf 10805788698) (lf 12416639145) (lf 12416639145)) (node (lf 14967070879) (lf 10335731738) (lf 14967070879) (lf 14967070879)) (lf 3195211)) (node (node (lf 10404369013426501148682) (lf 7527046288075924013086) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 2105533) (lf 10805493842) (lf 2105533) (lf 2105533)) (node (lf 69826572574799) (lf 13556990026) (lf 69826572574799) (lf 69826572574799)) (lf 3391869)) (node (node (lf 1315079681179164706) (lf 9372080992216517935150) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 130305886871693) (lf 74774978641928) (lf 130305886871693) (lf 130305886871693)) (lf 69827243499579) (lf 918828887084204067))) (node (node (node (lf 10403029131) (lf 6346391609265000529936) (lf 10403029131) (lf 10403029131)) (node (lf 3288670225) (lf 909815644810723340) (lf 3288670225) (lf 3288670225)) (node (lf 2040025) (lf 15972810772) (lf 2040025) (lf 2040025)) (lf 3277083)) (node (node (lf 10403111059) (lf 7895918118056491204636) (lf 10403111059) (lf 10403111059)) (node (lf 8389107771) (lf 1044926383820439590) (lf 8389107771) (lf 8389107771)) (node (lf 1826977) (lf 129753378816036) (lf 1826977) (lf 1826977)) (lf 3424597)) (node (node (lf 15944730714125) (lf 9371783745845017919518) (lf 15944730714125) (lf 15944730714125)) (node (lf 1468220762757849154) (lf 17247977590) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 139654017433774) (lf 15972860014) (lf 139654017433774) (lf 139654017433774)) (lf 783705504496336912)) (node (node (lf 12215189671) (lf 8043699252721969889338) (lf 12215189671) (lf 12215189671)) (node (lf 131405666967751) (lf 747674509460684812) (lf 131405666967751) (lf 131405666967751)) (lf 69827243729007) (lf 981883680853491747))) (node (node (node (lf 95118293082253) (lf 9372080975723843518480) (lf 95118293082253) (lf 95118293082253)) (node (lf 1532085) (lf 17248141326) (lf 1532085) (lf 1532085)) (node (lf 122060489179290) (lf 91269531746326) (lf 122060489179290) (lf 122060489179290)) (lf 3260711)) (node (node (lf 1252047977422454807) (lf 8043591149838238384156) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 4228341791) (lf 17248878696) (lf 4228341791) (lf 4228341791)) (node (lf 197919610052648) (lf 90168141430820) (lf 197919610052648) (lf 197919610052648)) (lf 3178857)) (node (node (lf 34636696870927) (lf 8043618178033072422952) (lf 34636696870927) (lf 34636696870927)) (node (lf 1663051) (lf 8781343808202534502408) (lf 1663051) (lf 1663051)) (node (lf 68727597867061) (lf 111058593923146) (lf 68727597867061) (lf 68727597867061)) (lf 963853888912646168)) (node (node (lf 128104984289445) (lf 9372062994310682837068) (lf 128104984289445) (lf 128104984289445)) (node (lf 5436465169) (lf 1044912086343893004) (lf 5436465169) (lf 5436465169)) (lf 2105597) (lf 1080976068271767587)))) (node (node (node (node (lf 11074117765) (lf 1117024657037197379) (lf 11074117765) (lf 11074117765)) (node (lf 846773498580074636) (lf 88520216551438) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12544308438262711230484) (lf 9530408974) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 3211529)) (node (node (lf 96217938927759) (lf 9371657641756916432920) (lf 96217938927759) (lf 96217938927759)) (node (lf 12416639143) (lf 17247944724) (lf 12416639143) (lf 12416639143)) (node (lf 16980353181) (lf 7305658335394219212826) (lf 16980353181) (lf 16980353181)) (lf 3375425)) (node (node (lf 972878685320454294) (lf 9150566931048665137180) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 499761) (lf 141300532691014) (lf 499761) (lf 499761)) (node (lf 139104396091597) (lf 127556637229126) (lf 139104396091597) (lf 139104396091597)) (lf 3309943)) (node (node (lf 270365) (lf 9297996778346138517550) (lf 270365) (lf 270365)) (node (lf 59928820162635) (lf 7453376393276635529224) (lf 59928820162635) (lf 59928820162635)) (lf 113643749955257345633878072) (lf 954849988058570782))) (node (node (node (lf 10268844169) (lf 7895891089861657165840) (lf 10268844169) (lf 10268844169)) (node (lf 855780697969049742) (lf 1157554855733985288) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8120901719) (lf 82471559544852) (lf 8120901719) (lf 8120901719)) (lf 3293461)) (node (node (lf 44531361882121) (lf 9371909843336049639448) (lf 44531361882121) (lf 44531361882121)) (node (lf 12416622745) (lf 747687708901818404) (lf 12416622745) (lf 12416622745)) (node (lf 17114587343) (lf 891797396802551834) (lf 17114587343) (lf 17114587343)) (lf 3342667)) (node (node (lf 120407060603027) (lf 8043564129339985739806) (lf 120407060603027) (lf 120407060603027)) (node (lf 1450145) (lf 141302814376040) (lf 1450145) (lf 1450145)) (node (lf 69826438094895) (lf 950354) (lf 69826438094895) (lf 69826438094895)) (lf 3506557)) (node (node (lf 98967590600869) (lf 8855364995867386429492) (lf 98967590600869) (lf 98967590600869)) (node (lf 8707854109071898132620) (lf 78074720927756) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2072701) (lf 1080958476085649452))) (node (node (node (lf 13624369291) (lf 8043492064049366286352) (lf 13624369291) (lf 13624369291)) (node (lf 11879702697) (lf 1157554856002420748) (lf 11879702697) (lf 11879702697)) (node (lf 67626072694859) (lf 108859839004692) (lf 67626072694859) (lf 67626072694859)) (lf 3473693)) (node (node (lf 46731190542357) (lf 9297870667660967264284) (lf 46731190542357) (lf 46731190542357)) (node (lf 8389107741) (lf 141298385240102) (lf 8389107741) (lf 8389107741)) (node (lf 1810593) (lf 11006853156) (lf 1810593) (lf 1810593)) (lf 3408225)) (node (node (lf 85837127663781805736280076) (lf 8043708244528061857822) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14430101703) (lf 639585919380340744) (lf 14430101703) (lf 14430101703)) (node (lf 111225898279995991730552880) (lf 999540) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 1080943082922860560)) (node (node (lf 57727112241189) (lf 8043744288718243676218) (lf 57727112241189) (lf 57727112241189)) (node (lf 113813078204559) (lf 127552744914956) (lf 113813078204559) (lf 113813078204559)) (lf 115457138711704186097745982) (lf 981884780365135907))) (node (node (node (lf 6346382602072256233604) (lf 6420169582758764707864) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1499283) (lf 88520216166414) (lf 1499283) (lf 1499283)) (node (lf 8389369947) (lf 127553416003606) (lf 8389369947) (lf 8389369947)) (lf 3457321)) (node (node (lf 100615985504407) (lf 7527109337371195686940) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228243487) (lf 15972810785) (lf 4228243487) (lf 4228243487)) (node (lf 16175145129) (lf 111061815083046) (lf 16175145129) (lf 16175145129)) (lf 3178861)) (node (node (lf 86440483642843358226989070) (lf 9372080988917983051816) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 58829174300683) (lf 91268592222216) (lf 58829174300683) (lf 58829174300683)) (node (lf 1675407239156768820) (lf 1062977062656868434) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 1116976278524944408)) (node (node (lf 6789194545579406164104) (lf 9150666037728258162766) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027448525) (lf 76974001897484) (lf 14027448525) (lf 14027448525)) (lf 3195139) (lf 1144026463994478659)))) (node (node (node (node (lf 22541666230281) (lf 1135043453861691427) (lf 22541666230281) (lf 22541666230281)) (node (lf 1062952877763625100) (lf 10805583988) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 65426781003847) (lf 909805197973864462) (lf 65426781003847) (lf 65426781003847)) (lf 3244301)) (node (node (lf 113811198828687) (lf 7527046284777389129752) (lf 113811198828687) (lf 113811198828687)) (node (lf 105015642742935) (lf 891801246972297238) (lf 105015642742935) (lf 105015642742935)) (node (lf 6376087583) (lf 747682208726433818) (lf 6376087583) (lf 6376087583)) (lf 3506497)) (node (node (lf 32437673631771) (lf 9372080982320913285148) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564861) (lf 1157554860163170378) (lf 1564861) (lf 1564861)) (node (lf 138554573168844) (lf 13288521798) (lf 138554573168844) (lf 138554573168844)) (lf 3473785)) (node (node (lf 1319069) (lf 9371873826633658515502) (lf 1319069) (lf 1319069)) (node (lf 100344827939109294114947084) (lf 909801897023062024) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1153058409375531192) (lf 1144001175226966046))) (node (node (node (lf 1138699) (lf 9371630615761105649680) (lf 1138699) (lf 1138699)) (node (lf 8781505959783715618958) (lf 88520081440780) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8120901657) (lf 11006148628) (lf 8120901657) (lf 8120901657)) (lf 3293463)) (node (node (lf 82209907429036952849055752) (lf 6346391615862070296604) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1531963) (lf 1044925284308811812) (lf 1531963) (lf 1531963)) (node (lf 778329) (lf 84670180638746) (lf 778329) (lf 778329)) (lf 3359055)) (node (node (lf 102815008776331) (lf 9371765731446508404766) (lf 102815008776331) (lf 102815008776331)) (node (lf 581699) (lf 1071986464491683948) (lf 581699) (lf 581699)) (node (lf 140203907735759) (lf 130857453863016) (lf 140203907735759) (lf 140203907735759)) (lf 3441023)) (node (node (lf 1368103) (lf 8043618185729653817398) (lf 1368103) (lf 1368103)) (node (lf 52232104534031) (lf 82472767504396) (lf 52232104534031) (lf 52232104534031)) (lf 114852675792889672658419772) (lf 918829986596020270))) (node (node (node (lf 42333143965709) (lf 7600842263873569800208) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879686289) (lf 141296640376844) (lf 11879686289) (lf 11879686289)) (node (lf 104576584825608357357961290) (lf 6051225692985136201750) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3178789)) (node (node (lf 1243039678521868309) (lf 6862963500321660567580) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 16980091067) (lf 13556596769) (lf 16980091067) (lf 16980091067)) (node (lf 2105553) (lf 909817290185850916) (lf 2105553) (lf 2105553)) (lf 3514795)) (node (node (lf 990879889489084556) (lf 9150566932148176764958) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1908935) (lf 6124994647185017716744) (lf 1908935) (lf 1908935)) (node (lf 132507192107185) (lf 108859839103046) (lf 132507192107185) (lf 132507192107185)) (lf 1143993478645571600)) (node (node (lf 97318121824421) (lf 9371927876426256826426) (lf 97318121824421) (lf 97318121824421)) (node (lf 131406606491847) (lf 9396207628) (lf 131406606491847) (lf 131406606491847)) (lf 140754602934462) (lf 1144014369366499382))) (node (node (node (lf 7527046286980775231620) (lf 7895909108658213191704) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 31339638464533) (lf 88520216494094) (lf 31339638464533) (lf 31339638464533)) (node (lf 8389369933) (lf 10067296278) (lf 8389369933) (lf 8389369933)) (lf 3391789)) (node (node (lf 118208171532435) (lf 8855274910680699322396) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819325103) (lf 2105460) (lf 12819325103) (lf 12819325103)) (node (lf 8255283307) (lf 130853024677926) (lf 8255283307) (lf 8255283307)) (lf 3408241)) (node (node (lf 86441664369572614550765582) (lf 9371783753541599313964) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 99740291179273090748661770) (lf 8707610875103090622472) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69827109511223) (lf 127551536955474) (lf 69827109511223) (lf 69827109511223)) (lf 711654507528044572)) (node (node (lf 8560118009301034123400) (lf 9372026969911710318676) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1712333) (lf 84671925010446) (lf 1712333) (lf 1712333)) (lf 3260675) (lf 1117009263874179107))))) (node (node (node (node (node (lf 1138821) (lf 1117010363385823299) (lf 1138821) (lf 1138821)) (node (lf 11068532865974057410572) (lf 9372026973210245202010) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 16174948497) (lf 747675608972312590) (lf 16174948497) (lf 16174948497)) (lf 3416479)) (node (node (lf 43432789811215) (lf 6641539518842936737816) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416622757) (lf 2105364) (lf 12416622757) (lf 12416622757)) (node (lf 16980353243) (lf 1044917583902031894) (lf 16980353243) (lf 16980353243)) (lf 3506479)) (node (node (lf 963870386419851410) (lf 8043699236229295472668) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 17114325175) (lf 2105466) (lf 17114325175) (lf 17114325175)) (node (lf 1941613) (lf 909818392381833254) (lf 1941613) (lf 1941613)) (lf 3178869)) (node (node (lf 122606218043535) (lf 8043744281021662281772) (lf 122606218043535) (lf 122606218043535)) (node (lf 120410416439435) (lf 9127477256) (lf 120410416439435) (lf 120410416439435)) (node (lf 1684415537855774774) (lf 130849669234770) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 981870486714081308))) (node (node (node (lf 1188972293469110281) (lf 5756068777307456864272) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 11142328850567662002190) (lf 141296371138568) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 122609976533143) (lf 78073110872078) (lf 122609976533143) (lf 122609976533143)) (lf 3440913)) (node (node (lf 927837191354310794) (lf 7527091320773662916632) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 8120639529) (lf 141297311449110) (lf 8120639529) (lf 8120639529)) (node (lf 14967070935) (lf 129752707727386) (lf 14967070935) (lf 14967070935)) (lf 3260743)) (node (node (lf 50031738740763) (lf 8855193846986918133790) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548473) (lf 141302814277714) (lf 1548473) (lf 1548473)) (node (lf 1957999) (lf 130855440597066) (lf 1957999) (lf 1957999)) (lf 3244411)) (node (node (lf 1351717) (lf 9150666020136072118318) (lf 1351717) (lf 1351717)) (node (lf 15906480331) (lf 1062924286098554888) (lf 15906480331) (lf 15906480331)) (lf 68727732002907) (lf 1080956277062393896))) (node (node (node (lf 5033287691) (lf 8043483056850111528976) (lf 5033287691) (lf 5033287691)) (node (lf 3288719377) (lf 9395511308) (lf 3288719377) (lf 3288719377)) (node (lf 1777877) (lf 671764) (lf 1777877) (lf 1777877)) (lf 3490073)) (node (node (lf 7674638256168252850316) (lf 7526983236581629083676) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 104466222637210) (lf 1157536166049300518) (lf 104466222637210) (lf 104466222637210)) (node (lf 1827033) (lf 111061680865316) (lf 1827033) (lf 1827033)) (lf 3293523)) (node (node (lf 8043618171440365453450) (lf 8855274911780210950174) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1745029) (lf 130852689231982) (lf 1745029) (lf 1745029)) (node (lf 139654084812974) (lf 15838642284) (lf 139654084812974) (lf 139654084812974)) (lf 684626312694005776)) (node (node (lf 100617059377319) (lf 9372026953419035902006) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912858300615) (lf 7453223273088327909388) (lf 114912858300615) (lf 114912858300615)) (lf 140754468831420) (lf 1135002771931029550))) (node (node (node (lf 112710479093899) (lf 9371864802941729341456) (lf 112710479093899) (lf 112710479093899)) (node (lf 12550856885) (lf 725162012908371982) (lf 12550856885) (lf 12550856885)) (node (lf 122060556427418) (lf 7305649325995941199894) (lf 122060556427418) (lf 122060556427418)) (lf 3162407)) (node (node (lf 47830836387863) (lf 6862972507520915324956) (lf 47830836387863) (lf 47830836387863)) (node (lf 16980091053) (lf 2105426) (lf 16980091053) (lf 16980091053)) (node (lf 66528037642281) (lf 1071946878650302500) (lf 66528037642281) (lf 66528037642281)) (lf 3260771)) (node (node (lf 17044242358287) (lf 7600842277067709333544) (lf 17044242358287) (lf 17044242358287)) (node (lf 1777801) (lf 84671522357256) (lf 1777801) (lf 1777801)) (node (lf 9445818464106941382832) (lf 1062960569982271562) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 810731499300347928)) (node (node (lf 101716168335497) (lf 9298140910026889052236) (lf 101716168335497) (lf 101716168335497)) (node (lf 8781650092566125297806) (lf 909804098328018956) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1056889) (lf 1116994970222805027)))) (node (node (node (node (lf 9463472261) (lf 1080983764853276739) (lf 9463472261) (lf 9463472261)) (node (lf 103915460010125) (lf 9372081028500401651824) (lf 103915460010125) (lf 103915460010125)) (node (lf 1522266157846519874) (lf 127552879132686) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 3547567)) (node (node (lf 9961593097067841052682) (lf 7895918115857467949080) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 65424633159703) (lf 141302814277652) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832803997) (lf 738675006787321882) (lf 14832803997) (lf 14832803997)) (lf 3408183)) (node (node (lf 84628054252200188107210760) (lf 8043735265026314502172) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 516157) (lf 1062958374515998790) (lf 516157) (lf 516157)) (node (lf 68726792233005) (lf 91267653058598) (lf 68726792233005) (lf 68726792233005)) (lf 3211639)) (node (node (lf 8191210140627843072142) (lf 7822230230848925761582) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 119860459298954) (lf 9127755784) (lf 119860459298954) (lf 119860459298954)) (node (lf 66528306077753) (lf 8188248146) (lf 66528306077753) (lf 66528306077753)) (lf 1134992876326379548))) (node (node (node (lf 92919001325701) (lf 6420151563962208682000) (lf 92919001325701) (lf 92919001325701)) (node (lf 105015105872015) (lf 909815644542287880) (lf 105015105872015) (lf 105015105872015)) (node (lf 118761685827734) (lf 10066509844) (lf 118761685827734) (lf 118761685827734)) (lf 3178773)) (node (node (lf 44531361898509) (lf 9371864807339775852568) (lf 44531361898509) (lf 44531361898509)) (node (lf 12416639129) (lf 17248239642) (lf 12416639129) (lf 12416639129)) (node (lf 14967038159) (lf 10335764506) (lf 14967038159) (lf 14967038159)) (lf 3244363)) (node (node (lf 87421711769747) (lf 8043555122140730982430) (lf 87421711769747) (lf 87421711769747)) (node (lf 1515697) (lf 17247944786) (lf 1515697) (lf 1515697)) (node (lf 69826572574767) (lf 15570108498) (lf 69826572574767) (lf 69826572574767)) (lf 3416479)) (node (node (lf 1315079681447600162) (lf 9371765743541136310324) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 15906611405) (lf 8781695088973470040072) (lf 15906611405) (lf 15906611405)) (lf 13946306041455445885018) (lf 918828887084392492))) (node (node (node (lf 13624254603) (lf 6862900443329807499280) (lf 13624254603) (lf 13624254603)) (node (lf 7583703081) (lf 88520081948684) (lf 7583703081) (lf 7583703081)) (node (lf 1777817) (lf 950292) (lf 1777817) (lf 1777817)) (lf 3375389)) (node (node (lf 1237139) (lf 8043492070646436053020) (lf 1237139) (lf 1237139)) (node (lf 8389107765) (lf 1157552658723962918) (lf 8389107765) (lf 8389107765)) (node (lf 1810649) (lf 130852890460196) (lf 1810649) (lf 1810649)) (lf 3490139)) (node (node (lf 33537051025421) (lf 7896125284738862252062) (lf 33537051025421) (lf 33537051025421)) (node (lf 179225630400578) (lf 6124949611188743929864) (lf 179225630400578) (lf 179225630400578)) (node (lf 1974385) (lf 15972876398) (lf 1974385) (lf 1974385)) (lf 918813493921603600)) (node (node (lf 12215238823) (lf 9371864826031473524794) (lf 12215238823) (lf 12215238823)) (node (lf 114912858267791) (lf 108861046964236) (lf 114912858267791) (lf 114912858267791)) (lf 69827243663423) (lf 1116991671687872547))) (node (node (node (lf 112710479126669) (lf 5829873772398985314328) (lf 112710479126669) (lf 112710479126669)) (node (lf 1482899) (lf 891801246435426318) (lf 1482899) (lf 1482899)) (node (lf 1810525) (lf 108861718052886) (lf 1810525) (lf 1810525)) (lf 3309863)) (node (node (lf 1252047979033067543) (lf 6863008536317934354460) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8523341883) (lf 15838576673) (lf 8523341883) (lf 8523341883)) (node (lf 197920146923560) (lf 90168141709348) (lf 197920146923560) (lf 197920146923560)) (lf 3211625)) (node (node (lf 52228882915343) (lf 9371864816135868874792) (lf 52228882915343) (lf 52228882915343)) (node (lf 58829174317131) (lf 693629117190586376) (lf 58829174317131) (lf 58829174317131)) (node (lf 66528305913909) (lf 111058862358602) (lf 66528305913909) (lf 66528305913909)) (lf 981868287690563608)) (node (node (lf 101716168319113) (lf 9372081008709192351820) (lf 101716168319113) (lf 101716168319113)) (node (lf 7583965261) (lf 1062926485121810444) (lf 7583965261) (lf 7583965261)) (lf 2105593) (lf 1080976068271767619)))) (node (node (node (node (lf 1155205) (lf 1135039055815114787) (lf 1155205) (lf 1155205)) (node (lf 1062952877965025444) (lf 2105377) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14765719765) (lf 9530425358) (lf 14765719765) (lf 14765719765)) (lf 3260681)) (node (node (lf 113811198713999) (lf 6346436649659320827928) (lf 113811198713999) (lf 113811198713999)) (node (lf 101717107859607) (lf 17247977492) (lf 101717107859607) (lf 101717107859607)) (node (lf 6376087639) (lf 7453232287984164061210) (lf 6376087639) (lf 6376087639)) (lf 3408193)) (node (node (lf 7969822190145161576584) (lf 9298140883638609985564) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 466993) (lf 108862456676422) (lf 466993) (lf 466993)) (node (lf 139104396091565) (lf 129755660517446) (lf 139104396091565) (lf 139104396091565)) (lf 3408249)) (node (node (lf 270361) (lf 9371783754641110941742) (lf 270361) (lf 270361)) (node (lf 59929625469003) (lf 891787500795248648) (lf 59929625469003) (lf 59929625469003)) (lf 140754200363224) (lf 981871586225709086))) (node (node (node (lf 11342585993) (lf 8043465042451602014224) (lf 11342585993) (lf 11342585993)) (node (lf 1071961176731410598) (lf 141296371925000) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5973401625) (lf 747682203089190932) (lf 5973401625) (lf 5973401625)) (lf 3162391)) (node (node (lf 82208726765350394861289480) (lf 9372026936926361485336) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16711622837) (lf 11006148641) (lf 16711622837) (lf 16711622837)) (node (lf 14966972575) (lf 8781559990880253329434) (lf 14966972575) (lf 14966972575)) (lf 3391821)) (node (node (lf 102814874558603) (lf 8043591150937750011934) (lf 102814874558603) (lf 102814874558603)) (node (lf 2105521) (lf 141302814392424) (lf 2105521) (lf 2105521)) (node (lf 13503584177088541573166) (lf 966738) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3539325)) (node (node (lf 94569275629700) (lf 8043744285419708792884) (lf 94569275629700) (lf 94569275629700)) (node (lf 1695823) (lf 7453124193896525578252) (lf 1695823) (lf 1695823)) (lf 68727732084845) (lf 1135001672419213347))) (node (node (node (lf 1155085) (lf 7600833256674315042832) (lf 1155085) (lf 1155085)) (node (lf 11879702673) (lf 1071945231396356108) (lf 11879702673) (lf 11879702673)) (node (lf 50033349713947) (lf 111056177938452) (lf 50033349713947) (lf 50033349713947)) (lf 3359007)) (node (node (lf 46732801155093) (lf 9371657643955939688476) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685107381) (lf 13288128545) (lf 12685107381) (lf 12685107381)) (node (lf 1777873) (lf 7453376408669798318116) (lf 1777873) (lf 1777873)) (lf 3440993)) (node (node (lf 85837127663781805736230924) (lf 8043735266125826129950) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14362984647) (lf 9126969352) (lf 14362984647) (lf 14362984647)) (node (lf 111225898279994892218925104) (lf 999542) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 1116971880478695440)) (node (node (lf 57727112241161) (lf 8855419042361449857082) (lf 57727112241161) (lf 57727112241161)) (node (lf 131406606491851) (lf 129751768203276) (lf 131406606491851) (lf 131406606491851)) (lf 115457138711701987074490430) (lf 1116992771199516707))) (node (node (node (lf 7526974222789667537028) (lf 6715317487938654404632) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1532051) (lf 1157552657113350158) (lf 1532051) (lf 1532051)) (node (lf 6241869853) (lf 129752439291926) (lf 6241869853) (lf 6241869853)) (lf 3506473)) (node (node (lf 118208171548823) (lf 7600896313666168111132) (lf 118208171548823) (lf 118208171548823)) (node (lf 8523341871) (lf 15973228654) (lf 8523341871) (lf 8523341871)) (node (lf 16712016041) (lf 11140743206) (lf 16712016041) (lf 16712016041)) (lf 3211631)) (node (node (lf 86441664234464075638292494) (lf 9371765739143089799212) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 58829979607051) (lf 7305658325498614562824) (lf 58829979607051) (lf 58829979607051)) (node (lf 1675405039931916340) (lf 1071984262045827154) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 1134990677302861848)) (node (node (lf 8560118009301034123428) (lf 9298239990318203011150) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1712335) (lf 9529622542) (lf 1712335) (lf 1712335)) (lf 3219847) (lf 1080977167783411747)))) (node (node (node (node (lf 1188972293469110281) (lf 1135043453861691459) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 8707709976289488437388) (lf 10805583994) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 47834326425623) (lf 909805198242299918) (lf 47834326425623) (lf 47834326425623)) (lf 3162383)) (node (node (lf 783713206245908618) (lf 7895981166252251250712) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 3825655833) (lf 909815645481811990) (lf 3825655833) (lf 3825655833)) (node (lf 8523604055) (lf 108861986488346) (lf 8523604055) (lf 8523604055)) (lf 3522881)) (node (node (lf 50029859676187) (lf 6346436652957855711262) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564857) (lf 1157555959674814538) (lf 1564857) (lf 1564857)) (node (lf 138554573168812) (lf 13288554566) (lf 138554573168812) (lf 138554573168812)) (lf 3506553)) (node (node (lf 1319065) (lf 9150539919346505515054) (lf 1319065) (lf 1319065)) (node (lf 12249124504285802504204) (lf 8560199052099731406856) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 1153058409375531192) (lf 774711499381112872))) (node (node (node (lf 1006739467) (lf 5829873768000938803216) (lf 1006739467) (lf 1006739467)) (node (lf 1071961176664227982) (lf 141296639574028) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14564384981) (lf 909817289648668692) (lf 14564384981) (lf 14564384981)) (lf 3326231)) (node (node (lf 79724190736521) (lf 6420178592157042720796) (lf 79724190736521) (lf 79724190736521)) (node (lf 67624193450011) (lf 1157552658589745188) (lf 67624193450011) (lf 67624193450011)) (node (lf 778321) (lf 1044919783730774042) (lf 778321) (lf 778321)) (lf 3162451)) (node (node (lf 6862900449933387776138) (lf 7527109338470707314718) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 614467) (lf 1157555961956515948) (lf 614467) (lf 614467)) (node (lf 140203907735727) (lf 15570206824) (lf 140203907735727) (lf 140203907735727)) (lf 3473791)) (node (node (lf 10846928735012546469922) (lf 9371864823832450269238) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 61028197556239) (lf 6051225687487578062860) (lf 61028197556239) (lf 61028197556239)) (lf 114852675792889672658288700) (lf 963865983540813870))) (node (node (node (lf 42334217707533) (lf 9371765723749927010320) (lf 42334217707533) (lf 42334217707533)) (node (lf 16174686381) (lf 88520082276364) (lf 16174686381) (lf 16174686381)) (node (lf 121510733373595) (lf 84672461881366) (lf 121510733373595) (lf 121510733373595)) (lf 3195173)) (node (node (lf 1243039680132481045) (lf 7600833263271384809500) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12685058221) (lf 13557309514) (lf 12685058221) (lf 12685058221)) (node (lf 1712289) (lf 909817292467552292) (lf 1712289) (lf 1712289)) (lf 3539297)) (node (node (lf 990895282853224602) (lf 9298140884738121613342) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1630345) (lf 82472499068936) (lf 1630345) (lf 1630345)) (node (lf 132507192074417) (lf 1044943973389238342) (lf 132507192074417) (lf 132507192074417)) (lf 702645107102547992)) (node (node (lf 101716168335525) (lf 9372026955618059157562) (lf 101716168335525) (lf 101716168335525)) (node (lf 122609439662223) (lf 9396240396) (lf 122609439662223) (lf 122609439662223)) (lf 1153061708313116862) (lf 927843783054745658))) (node (node (node (lf 7527046286980976582788) (lf 8043483061248158040088) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 33538661720085) (lf 141297310679060) (lf 33538661720085) (lf 33538661720085)) (node (lf 6241755165) (lf 10067329046) (lf 6241755165) (lf 6241755165)) (lf 3457325)) (node (node (lf 118209782210711) (lf 9150422815860589019164) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819325087) (lf 966689) (lf 12819325087) (lf 12819325087)) (node (lf 7315742795) (lf 11141021734) (lf 7315742795) (lf 7315742795)) (lf 3457393)) (node (node (lf 87421577519247) (lf 7600977387255553949740) (lf 87421577519247) (lf 87421577519247)) (node (lf 99740291233316286277107722) (lf 8781397851398063046664) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 66528440148023) (lf 1071986461069115474) (lf 66528440148023) (lf 66528440148023)) (lf 837755297094647836)) (node (node (lf 8560118009301034107016) (lf 9372081013107238862932) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 16174948557) (lf 693632415859687438) (lf 16174948557) (lf 16174948557)) (lf 3293443) (lf 1135023662652096547))))))
set_option maxRecDepth 524288 in
private def p24903 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17b44f782cf0be227ac1f9825103322d0402b81a70bc2132c19c8325050a1a2430386250c821a5c05c810d063602040718173031e254a5a0ce29066e0cb410d85eb0bde27b42f889eb1682139c4b78e3710ce38a42f689ef09a60ce419689830a16295402d8e349c6f137419c8337006e032a71ac16312112d0671a85eb0bde17c42698339065a058c48484f90bd62d044d98e351c5217b44f785f113d6137419c8337036206cc0f989830196052c4334e338be217bc0f184f8968338a42f785eb13da17b44f7856d168217ac2f689ef1c5217c44f58337065a38ca71ac32d1c520cdc2f585f113d617b44f78b331c67142c10d89828dc31b842714d9989c636641be4e2b8bde17ac4f685ed13de0ccc196856d051626ca4f4c6510e5e19024e4c60b0dfd271e08c88ae937f0ccc196828a935f17ac2f689ef09a6132c1968325058e11a44e785a913d125de19b832d042d052e0a582010a16016c03f8a5492d7003c006493d80320032479c1a7051522a60d8821690bf136419c83331b56045204bc0cf1ba1025626e88a90036136404a836b09ca17ac2f889c71c5626fc1f785ed1396142423e85ef13921784199832d11e6015c1cf86b70d72181c30586fd0e66155c18a824b049e170c4bb896b0ada38da04ace330bd617c44e385ed139638ac4df850914360fbc23e88a9003617bc4e485e1066e0ccc192835d1666139c4b581fd039e23cc02b839f135e1adc30386250daa1bf4261809510be094471a80b8812b17ac26e8339066e032404b8095127923ce2f58e2b137e22a400d84dd06720cdc06588f310bd270e066800c935f22a400d85eb0bde272426c8339066610f471c48a99c6617ac2f789c90be2271c2f689cb066e0ccc4e184e509ce25ac4548a3503fe142c4bb81b1135e15b451b48a98bd617c44e385ef1392270c273896b0bda272c7248039006e22a442f819707e638ac4df847d0a1223cc02b80bd0c4a181c35b839e91e717ac2f889c70bda272c2848e3314aa01745a488f29c8b015400649c39c8a17ac2f789c9138617b44e5856b146e17ac2f789c9138617b44e5856b06d22cd2724c24f04a225ac01b885e9c8f136419c83330231391671985eb0be2271c2f689cb068626fc2848a3506d22cca721c25107e6155a720c2cf0b8538fe01c81189c7b0b5424085950b861c5c71dc72f0e5938e608c88a89c6f38c44d74e358aa60204293823a9c6717c42f6851d1c570d0c2f685eb139617bc71589c89c6306c414546498c1e1922717c0330019270654a858b151d24f64e084a3127938b6068800c9c57270c2b58afc9693134c19c832d02c52c6658c83b91691052602881489c5317c42f6851c9c4f05fc0a04ddb8cce184e39186128ce319c46ed83509c4b01440064e23850206ba710c5eb096a138270fc2ff027a06322cfc4f30b3d238e70f82cd0592238a70fc8dd05a62402703c4cb0bd6381a09bc32509960632099c1370266003270ec19d02bd386e170819d026a057a70cc2530435051622384168287051400581429c130fdc2548e131c1213841c18e17888e0d222b4c5f1080615a270ac5f10ad1384e2418485069138461c183e49c1f1a5c18d4e0d8aa214e2704c3f71c1213826fdcdfb0635382e0d881fe9c130d6c1f24e078a8e0fa2702c04d00e9380e30786de8e33182438c4e018e5e19f236dc72f0d95183630686db098537fe1698dfd88fa143c104839f0d021aee36e86ba9bf71a5439cc73b0e7137e61c184648c731c9431c4ce399da115c671412d825a1b0c325c7110c95291627b859e9487096c16f81b1148a290c19d4df784b60b7c0d882149beb067c6f784d906751a2e0ab82850ca61c6c3454189833606226f9c19b033e22026f8cac3158a0cea6e3cdc70c712a1e5428a870675045e0cf844f022d37be0cf81169bdb1abc3614deb9bd61a92335c66b1bd71c4431145d78bc6175a6f4c31b0dfe1c0434d47278e221c9a35ec73b0d791bd639186f49bcf19a40e046e38dc6138a6f2c66d0c771bec31d4de38be217b42f589fb0a5e27da6f0c4d3099603442334ddf88b23732354c6d10d51181630286709bbb19c41a98ddb8c0a1aaa6ecc3411b95188639286209baf06946d14dd5867a06942f885ef09f207441a781c11ba71aa4368866e8bfb17f40024dd1802600326e6c3411b99373e2f885eb0a89373620e8dcb86a6103c6e4c6a31b8f1c9436046af8e221aba2f9c5f30009199630286649b8b17c42f68b449b87005c1d483489b8317c42f68337065a013c00b83a90a3a085c03e440d86821032317c7230c5d1b1e36886c68dcf1b9c2714571868215c46dfc4e3081a1b9e37386c58df61b12334c4e30cd21c943714b45874e147258acb4507722c526dec017001927861dc855113c103860a680e09b771b9c271465d8e4619726dcc33f09fe17ea6cccd990d5d17e638885f89b6f140c5704db59b3a0e02359c6d10d6536ce00b8da68bf70dfc35785fb1b6317e40024d9d9b3a1aba6d7cd9f0d5936b619f84e28bef17dc334460189c61ba42ffc6010bfe00124d1c33f0be217ac4d189a50a5a0e026d5c0cf001936a60078da7809600326d2c3531b471a8c2fbc5f70beb17d40024da18dc6367e39286a29b3b17ec6cdc6e509c5366638886e49b2f1c943344d95867a0cfc5844d93834a2b120e2c1a50389) (q (ReplayFast.packedGroup 6 0xc62f585ef0be2283401882a701ee25ca018c5eb0be202b44dc80af14061a5c0ca85ed0bd617c450782d50bc204d418d86d509b20ce4199811900620ce419984d90232217c2f585ef0be2283421a85ed141e12040ca81330bc21374265809512c6128417a84c313520fc41f6820913f2026c1c2835f07c902562f885eb09960ce407a809505d20bc44ef89a90132387a07bc3390666136471f40af8bd617c434b85ed141e0b540ca85ef141a178407b80f912c6025415082f30636136419c8333015e046209ac1330be217ac126824912e637dc4c540af8be217ac01a803910d609344b940ad8d2e196432085ed0bd617c450782d5032a04cc2f78a0d0bc2137419c8337054604d445b80af097a10d4501886701ee03e44b1809505e60c6c0be8081018e21ac09b85f10bd613641998313049a02b44b9817d0072258c07b8dee826f17ac2f885ef141a02bc21a8a03097a190409a88b705461a5c32c85ed141e0b540ca81330bc2290407b80f912c60254179831b02fa0934058897300722882057c5eb0be217bc5068641026a22dc312819509b20ce4199813701b204644fe801b015e00d4435817902ea02f20bcc13307e205de1a1820882eb17c42f5824d007225ca057c339066617ac2f885ef141a190409a88b709b204dc08a82a30bda283c2b685e10e2e164434b865905aa065409984dd066e05340578a0301ee03e44b1809505e605d418d8081015a05e2057c6d50cb217b42f585f1141e12040ca81330bde28342f084dd06720cdc2bf809501ea258c25084c302ee02040578179818e21aa09bc5eb0bde17c450685ed141e15b454941358546065421e80d3021904ce2f685eb0be2283c2f78a0d00ae04dc45b8197087a0aa445789b91212260c48480170bd617c41258963026e22dc0cb84d306720cb40af811b009a04cc167800d13be1cac09a82ed0c22281c32b849d02f10b3e2f685eb0be2283c2f78a0d115e26e42b682cf002e17840268133001a277c09a8a0708ea16a42df4977832e12040698156921317c42f58137116e092c4b180e71406038c26c84cb085922be00b85eb0be2092c4b18137116e24244bb800d019e09a44578aa692ef17ac2f884d306720cb4025804d009e057c4bb891a9383270454946758e0219d24d9c0cd009a0032321c71b0c85092e1258dbd135f132c19c8325019e03440c5498392361204069815713d2043234cc6990635254e51b810b1525092e19c804b049522be07280948e7717c42f584dd1c0e152a327c197022202f4141c6430e36189a0aac3a907c904de43380cf115e219c07180570be217ac26984cb06720034025804d009e0a0c09b891b12c61cec04a80f9140612844b785ed0bd617c450782d509020654196832502aa193c308865702f20bb416389de8e7717b42f585f1141e0b54240819509a6132c179873b02aa193c308865702f212744a9473b8bd617c426984cb12dd1a3639d868c92ef17ac2f88339026e258c26984cb156625be08f895388d2281a484c5eb0be217b450785ef141a1364269856b082e27f2457c4d906720ccc00781188507134c19c832d0505219e19c833309b20452387c6dd0c8d1b5e029800c8d1717c42f582330a8d1a2607c8dee82af0b540ab467d8ada390233dc3370666382a0a5c4e7029518b6261860f8c861c6c36b460b8c1618a22dec73b0cad0d36392870e8497013409b40798be217b42f580790496283a169c0cb10d5092e286898c80f317c42f585090a1e262a036c06d1c5217ac2f889eb0bda27bc03c850b12ee260a0b9cb2108aa2d2a03cc07906d20824125806d1c52134c19c832d05a6033c0068977009a057c0b942d39c5228d42f5833706660cb41928aa51bea22bc0858a90850b183c316424b802e082619b806d0bd638a42f689ef0be227ac196821f1306142c579414b803a28ca03cc06d00f238a44bb407980da38a42f585ef13da17b44f785f113d60cdc19989830a162ccc273896f03fe006c01b803310ce052c4848b490be217ac4f5886707e638a42f689ef1306142c50d82d3049601b42f0805700f238ac05e804f009a18944d786070e5a16f2097c34d1b42138a036c5ef0bd627b42f889eb00da25bc2738aed0bde17c427c806d9682015c0d385eb0bda27bc2f889eb00da006c01b8867033209441f980bd0c4a181c33e812f136606c44c1850b05a60822097c5eb00da00e4457803710ce17bc4f685ed13de15b4097406d8bd617bc4f685ed13de1364269806d0ad6105c4f1417389ba0ce419b807f00fa012c064406d9682005402b81a70bde17ac4f685ed13de137426c8339066e0ccc0b988670192012c036890900fa120416a81b113660a8c14280d3138d0a160ca868a80db137419b8339019202045a08057034e38a42f585ed13de17c44f585e109b2134c199832d00da260c125850b05a6286c51a82090cf619fc308860b0cae1ccc08c8a9102be170c457810b023612ec552817702fe254a0b9cb41002a134c19c832d015205cc0d8807f00f20a0e026815e82e717ac26c8339066626cc4e3812f8bde17ac4f682a30bda27bc1678b41002a069c2698339065a05cc069890902be013409786070d120a0a097c5ef0bd627b415185ed13de0b3c2f889eb04a206642f08697063604cc00689cf025e0bb44a941738bde17ac4f6843d0546) (ReplayFast.packedGroup 6 0x58c167891d01aa034c4ff89bb016a01741a189ee816b17b42f58333064a288400e89750686290c05a40c78bda17ac19c84dd09b2134c19b8333065a031c064886d02ae04640b188b9123a0b3c06a815513fe0d0c1b589ef1c6601740bc80b50e7638a470c42cf947e289c0558a6482af17b42f5833909960c940ab82cf12c90b4e1d4804f00ed055e2f685eb02ae137419b8339018e032443684d909960ccc08c88b9002e0dac169801d12ea0a845328a8b010a021c4fd8dd507ca2a047198dc085a7031c2f585ed09ba0cdc19c80c902ae13642f78333023222e41b580170be2289c15084f8859f063c0c680171365055e00b81338672134c196815f009a38b2063c5ed0bd617bc50880310672136426583250036031c2738975049e00e401b88b910da065c154843d07e604cc05e86290e02191408780e3031e25940738156854317b42f58333065a247406a80d313fe26ec1a1828b036201fa099c5eb0bda00c42f78a11018e139c4ba803710da00e445c824f00360ce4269832d00ae0a840f081790a4e04cc0b1891d00b6034c4c681b1137504ce02b803107e617b42f585ef142222e421e82a9032e178408886470dba1c0c2a98b49123a04cc02e898d13de06c41a189bb13fe15bc54942a180ae00c42f585ed0bde284406384e712ea00e445c84e502aa092e2f685eb0bde270450841558bda17ac19c84d306660cb40b1828b123a034c4dd40c786d2093c01885ed0bd6178419c84dd09960cdc53b8b0d04960a842aa83f307d60fbc43689fb13de055406342a1966a093c00d85ed0bd617bc5088333065a1bfc38287010d4219e415088b9007225d415381db034e0a8e547828b050226ea150c6450e3a286458685ed0bd617bc50885e109b2132c154843d0b26043c21180e302ad093e01885ed0bd6093c1288975006e21b2125c5ed0bd61374265852707820fa44fd417989ba132c19b832502f108264dd856f13fd05e61f4823d0bda17ac4fd8031135a14c42f685eb13f617c44d6854b011229e20bbc6dd0c5505d612883f30171055e2188a0482a7013400b8e2c826f052c4ba4135868627fa05ac5f10bda02d40364133806217b42f5850b00b62472056c0ad1232240c09388d6815b02b44a6811f13b902565298ab1029a2a3a03cc5f10bda01b42928079012903de6f48556815b048c08e8960812b17ac19b832d14aa086c04a884900c2216a04ac05d00be2392018c5f10bd6134c19c832d026600c40b1891a806304cc2f585f109ba0ce419b8333065a0c9401880e3012a032c6fa886b116e02b4036805d1442042c51f40b58a4a01e452a40ad8bd617bc2f88a0d0bda283c05685eb0be20cdc192832d066600c407180951bea254c45b40958bd617c400d809513fa02be26c84d3082d025604a803101c617ac2f884d309960ce419280af0236062c4b78962815f17ac2f785f1141a17b4507803101c60b5424084d906720ccc07b8439032a0aa406a811113d2054a04ac095015e17c42f580b5140e01546f08dd0812b17c42f580b5140e37842f885eb015e046c04a813513f902562f585ef0be2283419b8325065a0ccc01880e31bea22dc21e85ed141e0b5424081950ad603540a980950ca504d60578055026902d601880e30bd617c426c84cb06720c9405a8499093a125c4fc89631406063c1ea842a816b02bc02a811b0062038c2f885eb09b20ce419980d1022a02d445b80d513fa04d61a3800c816b00c407181330be217ac26c83390666045451f88b70bd617bc2f88a0d055210f42f68a0f05aa12040ca81330bc2137419c833702a6194430386410daa0444261801b016a0b4a057c5eb0be200c4071833909b20ccc05780f7822a22da057c5eb0be20c94265803101c60ce40c5896309b2039c2168a02812b18243668414806317b42f585f1141e12042f78a0d0bc20ccc19680310c0e1cb404a80af0a0e19f414589b8815f04cc52580af0bd617c4099832d066e025410f898b040a2aea057c5eb0be2025401886070e5a17b450784810bde28342f0867d137e26e204ac5ed0be2025428e85f10bd617b450785ef141a0b5401886070e5a12042f080950a0e170c056c56b0159025604a80110062181c36585ed0bd617c45078481026617bc5068337065a02bc1a189fd0ad610e420a80d5116e00e410d81b6815f01b40998337065a02bc07b8a54815f04cc2f885eb066e0cb403080ae81ef086c03c40af8436262a04dc051138502562f585f10bda283c0188607013617bc506856d012a26e2056c34313f902562f885eb012a27f426e8337067204cc065886b0d6e17b4507848109b20ccc08c88b7068601b402e83f1015a0e7a04dc5f10bd600c4303809513fa137419b83390266032c435872d0ca217b450782d50902178426c83330b86026c08c88b701a626e41a1806d00ba02b603c8a21036200744b9409b8bd617c426e8337067204cc065886b0bda283c240819502ae01740bb40958bd617c436585ed141e12042f78a0d0ad610e420a85f10bd6136419c833301aa046445b40318bda17ac2f88a0f05aa065409985ef141a137419c83370c8202b44dc8031116e10f4154810f021a006c06a80cb13fa21ac00e8973137e069c0d8898b00b609241a1806d07e237f2018c4d906720ccc08a81330bd617c426e8339066e00c443580350195))) (q (ReplayFast.packedGroup 6 0x1a862f28e3c816b179405a467d8bce19f22cfc5ef0b3d1a4e2f78a448b2b179c2ca45d38bc6174a2eac5e30ba917462f185d0816f066405b41ab834606aa1a8c33d06a106b60d181ac817b066405e40b9833202e22abc5e90aad04460cb8110821b065c086410f832e043a2dfc5e50b7d170e2f285c28b8317942e0437d867e0df21bfc33f06fd0dee19f837a86f30cfc1bc4381867e0e022a9c5e90aa51a0e35086828cb71b7432d40058d26001231fc6930c7d186e349861a8c7b1b4431e46358da218d230cc6d10c311ae638086b88d0b1c04342467f8e0219fa35bc72f0d6d1a4639786908da71bec384464d8df61932319c6fb0c651876388861c8d9f1c9437746158e4a1852366c7230e0d1b2e39186ec89c71ba427144c38dbe130a352c6d909851a7636a84c28d371b4c261431b8d3a0c6a301c69b06350016301800488bb179424d85a308ea1172205c3410815103e1a0840e82f7064c0bd40bb833202ea0e1c1a5038506fe0d281be838306940e04353867a0d4a0bec19302f9191e2808646829712a40a540f98bda03e2169c01705a505d60cc81748d4717a4721469f8346388a34bc2091bc5032e0d080ca818b068406240c38342030a064c1a1019105760ce815c831f066c0c7418b8336062a2b3c5f10acd15962f885648ac717c42b14119833e046208ac19f022916762f7859c8b3717bc2cd45998bde16622cbc5ef0b2d06360cd818c8bbf17ac2ef45dd8bd617722edc5eb0bb517662f585d88b9717b42e545c98bda17222e3c5ed0b8d17162f685c480e3067c03846958912386a339c71b0ce519ee18d84c31c061a7a33cc695063519c618d86a10d3d19a60bf80a08caf0f841ab4149819a05fc0a446538a0a13f4692464789f6352a19cc051067108fe19e841d0c8d08e611c8321047d194628184fb1639191e22a8dca8c5714042828b1e8c53003c4d9434f9b460d3a049c045012518962c585848c471bec38941af834606ba308c6fb0e5118263048b008c0f0cb419282c68bf3181c2fc8b108c1f2b141128af88c132b9c20e8ada8c0f0efc1e08b088bf30eec58f45938e4a1a8c2c8c33d069d155626984cb08c514ee27d8dba88bb11742e986cf0dba1d0229ac33d1bba071221ac4350d4912f638886f88943115c6e644358e221be429d43fd8536041a1f7c0cd02fe041a1f5c33d1b490e16373840e868f19a40e1433982fe029a167c7250ded0a9e37584e2854716b42d4803285431734134c5eb006626942d48996849f168c4bd424b92f216944c442098a6a14c401841638dca36b20b0c1a51bcd057e04380891269055e4f389e50a1626020aac4e31b420d3a049c167012600142fc862282970fd4708413587fa121427041338bd2155207cc48d0b91031e0ce8162816b0b542e0407181f20abc03840af898a13241da40998656135419c85ca80f30aa421e84c30c1e0432038c445022900ce05a80810bda17ac01885e10672137426c84d3066e0ccc196803309ca0264038804b00a2014c0b0891d032a0da4065886d00f2141c72187030dba18ac0ba805d13de02bc08c88b901aa04d203cc4dd09a60cdc196821b076a01e2057c0b5013201c40258a3f152617b42f584d300a20cb419c8161123a17bc50884dd09b20cdc19980cb0232289c43688b9003a017402d897513de26341a18df7041102662f685eb0bde284419c84d909a60ccc1968013002e00640b1828b023224744dd88b901a62a4c2b7834713fd01c6038800c812b19c40e1407180e200cc2f685eb0bde284419c84d906662a4c1b48119117202bc4ff856f137609a406789af139629fc072896480e300cc2f685eb067213642698333065a0da408c88b9015e27fc06a891d0266058a019c0b5010217b42f585ef142200c419c84dd09b2134c1968071012a02bc4ff84390132139c4ba836b006e00cc01c801b049e003443688b903320fcc05d82a90c521c04322811101aa2474068815e81332a3c2f585ed015e27fc59a8413164d025603880b5010217b42f585ef142200c419c84dd09b2134c196804b00a2058448e8195012a139c4ba836b006e006c127803910da22e41f982a9087a02ec31487010c8a044406a80d302aa27fc4dd8343036201e204ac5ed0bd6134c05a804b065a0ce40288161012a2472038c5eb0bda0d7c063801906721364269832d00e2002c068885f082e092c0af88b913fe035448e407186be0ccc19b85eb0bda17bc508803100e2139c4ba80b5018e006419c84dd09b2134c1968db3001a032c0288161123a046412588b901aa034c4ff8157137501c61af80c7003217b42f58337066601c44ba81fd146602d42f685eb067213641998a8f023222e40858aa3019e0a6c00681010132073a038c0c7003217b42f585ef142200c419c84dd09a60cdc0e881b71c8e22e40a5886d019601c40bcc1450691031e2f685eb0bde28440188337066607fc4ba84e702f102d6063835d016a031c2f685eb0bde28440188337066605e4273897506be07fa0bccb35157e17b42f58333065a0a8a0abc3430cf601e209bc2a703b502d606385ed0bd60ce426e8337016a21b41af80c8816b031c1af80c7016a005409b835d049504de2f685eb06720ccc26c8119117202a406385ef142200c4099835d054204da05ac5eb0bda0ce419984d9023222e40d384d3065a) (q (ReplayFast.packedGroup 6 0x55a4a6c5b715e51fde14d81008ca319740d645e182e613fc3288b3e8b1f01241c0424f82e617b419b832d064a0e3c02a804f058e086c12582a3049d00c60188509006516362a887b487fb014c0534397819e0ff21c2c42107090e562d1894c848b013c1d4838c82f317c42f582450a8a2b6c1ca8ae10dea13fc6ca83b702f20e4c4ce800102a905e600b84d302f10e5612286f515c2373c1db8adb09fe0e54525804313390e561cc8a4a848b137426583e315fa2b8437a8d9513562b6c57c8397072a13fc0b985f10bde17b42f08337065a15441dc80310fee27d44fb858f0b1a143c2b685bb130a26d46cd86e3042e06c425e8d9f12e23834472824505ee127c50b867a935717c44d58adb13c22be24d5cadb0be217bc2f68af90aa20ee44fa89f70ad60d0c4f8412f8af604ba4d3c03d00192696008858293431064207499988aa2b9a37ac17315e5144e37a85128b0707840db417382e608842f885ed066e0cb4192858306ba147c28e83b3042a38cc11b8dcf076e266456d499f850206b22c1c58315d9264630286f28b07160c58345fb867e17ea2c1cb0115fa37145708505067e05cc2f885ef0bda17ac26e84cb0b16160c2e68af90a8a0edc4c8823307ca29b41aa8047133e201440e85810b4a1f5c13987e6933f371457085050be217b40b183930a3926461db8337064a08d46c983e109c61ab456d45838b163714570833f02e617c42f785eb066e0c944108dbb09c61b8c31186a90d9e160c277828d03a226442a283b7039a08d41f0859115b5264619b8325039a08da4c7ca3315f125a639d83528da317c42f58337064a08dc11a83db0a891ace2f885eb07a61512356c6a90b2118ae07d818a805b00b406545559c761a72134c455081d05ce2aa85f10bda0cdc196851d0a3e0e4c508817304122bf413481cf051a0e9c1ae83b3042a36dc00c8275001a00f4570837d0d5a0d345808a3315da162c2c1426995fa28442f685f10a3a155450385ef0bd6134c26583a706ba118c315826915a22b3c5638ad51596162c2e68455141118ae281862b164909a62f685f10a3a0e9c570833f0bda17c428e83b3142205cc1048393034a138c359837d0086292a0b9c5ef0bd605cc0e786d1006626ac1348afc8da32bf42f685f10a3a05cc0e78a110bde09ac51a8343144e104c4c742698ada09ac4c841738bde17ac36889ab0062155419b833302e60d741348b3682e71b442f685f10a3a15541d3835d02e509a627389c112d105ce2f584d30996118c4d2826902e62caa134c5ef0bd626ac019856d0b16264459d826d04d11b4650885ed0be214741c98555146a0d043688ad5169a2d2c1d3835d076606945928b3b14c2140c2c58043134e3662368ca11146a0d042f685f10a3a134c26585010b9a2b441d383b3034a2c8c2318a5d08aa010c27186b30da1019601f8064931f267c4d0856d131d28d659785cd166128ce58385cd1601289e54b85cd152914a629484e2944306ac50dc65f1433365c0e149f38d9e13ba2fbc5f7038526761be85930d59266e55d81a302a9266619b8333065a0c946ea8df08ff30efc1dc8a708c1f0cdc199832d064a2b6c5368df10c1e375230dc61b0d5515566e28ae1140e2be42aa83b915b51a5e0f081ca8aab266426e8a07099637141f185031b2a2b6c58385eb0aaa1fe40aa45558d2e17c429785a30aaa27ca4ccc4dd140e132c6e283e3160e17b44cd85eb133a168c2aa8998934f08242f885ef0bd6269c29689aa9423281c57c4a0f809e0eb41c64a0d866e0ccc19683251be1281e2f885eb0a8d173e12883f305aa12040ca87350e0617042e185530aae163c2e7831a940b0ac42ce4a0385ca086a4ffc2590ac927f611c823b04aa07324fdc309031927e601c82b9023114462a886f50a2127be05380a113db095c06549eb8d8e103a38ec2210e3927a620e835293cf0404222811893cb38ec70749e38842102a4efc28f0385277612d821a939f062c05349cb85be094c19d49c794a2293c19d45758b1615d24e1c3ff1c2927061af81fc937f112c08a466d8c4619b2484c421121126ee20e83509373078c0e549b39bf617524d7c7170dbd15a600c856904c626b612f81b69353108448d49a387260d2203fc41906a501ee03f800700f52636158859a9313075c0e149838576166a37ac6f50dc1260632e890292eb0eec4b9c6a906a525be0f48965852e07320b1c37d0d5e058a4b1c3811bda10324a9c6a906a124762a884ec82b705040ce815b09c1246e209840a8e27115c38949198b1213e2484c28f01e1240e0e981aa91cb0ee41a948d78b1613a20e2c28f0389196e32d831a91730edc0b280a6916f36bc1c046ed8dda1c52457c39310db10441a4486b8886166a433c451081d217e14681d10399216e2c5857690931bb4271473b9b92102a397c10b01de18ec2fe472d845a1cae0ee81ca8e530eec1f54725883a1084633472383b206aa38ec28d039d1c6e0e881aa8e2f10641db83568e270e046f686de8e231b1c33147098466072a383c2210a9e1522032c0ab1b62187403247018536073a37fc04d1b791bee1a685848df30b6410d46f780320d22377c34100091bb6363840a8dd700640dd46e99b5e0df2373cd9f06a11b9600a89b28dbf115c20746dd87760d4a36cc5530dab272435246d18a06268a03cc19700f1) (ReplayFast.packedGroup 6 0x2a3e5478a8b007a29e456c4a95814a29aa549ca8f007a06840cd80a115172a2c5244a91883a107c5544a8f834206741694a8b807e29aa540c1a10336028253fcdd30b2129e60d0819b14ef0f540504a7185a62922536cadf008e29aa532ca4900862b7a289c5b70a252986321869882f7129417c817a94bb099c0804a01810a28ea159c2b31401296e16f82e30a45295600a82130375294e22c840e94a30b0c0194a4f8912031a525c4f9089a0adc2cd421d819e041c08084450851086610c832904390aae15581b8886709441f9813285070aa421e810f050602ea217c433098e10ba522c08505ea05f2521c2ad04aa071c0fe4a4188b2103251fc26f037528de26284d107cd083e2448466841b084410680328417082c1078032946b0b8c07c4a3380320e9c1a4851d0a42123410885c8944f014c1ea838c942f034c3c44a1184b22682506c3db0719110e22185969413184c0114a07883e102a500c2ab03990a7614e81ce93f30fe42b149f7839a0c0c15580308f4b0abc0e64771888210b20d9c1b303951d4e3a987710f4927d60f182b10399132e25a84ca8a8b15142a689f184b238524f0c01906920e3c22384a909060fdc0aa49cb86ae25f6253897c938312cc4fd49b58926031a4d5c48f018d268e0dd82b3036d152e2a5885a83df00440f781b89343100c2b34817802207843db47ed8466073a3dbc1b705be06e23d9c1e303991eb63d987ed0f5a142c3f847b38f66143428487b68f671ecc2878816933b12d42ef461f8122008c309861e93371f5c40285811041266615c8100932f162c0858774804b042c01246f58b161bd4277438188aa0e024cac44f13f1264612e8032931f0b9c01946b38d6603ba4c0c1eb039525f6220813487030e046f6840e8ee300743b8497b874a0d6c0aa494d896e0fdc1f3492f896e12e42a642d984b60b640194761866206840cd819d06560cd4191819f034624bc005894d0fee2a1c55c8a9b116228ac08587450ebe1d844bd8aad00a2013453580ab149125ee0a681671492012c535494d834a2b0a497c1a5125e002406880cf1586133419881a10336067419584d5066a0c8c0cf81a3150e2ae45568a9b116228ac085875f0ec205340b3811f149229ac3b780771bf20282497c1a3127a2ae2458c1a1033e0044458492b81561d1245bc14d02161d7a3fbc19b033e1fda458c1e10075223e20f8dd88ccf074c0e089810ccd217e32f8902902706840cd819f116220d4043888e812b0cf404a480d80320b8c28a80f906911fe628f852105c612442e447eb87f2150412c85668deb1aa437843ff87fe159a368c4030ac51ace31f86aa8c1f12bc0aa46098012367c30a8d9706a200940e1841902120a3408245f18a0a116c1c045ed867e36d22f5cd971b3e0d442bf81c28b07110c2ce44e1887e10b226ece01040d136625884ca89a7029405184b301fe0c14028818a89970c1c2ee433b874e0e3219bc26501950cb60eb84ef1322070a151c441089e0412127c55904960c2c2a2424b8ab215220b9c5590a4100c601889ca82b700c40ad4135806204d20abc0311c11055601884e080670cec018c1570c1e373c3598adb067a2c1c01882a3076e2b9c3048dca806300c437a84cb09b2055c30786b308522c1c2f885ed15fa18242db8a00806300c40ab860f1b9e0edc3598b070dea13f455d8adb03460cf40aa403182e62bcc018820102ae17c42f5860f0a8e1b4471986b309ba136400c858306d500c60188b0702ae05cc2f68337065a092c00c803308a2093c1d4821b0fd625ea125c031160e168c019c4d909a60064019814b882e0d22019c01902ae183c6e783db0d662c1c0b985ed066e0cb40a583a904361fac125403182ae17ac0b98337065a00cc018850b00320ea410d897d0fd709b40dd460f95fa2c1c4c7803302e62532303c97112bd17e608f89008bdf00fc2ff45e1932a265c2d189928b0b15e4206854b8d8e1c2a1dac71108190d1e0f081cc86671b8c367891c864b241c4a8811d13990a8645e892f024624aa0abc157160d01b6367834d09de217c2c24031806201b2104c1a5068d07d60eb81c082f300640db415782e62bcc0ab84d30996118c570850515ce11540bc85b715f905e60bc8ae10bda204c199841113460cfc6cd86af1b761b140fa837882af005c26984cb08c62b840b984dd076a08241508af302e6137426983b515c214142f885ed02ae0e641928333102614244064333867e36fa192ca5b082628fa0abc173066e0cb410d81568543141419f8173066e0ccc19683251652271c021839906fe1fac6ce420993322b820fac3b713420d5a0bcc5e1037a17c42f58337064a05e411b85f9076e15120bcc4d3099607d40bc899b08d2181c570854b0bde149c1048b1905422c522a5c5f10bd617e41db854b15f117e657081f502f2266c2f7c17315b62bcc5838aaf0b2213fc024845b116d07d62f081bd0be217ac26e84cb066e0c941f282350a9626742fc860e82f305e457683370bc206f42f885ef066613e41b481f48bf32b843fc85f914f1266e028868b803238b22f0c4dd099617841f283e30d1628322f0c17915da0cdc199832d064a37c46e78e3315c2178419f8adb15f20ee44cd4095834a108c1478094933b05e457649858b16154440a466980a219a24b8c9db023a245a0abc5f10bda)))) (q (q (ReplayFast.packedGroup 6 0x4cc1e280bb09ca05d61a5891482e306840ce810d023e21043bf81250d2604bc3b0819b06260be40b6816905ea0bcc05688e711de255c57088fd10f20fcc141801d0bfe236433781c7037e2b4a086c19b033a16e44a2810d13ae05c417c82f5015a255c4c94171833a16e447d819b128a137c19a810d13ae159404c897105aa1204293819f1156076c4ec843d055213cc0d08861025e06440b880ad094a17543a087430c1a19c41f6824713a215044c9417189be0cd42b281a110c2066c4a2819112ae14f44c989d1048e128c1f6867a821b067c2dc88ab03b62764279819d11f60684430819b128a064419584d50cb601e6128843d05520b5403c817102de05ac18d81770e1e043203cc2d509020fcc128843d055219ec261816d02d20a140ba814d00f1076e27985b9033e22ac26d81db054a189e4c1896c89e704bc50f41db8b7222a433a84f3033e22ac0ce88fb034221840cd8945025e136c19881910656135419a831b1c1e1a640bb8e3b0ce6189c4b6801d0b9616744b884e509e2120405a81db13ae069c1f9850b017a25e402b821e9153066c4a282f315c226f233ac19d0b7223ec0cd89450656135416a865b8b9625c2313c4db130513ce0d08861049a09444b684f313ad16e60cd817d0b720474313843d12ba193e26d83310b3519160cd82e915c224ea313c19b0b7204740d08855059605f409783310322067419588a9124a007412682a515ce02b432d895b0bd20fcc50a82e912762b844ae84e70c8a193c05e80d30c4e24dc33988f3026d1916152824d003a066c0ce832b066a015c02d814d0542044410f8645034e19d409b4a15854a093400e831b14c205dc56a465b8342066c42a819109be0cd42b2853d12ae2554052893507da057c1758a150cb52b9e0be82a50342066c08e8855049a0074165819109be0cd42f182ef14c219c418d814d0e8605dc05e84bf07e617544ad85270ac922a60cd85b9023a05f4454829f055224ec4ae8ae189b62632454c19b033a22a417789d50159255e26f83350a7e1592454c5b9023a06840cd8855115209442d0895a915316e408e819b09b622a44c1895c915316e408e819b0322255c16585a112b619c439b832b09aa172c2dc82cb023a04bc0cd819d06560cd42eb895f016a16fc2b6850b126e22a415045a189be0cd42d04adb82222b560a680bc92af066c2f485e712b613cc4ae49178686255a2dcc19d065613542dc85cb122d298600e824d14c2044248ac01b06d516e60cd819d119e0bb40be82cd15aa2454154843d0b7124361a183248b7317940ce81a1108e066c467812f099a064426f833506462d0c2ee80ad094a16e42728e15122609442a889b28b73066c0ce88cf094a17940d0884703222434489825107e619c433d87210b721652486c19b033a233c25285e50342211c0c884df066a159429385d50e7a1d043a187190ce2165412385b911d218342a083ed12192b560be84db06621674097819d0342211c1b48a39003a13dc46d49d5899a0c8c2ee412f899a0c8c2ee812e91ff066c0ce8127024616a446a48898342066c4278251128d21e60cd819d1292047c47f45f9833606742fc47e38342066c42783f307da251c29e89408d27066c0ce819f10f2047c444410d82ea053408645e1922a04744ae45d7823a12044af417d833606740cf8891023a21fa097c4d50656172c0d0819b033a137c19a80ad15aa252c430817d025e094412689d712da168627a8e14825f067447d84d50656172c4ed848105aa066c4a284a505f2178c0c884df066a178418d86710e861c842eb869313ae3854272812f09e22762097c19d11f6135419585cb13b612042d0819b128a12940cf88ab034221843f185e30ec206442bd843d13aa18342ca83ed0b6e04bc4e88355161d1a4e0c886710e0a067c45581a110c2136c19883f3086619ec272843d0b3a27622f0c19f1156136c19882a5055225b434989d889e7137c19a84f31c2905f626a832b0b96066c0ce80ad15aa252c47d89db05aa251425282f9034221842f184df066a149c2b289d70a5e09441f985e1033e22ac0d08861033625140c88335064608dc11d808102fa26f40e3896d003a0a9432dc0bb0c16180a0bec0e5053e196c0be4ad5833606742d685a50c0d252e0cd819d0b4617e62fc894a95a30ea400b8245071e289c0ab4acf883a246a565cab10d561642374c3b906920e4c37488e4958f111c0aa448989123872562c1950332064c01a883e957f192c09542b5856a112c08c407380e626d215bc2b70b39097612e80ca957701140024ab3874e0e3a558c1a500091c4e0248712952f140c0238a96955f0fdc1ab4aa985ce094c10a412d94a611640964aa7871e0fd41c84aa3842629541d9880d8a4220342914a97867e0efc6da4a938012001c71344b9897217721c3c383070e2782547c4fb0dc11ac631986608a230cec254838e897b366c25e8e0c86f30d046df407588a213542668ae5151e11945498a65007a06740d0801700ea080403b83b30726066c000800301362b7c5788a9b09fe02841db83790d621b14207841f15b20d741f08aeb0a222bda549ca6d151f2b942288a93076e2a3c54b8411081a164c3604a9795262a3c1db8ae508a22a9c0048aa30336067c54b8102954f2a4c1c18348954b08140d54aa39522376254bc4191bb1) (q (ReplayFast.packedGroup 6 0x2b44c982a58a7e177a0a7c19f115603dc294843d0bce053c1a182d50342218405285070322067426f8335054a13942b384a50ce2181c39b897900b6296403d85150a6e12042e144a5833e22ac07b8529087a179c1a182d5034221840cd8945021a02942838191033a09241238979132617dc28c853f0a6e273405684810b860fc42528554854b179c28386a10b2a276c39085170ce209244bc40f7829e0d0c16a81a110c2029428384db066206444548a1d0b3a139407b84f113ad053e0cf88ab055214a4152896d062e136c198832b09aa167c4eb85c9029e14da1a1c32b09aa17842dc85290ad6274c1a185a08b730684430862712f209240a785b913ad16860d088610c4e25e4124814f13ae136c19889cd0c9216842944649834221841f8862712f2016c1248331065615b44d8828b034e37fa313c1a110c2136c198832b0bee14dc303824d04a225b44eb859f0a5215b471889b08c0f17dc29b8481034221840cd8945014a141c26684df029e275c28c89cd07e20174303860b0d7202e41ce8081010a021c1b6899313a215041f346078342218405285f70a6e053c4eb8519139a01740cf88ab06620cac32a897713620a2c1098a48829f17940d08861033e22ac0cd8945021a029428384db0662064403c83f30a52167445484e50d461c0c3828177029e189a2fbc32b09aa172216ac32b09aa0b542f0c5c913b503de12883f301ed17460ce81a1108e23ec08680a50492094447085170b75173e1f986d50d4516fe1f8805d0d3a1adc1ce45bb83360674489811d12b5053e00e82a5017a053c33845b989b60cc42d0c4f10b3914a6086852913b114de086819b033a181a070c0e10c5e17ca294c19b033a1782289c10d033606744de8939023e23ba27bc3e9071113ce36685788947013c1c7406d8b1601b221dc5590a8d10ce1ed8390872b09442a9431b84a20fcc36c42838b9a161a0dfc04f075a0e3a09bc2cf0a6d04ce2e685b7104904be27e8512824304842d485a512c104861ca8944821b066c0ce8143155902960cd819d02862ab426d83310342066c0c8819d065613540cf812f021a0294093812310de20fc09088d10bd209441f98137037e149c4ea80ad05de172c2ea88d50e7e1ce423a89c90d3604cc21e84e50b3a234a0dfc137033a043405281270342066c091883f024223441f982510bd2067c437812f065613542e588d508ea0b3418d80ad05de2d0c28488c7037e10ec0edc343119506fe0cd819f033a21bc26d81910cf60a7c15488c3131a234a09bc10d033a066c2668323093602b42ef80a5021a049c091819b033a126c05684991192150c24b88cd0efa04a4097835509b22c5c0e783531bae2b4a090c10d014a048c093819b033a137c19a85650242126c24c80ad0a7a2322090c10d014a049c09181db0242066c0ce809911aa0b3423a85e5025e064430687350cee16fc0cd819d09be0cd470a809911aa13940d0883f033e21bc198832b037e168446988bb0ada0074126813711e623020edc19b033e0674437843d037e234a090c0a5033604340938123033a137c19a85650132235416685e50a4e068441f819f10de04bc0c884bf07da23240ed8541037e02b445f88d305de091c15489b2814b043409781a1033606440ce832b09be135419a8693014a231442784f30c9e21e41548121097e0fcc1f68947128215940ed85410b96149c05689310bf20bdc12382d51365048608686930c9e21e421e82a909e6066c0ce80a5118a11dc0d0884f025e064426f833513aa02b424d860d09861d0409085650a4e17541898229003a16844914121821a1a4c3278879087a06440cd819d014a231423b84f313aa02b424d860d0e061cd43a081210342213c3c9812f0ec20cac26a89470bfe10cc14185270baa17442e5830f0b1616fc2fc44338a5210ca141c19b03420294427810d0d260674462864f10f210f4279847703222754056849b128e1834097832b09aa172c0cd819d015a17e42e78551168d08a6324828515b5076e26f83350a7a15920dfc4df066a13c470a40a5865613542e580a482e311cc23888f5068623e2052c1db03420674086811f108206fc47e83f304a2066c05280ad0bc605c424e8693025e06442fc847516862d1c2a88b39045221e4154843d0cf618342dd871f0b2908a60d0819d10820da451c801d09ee23620edc1a1033a043408f8841037e23f41f982510336029405685e302e21274349812f09b60cc40c8832b09aa149c2ea873f0e82272409984e50b9617e423a860d087a167443c41bf8336067405280ad0bc605c4086811f093a1a4c09784df066a159470a852709ca02642ea85f90e7a1d043a1847516861c640df84f110f106fe0d0819d10820644154843d0b2a18342dd83ed0ce223dc123854111cd02960d0819d021a047c420812f0336137c19a81bf11fa15944ab853d11ce02940428a7c837f05c408681bf06360a0c29381a1033a047c42088e7010a0fcc12885e90efe049424e86930ec2064421e81db0c1a1a6c34387030b7a08a40998a4509ce03942fb431b899a0c8c2ef41bf821a133419185df0342067408f8841093a1a4c293854311ee021c0ed81bf0507193c43c41bf887a06fa0edc19d0656135423a85cb120106fe0d0819d10820fcc12885e909b6064426f860d0d36130c38186bd050a) (ReplayFast.packedGroup 6 0x17e447185a30cf602b417a85df0a7e239a087c111033a141c198832b0a2e17e433e8e3111d503de0d0819d1082017c1cf40b98222141c0ce85190a2a238c2e085f8816301e40868089023e067403d88d90342210404986930552179c052819b07e20fb447a88f70a3213d446e80b9049202b417c80f7016101ee052810d00f2047c08881a1033a210424e80930d260aa421e85e7099a066c0c88323016e0fc41f688f511ee14542fc810f0b4601ea087c11f033a068442081910d26127408880b707e223d428a85f90a32238c00e824d0a0e02c42e081690e62190c0874111833a11d423985f90a2a23d205bc01d049a02cc2618285017502c60d0819d1082141c0c884c107e223d428c851511c617e433887370b8102260868079014a06840cd819d109e231404480ad022203dc1f883f3127e251c28c82a100b60ecc52f408983360224491809300f2043405284cd064602c43f185de81631a4c0cd81a1109e0074126819d118a11dc154843d0bce141c0c8832b09aa08a439b84c308a602c205ac4e70d4502260cd81a1109e0434052819d09be0cd404488890492091c15089310a3224fc1f88111016e14fc2b3408980f2066c0ce88c508ee06844278093021a1a4c154843d0bce02942838191011202b424d80b501ee04441f883f307da24fc4a389410a3214543f582a10bf224c416885c105ee2792088c10d00f2066c0ce80ad01ee126c462847701261a4c21e85e7014a141c0c8832b09aa183439a80b081ef0cac26a85c9129502d60cd81a1109e064427284f501ed022603c819b033a231423b81a1109e024c0868693055210f42f380a50a0e064405a808909ca02dc07bc5cf128d02de2668323016d02260cd819d118a068442784db0322137c19a80f7128e159c05c85270fc614fc4a0869b098624c435e8229011205d41e240f78a0e13340c88323017b054418d40b58336043403c86930126029428384cd064612fc24c84971282250c05a80b9128e177c0cd819d118a068442782a9087a136c26f852706aa0e543828915045102e626f83350a7a159a05ac19b097e141c266832309ca02d42ab8947016f15642ef40b58336114c0ce88c508ee141c19584d50dfa38ec058c0b50b9217e2049c10d00f2024c091819b023e193c4a4409380f20434327819b033a21e409388d280f3043426d83310342067403c88fb108e024c126825111b616ec058859f0a5102c60528079012604340ce88fb0342211c12885bb0162174429b824911c21464483847d07e20c5c18c819b119e067c43f8507032210f405b810f01ca05ac478860d0e6a19f405c40b780f2024c2e88537033a0684423824911c2029408688fb04a216ec28c890708fa0c5428386411c7602dc2e040b382ce05bc316810e816306740d08847049a236c12388e90492238419884df066a006c05980b109ea07fc0fe8567042608cc51d40938bee024a05cc26b11d9024e0ce80790a6e024c23c890f0336043423e890c812714dc04980b7899a0c8c0cd819d021a14dc03c88fb0b4a17740564093833a01e447d82cd0bca066c46782ed033e21fc052850709b60cc40c885c10e6e19c4154859b0a5101ee056853d0bbd01e608680a50a0e1d840d0819b00f205f408e88550f2e04840a780f706220afc17586450a5210f403d85370bae02d439887330e6e190c30580b9022208a4087814d07da024c05b40b9821a01e408e819b034221540be8121029e03dc0528507057e01ec2eb8537016a1ccc4e482eb126a0ba449d801b003a249452184e509ea1a8c2dd407b821a01e40be811d0242053c07b86450a5210f40cd819d05de02b4175893505d224ec0d088550596029428384cd0322137c03d85bb07e602f4150851b12a2017423f829f0e0605dc35d860d01720e741de808106da25542a183e6853f06840cd885507e60cd41918557072a139c293892502bf071c11b40bd87e6016c10386811c0205dc37e80bd0aae006c00e84e51486249203dc19b034221540ce85150a2e254403d805d1491053e0d0819b021a01e408e8855014a06742f485e50b76257c28a851712a201ec02e8a12824306840cd810d00f2047442a84cd0646091c12889350b760a940d0819b021a01e408e885504a216ec052819d04920a8428b853702422c1207bc10d00f205f407b843d0c9e14a207bc19b021a01e408e817d01ee0a7c154893b15c214a207bc1a10336043403c811d10aa0b2c0be8191033a180c3388e0f0d72272439b814f142a03dc0af867b08fe11ec48b832482bf043403c811d033624940d088550596029428384df066a12ec16a85530b7613d42b383430a6e1704090853d0a7e057c4aa43438342066c0868079023a21540528507033a145c28a82a112a2016c1cf42d58102066c0868079023a13340ce84df0646149c1e1895507d20d544ac849f0bbe02b207bc19100f20b2c707814f0ce21cdc30189c90c1606840cd810d023a21540528507099a067419180f7017212ec02d805d05420c9428d85190a6e16ec2e083950242054629385de829f06840cd810d00f2047442a82cb014a141c0ce83f107e60c942dd85190542016c26e40f78c0619ec3058151017101e60cf88ab01ee14a42f381a110c2066c4a2810d03220cac26a814f13ae01e42f0414f8336251408684cd033a0c8c0a782f905ea))) (q (ReplayFast.packedGroup 6 0x14a632e87228a37140c15345178216037a1e7c3df079e055223fc50309c50a4623f82908a2b034464f41c38cde070a05fc0bf00ed144e0688c3889a7068c61e44778cae0f8411987ed0e12144c23b84d28a27195c1f082330fda1c2401b84d28a231bb431244f18d8e1c52152c123054913be210824c854b289c1ea82a506ad0c36024830c89d7104c20644e1819e31c21b9c41f067a138c35486c70786103c1b9860089bb17a42f384ea81b706540cb80da89870cf46d1839489831aa41ca44bf819e31ca03fc3b700fd12f601f8bfa81c301040d1828101c112ee06780d118bd12e61ca8dc9140d12962098a06893b1884047449b81a2328a24cc28d0fd9120627d860088fb286c0d6447b808a180223cccaf09fa329a168c3b705a111de130846c88eb0cf455d446b883e11ac1ca447383aa2472236c1cb039e0ab40ff446b9b92103a21ec281082610f2179c17d05e5114e388899e887b037c358899e85db107c19e82ec880f0d0c01d433383b20f14199899e87e707540ec8b7887db095c01943c583b200921e1c41f06a50ef60678c2e85a3107c168418b8612062a1cfc24507520edc16884a2873b033c6324395883e0d421bfc295039d0d0e2278114866f01245fe42c98592302a199c6190cc50c961c684a908cd0c6e2db85b286331a5403e43138d560d420f5c1eb03990bee17d8312862f0e44553860e862b0a5c4cc81cc86270bf40e741e783ce0732188c30b0bbd0c3e3698576861b115c1bf42f78576167217ac41d04990bce33181ac85df120c245838e85db0bac36486de85d7012400242e987a60d5a16ac3d30722272c1c642d188a23762166c35305970edc4338390857f0afc2bc417782ee0a9a164c50518310afe3698660855711542828378854b25f41c842a1983213f4608429f898e119a148c1990b7d0a1628186e884a313ec25e424d86822122124c2fb14a1091e0238728845313ec199415b809a056a0fdc04f15a107e61ac897a83b727841c6417d834617fa0bbc33d156105d615682aa82e30e9c288416f83f60cbc0fc416b801228fa0b4c05314ed054625384e0829f033c3fb4129809217c203dc30100f501ce1728072824f112415b412380a629e2090c30d0971047622689828223101c19b410f8bd613ba086c9bb01ef107439d40bd85ce12342e540bb8ab213e205cc3c1044a14d205bc46d098a11aa05ac41306f102ce11681ce8163108c1a840ad890e1722052c2530469024e16e85c88113095418181c7046901ee25585de80f313340cd819d06460294283810d00f201ec0918127016202b40498089097612fc24c88c90bee235416685c10e6627242ef819d0342066c41f85270a7a0e544684093865613542e488fe8113066c0ce810d016202b4049807900f6048c0cf812710de10f40d0883f0bce029428384cd03220c8c059830f05d622fc05e808911aa170439a860d07e60a944684089814a024c2f3810d00f201ec09181270336067c0ce886f087a02cc18782e911860bac45f80bd01721a0c18981a1107e141c0c883350646022435289c90176231c07b82a10a2e234418d80b5016d03de02f820681770224283819b033a145405d88d0817b066c0ce832b09aa11d42e488d4817706740d0819b107e0cd419180b50aa602de45d852702bd02ce0cd819d021a02c4056809300f201ec091819f024e21bc21e81a1107e179c0528507099a0c8c0598705016e0a8416482490172130423a847311aa231c28a88d102a2154a05cc7370a0e066c0c8819d0986170404488d4816f06740d0819b107e064405b84c307e20fcc463851911a102de0cd819d017102ce049810d00f201ec091819b033e0674093886f0552068441f85e7014a064405b82a1016602e623a847311aa146c46340b3821a06740cd807900f6049c0c880930bce048c0d0883f033e21bc15480b7054202c4056843d014a141c26683230166235428b80bd11a102de16482490ce102ce049810d00f201ec091819b033e0674093886f055210f40d0883f0bce02942838191059a1704338873504a2092430688d105420fc428c88c68163024c086807900f6048c0cd819f033a049c43782a9087a068441f85e7014a141c0c885ad09360bbc05888d508ea0b342e087350e6e183433883f107e6092446388d10a320a82058c07b00f20434091819b033a049c058847308e2076c46340b1814a043403c807b0246049c04482ef093616b4049819b033e0674437843d0252179c0c8869b0e7217542e9857b119a066c0ce877d0ec2136c266842906aa23242998600811306740d0819b107e0fc41f988c70a2a234203dc10d00f201ec044811f033a05c203dc1a1033a01e40868089023e210403d88fd07e609443bf849d024a024c34982a9087a179c05285070ec2064405b831b0b9e1a6c26188d909ca1a3414280b1016602e4473852b0c0102ce05980ba817301e408680930d260aa41988335003607f452181bd0a26039414840b18126043403c8693087a06840ce8089023e210403d88fd07e6179c24e819109860a1405285070b9e139415480b711b209440b682f505e602ec47385130036290a03dc1a1033a01e40868089023e210424e80930d260aa421e85e7014a141c266819b03220c8c088807b11b202c4352860d0d721cd408788dd049203dc47a85150172) (q (ReplayFast.packedGroup 6 0x2a40e587b704b21d4a204c1510322104c20586c10c7203bc0858b9103ca2e220d9c26504de078c27c81b30d4909960d182651996334c0c8829b18ca108414a815106ca0da41ae811916e210bc085876c84cb068c1468cd303220a6c632842119a207960a881910826144208ac26f05360a540f2835f06ce10bc08a88050f4600ec2738265100509be14a83bc83670a6414a8761051206ca0a8c4d302a20a1c13783bd889a166a0d9c259006606cc4d6426f98a20544135826f09a6313c1448287034a31043b087b31892162c3eb81cd0e0626543cd877502020394617415182a2069462083bd05320bec13c43bd89a61a9438781a5188200640dd8c5303c631246288c4f0b1607743898761150e083417384091895054600481a51882134c3b0853f189231440c883bd0842144c0678713189e162c629880508b220440a886748e271c4c00c84d28e271c3c0d28c4109a616640f181b88e1f069462084d30e0b0a5434cc1df039918fe34c863e8e07124c0e7830900650fb63b0827905b60fb40e746e9855a1a9216cc0190d4a0b640dd46d98ed21dd42be877881b3042c3b6875f0ece10fc06c876a8d7b11344c6469b8b1615f46248b890d3631d231fc8050fa615f44044633982e32b40b38c7c8c532e2c69d8d4918ee351c4cb8c4a8c1b1d840198493839a09540e744098b6e20721f6c2fd006506460d181a519ee33240c8828707da10241a3829b0685102600881e105120a1c3b0803b068e01c40e543ed834633240c88c47050e069467b8b8707da31cc08b810b0812078c24945538616073a204cb87034633240c88c4707da31cc0858287022e0a240d28cf70ec2102414c80330926072c35e855300e2303400a874501562f4a204c1a5039a33da1f6c1a519ee0a6c0e681a519ee1d840d18cc903220a2414381dd006634e40f18d2f053634d40e7829d1a6e16641858d330b1617344104191834a33dc0d18cc907da077c69b81e31a5e06442cc8d350b161f3a0c8c1a31992069467b8c470812078c0ef81e1170e064463981170216124e6978d351a6e16642c587748323068c66481a519ee10240ef827b0ec2038c14d8191039e0bf416c86ea881309ec1f6c1a30d4a33220c8c1a519ee31cc25f829b04f104e61b58013069104d613080ca81ff0c7c18e828a81eb03d4658860d1ab103d607a8d5d08b632ca07ac45708aa32d2079c04f001901c618183ec80df1344063406788ae04aa01ac19903262b8c3748a990c661044079806f00e203d40098349006a2b144298493001a1024033885502720572037cae30dd22a64319841101e6065c0ca819100260d241b183670c7e0c1407f806f10fa102443f84ad026901be0c8849302aa060c0ae806f0c5200ea31fc197032a06640c9886f1052124c0378073006e1b640db88831102221c0d48ab681e7065c0ca81990326002406680fb01e621bc4148349092601bc0ae46338dd22a6414d8ac1019e004c5718a83034a0d0431f8633001a00f42fe4629832e06640c988291c5e18a46d4804f1556063456e84ad08ae20da37ec25b14051bbe55f86c28ddb123c20b46e995c60a34075863b0d4e0d7c1ca8ad68db30b840634689855e1a2236ac3410bfd1af6115872a853b08c414e46bb85360732344c4450d11120e24184ab02a91ae635c8c91191e115464646b999c6116c22c8cdc8d631c9420f8cd88d4b00640dc45b98b72343c64c845b1a0916e62dc845908aa325a2dcc5b919391a8e3c687f100ba1d621fcc3f90a8227fa350c0cf06291a6e08587788d33266c2bd857f0fb5195632a80f0853f120c14f84168b4b1f842d288008d2f384c233469584c6072a12cc30304b200ca349c42502320402343c5590d07148428e868185ce03e233ec483087e129c0aa45af88aa14142d7430d8dbe37b4186420b802a082a28dc33f0a350f1e02a83c688ff0cfc23f467b867a17fa175c33f05d519de19e8aca8ceb25f437b4673834a1bba19bc047066d19c601f8c148cb70edc1c446558c721b0420741b58ab2092c12780a5046a1fe412a81b48c9f0f541ab42a580a60a92109c0090016084a324c0cf18dd188628186208b6b16d410085228c7f06540cb80dc841706e40dd81df041503ae0c9819701d516c62f185e50b610c462588310811718fc302808a8c8b098c2b2431b89fa0c6a321c4fd1a2d190668f85051a2118b668f85011a31189e20f845507723762310c41d07721c4a307c3b9047d183622c8d5a8633010c5e04213837e0eb4109831914a9182e13080c88c0f12c42ec458f88ae1b2435a89af0b1d17e60d28c6c8be3141463f45a18a0216822f5c10b01dd178636382688baf078c0db45d59a06140467e45d38a022e4a2e8c1d10049173e69c85011a65172e69085c98a0a34e22e1c4870a39170669685011a4d16fe3298d4a878f0f1c1e88155075616ee22f838e8b73115c68345b38a0231fa2c1c455076e258a158c2b10b05071625885de811724240e2808b0009168e31d80f08b4336ec31182828a8722c42a1459f89fa35422cac0d1195915ae0688caa8aaf034465c455581a232da2a9ccf715ca14fa2a1c8170d2e07844d281cd0372094c18182b3006514fe4dc81e3037227dc0db453d856600c229bc047181911ee0d2847a8a6b13fc69644e98de213a2299c6cd10b514ae18585431339) (ReplayFast.packedGroup 6 0x42fa41e9800217ca0f3c0011b61079600085fc8367000415341b1800236ea0d2c0010dc1068e0008d9a83230004271416b80021b8a002c0010009057600083ea82a300046dc413d800215c2096c1d903ae2ad2032c00100c904ae535800114920194515403180f2136c266819b0656137c1918030822b00042ff40d9899a135423140a989b613340cd832b09be1354191846300f200c613b815b058d00060d281a30002330c01880a9050e1ba2054c001034a3404018826b0346330c00c86a50376096c09080d8806306940008151032202a42c4812d19e633fc209812b04f6045438586350d8e037c20584a502121064018412b815206940d18001198604ac0c881510002069467f8413025a33cc0548d010b3621ac20e84490ff504b605481a503460004661844d023a0d7415b86a482570aec3524115834a000413d857719fd02a60d281a30002330c0a88019022a0c7c19382870d4a07bc15c8b750152042c09585f8815300040d28d010346330c08a82870d4a0ae40f88cf901520c7c36c84b10bb904ae067810104f2003409e82c6815300040c880a9034a0004402858b19fd04560d280011a0205440c88cff022a33cc064c41d019104560c881510002069408a8cff082609ec680812b0832102c1ae86bf0a6633e2095c19102a200040d2811519fe104c68087610c7e0d6c1ac835d19f2162c13687fd1a0628d43f38483103a16a44084115834a068c0008cc300321a940dd825b022a04861af835d03f904560d280011a0203666798191083a0694000815119fe032656786e70d8102a62108031822a17e2000c001034600c40648c6519a202a40a881e716e2042c66981cd057607a415c87750b16332a000c1a300620324632819102a2334420980a9000209ec06c841908161afc31786cd0a2e2dc40f58ccb10b6334a06cc1a30062334c000827b0256068c01880c918ca06440a88cd1082602a4210840b0eda1afc08586cd16e2216c0f58cca800304ac0d180310192319405480d902420002095c0c906850486054876101a209e424982c5006500060d18cd50322054466884131916290422c86c30c96000414f848903c903660d18031019231940c8815119a2104c05480d9001203446458cd514821164361864b000202dc709829f1b8605740f2400182a200043ea876f0f9a0394069812a81b30ca40c88151034600c46688413015209e41f682c319aa0794645829f08b21e143b780d30f99032601880a903221d840d18001019e0324080810502ca106406c812104f20af466a8703025a0b0c6454121832205440d18cd10826106420586bf0d9a09ec145857905ae0b8c16f8cd50b6e048466685a50a4610fc098c48b082d036615981a3006225bc6658327063e06440a88cd1082602a406780c9020a106420586bf0d9a040435d827919a60aec16381210b16216c0988a170db103264ca86ba806302a434c816b051200c406782a301920d1c08c40c9819e02a43b08703020100c6054869902d600641448761019200c40548552819302a434c81510416045c0c880c901b205ac0d984130361082e0548346836702a41a3828901521a643b081b30e06033c05489e7072d06ce3fe80a90d32045c3b581b301521a64144860c836702a43e881b30afa154c40041b382a231f40858b9082d703240d987cb01521a6406c87fd0fa205ac13c81cd03c207743b083ed039e079417e8119088a00cc3fd82dd0afe1ffc2b68d52836702a40b58279039a078434c80d902a206443b0841305b2265418082ff020206c20b5c0a9039a07840ee8699019205440c88761019e05ac08b81b30066082c17281e5082631ec5c7856b116e2f6a0f2c1510ed61f2c0698780836702a434c81cd03c205440678117039e03440f180d901920644185822f061206c420987d10ffa1e5434d8632836305446a98c7b171e042c36c40d9815204740e640c981521c1406484490f661672064c44701b2064400c84110152105c26284d1019206c40f081c908520c2c18483970c7e31f425c8d1c83631d8429f836a8193036418e80c90916123419080a90ec2073c1ae835f0e0607341858231056a06c44d085250f5a3524314863f019e1a4a064c321063a006405486a50376078c0f0814509a2122c246848f039e0bec117823104f203244d0800b0a3a01dc70c4115819e041206cc151003202a43b081b304161a9416c8259037609e40f181dd03c2083406789bf0c52280c0f28417098e10fc2ee863f18fa2e4408a80d883cb131426784d1091610b42ee81350c7e354c5ee8d570b6e1a8a0d9c01901521d841448031806607740db8031039102a60a88191051a0a5414d826f015231f40d98c7b18ea104c0f2858b083a1ff4637835f028a045c24787750f12034c13587ce84b3006435281bb03ba263a08ac15103221d8420c8421083e34745c88bdd06ae2abc223810b079e03144958c16815309bc14d829502a206440548421083e354c68e841306be045c5c8810b0eea1dac0a2848d0eee15b413587668153099414c8295051a05440c887610152078400881150826102c360863901de042401d88171322269208ac0a9036634fc132801105320a543b08817022a00ca054c1b304ca09bc14d8295051a05443b08117081234fc5c7810b0eea03bc31b86130032009401081d109ce))))) (q (q (q (ReplayFast.packedGroup 6 0x3640a04099883204ac0cd819d05d20264068813e813306740d08271033e066c19a83230476039404c886f104e135443a409980f611a40d0819f0132141c1d3829101d2106c13988308837067c216805d04e6229a148c19d03420b4c1b684690662066c19583350646067c41488951116178c24f805d0522106c4e3409980f60cd4191823b033a0684169819b0656137c0cf8099043615942a9854d1126220c44288950adb016c2978a568aa7137c19a85650342067c41c882d107a20bc41d852f0a162cf22a6c32b033a0684169833504360c8c11d819f085a016c44d84d5810a29aa216c19d034229c2072c19d03420b4c0cd832b066a067c5598837112221fc452821b010a039445042718246085a0adc05b149101e656c8079033a0684169812315160f9c57240e580b628ea069c6f703fd01e626684d508c601e409584690076136c26681a10336067426f819f085a21a44598959122203944e2827104ce056c4db803101a6261c02d8a3c8a8f004c36b453b884602e2096c12d14550f0e20483c28973104425c45338a0a2c12292c0d10281146e27d81908297052c1bd451989fa0642288c061105913be0d0819d033e138c439805f104d129620f815c858f0b1c25244e3833a067c43d81a1033e227402d8832858f06840cd819d058e231c02d8850858f06840cd819d00c2017c41f412b86560c8c163812a89a7014c50644c388420f9a252c1a10336067449688bd00ba2132245c1a1033a218c4bf805b120912260ce819f10e6017444e43ed80760fb2241c167157e079a095c079099a066c0ce84d508ce118c068812a870314141c04481883e0f9a23fc665036511d60188e0488d300ec54d438581a238920fbc65d133d07060208114829f011404bc45907cd00ee23f8adf007611a426f84cd0382136c0cd80cf02b6067c0818419007a2ab404b8ae4807700ec524409788ae0f9a01dc14f070a025c0a78385033e11d419881a1066a001c01d836903ed0e160cd819f08fe033c080828d00ae299423a833106560cd41918adf1be228ac55c833f03a60e1223ac47f006200640dd80cf038201e40cd819f14b904b623a812d159911fe23481c100f20c8c1958055058d11d60e981d7157911a60e0807906460cac0cd819d019e050416344658c5e07a20e0c19f0336033c0e08ae500ea112622883e786820f9a21fc84510b2018443244099b3e05aa1f3c151081d0f8e11a854c81730cf405c41c18832040a048c0910cd607021e7c1d305e50e1650c81ea862701041b94151800a1b22095c055027d02e6002831281530e640a840778342067442b8061108500c601884cd0336067426a840908c603440288140806301dc01888b10402136c266832b09be135419a814f01720e14216835707ce036403c80a9043604840e780930a8214741c9812a81ab29cc5178065149902e6018814f14da02e45338a9f153a2a841dd8a9102b902e603b8031029e136c266843109be0f94458819d017206d41e78a2f144628c451283bb1026242c06a8968879f06d453683cf151a298c1dd815c879f06d4085881314d506d620f8423165902e65168a6f16262a24585810b0842204a052ca2f02162a3204ac42302b900c60528ad9014a085c0058007033e0684018803b017207440da8aa11592025459641b5842e029400580b9007a0b7454d40b989b613340cd819f0852040a018c217017200c40038077099a13540dc846304da01e2018c077042e029426683310656137c19a81fd01b200c4204821b00a20f940da432d8b160cb213bc6250c4606c205cc217014a09dc00583cf01722b0a1e7c03d04ee0cd41918237099a137c1f1819b033e2b7c57b8ad915360eec1e788a312660fae073815c8173066c0cf810102060a3420c8af701722b6213bc1a10336133426f83e3066a0c8c11b8a94842f066c0ce821701b205042044217899a135413b83ea82971abc0f340a58812066c0cf80d1014a10fc5328121042e040402883ed14e6298c53e82c914ea052c53d443f80ee00546d38a6a8297104c2c14121899a1354231827300f102961918081014a048457b84cd0646177403b84db09aa006421f85470a32052a21fc32b066a02a410d4217899a066c0ce84d508c60502090c21702420144204c3230656133426a8465058e01e2090c12114d5085e09083350646149c11b81a10336027c535412186620cd4090835f042d0fb626d84cd085a0d5a1f5c46300f10f3e198832b066a0c8c1f64217899a137c293808107ce0cd4191823706620cac56f8a2b1be20efc11283ea80ef06840ce832b066a085410b8017079e01da1f6c2251be10fae0d0819f1146217400e8966879f013426684d508d200c21c2c341067e2c6a10bc32b066a085c1d9821486f304543314001800217ba1b9c0010da90d3e000834e85eb000417a408b8002022a1a3c0010b4105de0008176855700041554343800213ba184c0010a350c06000838485ff000424042ed800211fa175c00106e50b960008aba85bf000423a42dd8002130a16cc0010cf50aee00082ea856f000417640b5800202d2097c001025d0a9e0008600848f0004123428b80022a5a144c00106f109be0008a8e84a30004128426b800217b2132c0010a7508a60008228849b00041264259800217ea0b1c00102c5082e000872e83d7) (q (ReplayFast.packedGroup 6 0x2ba41468035145201bc14d8ac0822309cc55b406f832e06640eb89891bb6009a010c35f145210641a08a8300422aac0378add08ca001c00c801702d204b455b8a4714d22bd403b835d15de2ba413782050a5100860108a8302fe29a40b4846480432a0c2138063032e06640c9882903ce1bfc52381111126083c56e80430041083e0c9819700c60d04722805502d204b45348af507aa0ff403b835d111a0884577864715d214b409b41e78326065c0ca886f15562c0c22c820f112101be02481e680c70d7c541806f155628a40d48019002e2adc523804100c511960d48a288043008451441e7832a064c22b86ef0dbd06a6006803d00430d040cb819903d6185401041698032005c55b8a47007e018a037c6ff148e01bc0bf8a69007e2a0c0b4800d0032018c55b41699606015456e850508aa02d457d406f80de2adc00c800d15f600f41a08197032a2a0c209846501b901be37f8a47032a064c0d4803d007e010c0068a6915ba004c0b4812d00ee0d74037811115ea2bbc574855111a106a654186ff148e018e1a08197032a06640f581e703d2185430e862f00c6036c0d4801f06be28a222dc5050776067203fc33900fe0fba224c1ed036d058e1dd804702c60d2221fc04705b110de256843708ce02dc029809d090a0e3221bc4ad13f510ce01f80ab093a07aa218c5010321067e0cb819e87eb12a41fa809888170544205442d88ae1034024834102a110ae6cf8394863713f40d886110635106e0df8a0f09520eb400b83f70692111c70980988813162c4f9816a87f7141422d82588187098406143ed86ae0d6c213809887d70e9c2694109821200821e6ca5b03750f1e4fd8106870f14146aa437d8d9a0692163c38d07120154163437b863a0ca411d42539c32094c18e823a86170c2c2ee43358a3a2aa42904331809201045e8432b809201045dd432380920cfc5584317800e0d2216ac44101310b4e13184f513410b1e256818c80df01a40378119099e135c0638329019501be197832700de032a157ca9301350a466628d17040a2f3a139c0190063072c0e686a5036e0c0c01842718676035455942498752036211ec33d081226ea10bc28f084603ba09ac3fb0269085602084bc841b11341fb809883f705fc08041638726058a0fcc3cd0131076e1d98348836b0cfc15341a199162f041028ca6833f10dc34e41378aa204dc0b5419d88aa09aa0cdc6530a6a16fa0c2ccc519a637346644031806214f2038c03100e10576018831682b700c433e415780622b1a0aac0310e05052e018853e828300c41e3412d80620b52095c03103f5048e0188248824300c410640e980620e1a073c0310ce9039601881f881b300c40ed40d58062055a052c0311c4102660188154806700c40194087808e001203cc03107a20f4c0aa848d00f101ee01883a70692001c1ae835b06b205c416a8ab302aa121c03cc51d0a46097c4d0407787aa0cea03ac05308650186028818513dd017622b825880b7040c01dc2af023100c6095819d03420184095803b00aa2b7c299812b007601445358075067e001435a803107260df41db83bb07da2b6201dcae500b611a420f803a80b704ac0cd819d00b61144292403b80ea112403c403180f629ac52480d900f604ac01d84db099a06840cd819d06560cd4018805501aa10ac228805b00ee086c19d83b7010e02944a788cd00ba214a043c1a1033e02640528087106902960da8468810f06740cf887d00ba22b203bc05b00ea11a416380e5010e0fac05240318076136c26684df00620f941638077010e10c4072c469058e039407381a1033a10fa06cca4906be28ac1a5805b08a2035401880d908d202ac072810b150903960d0819f09c6144427740d980f629aa06ac12b00aa01e2052c4e300be122204cc46900ea0faa03bc19d091601dc02f805d11bd01ee234812b00a201e4228805b15020edc0da805b00ea057203cc12b03360674292405b80b601d603a812b0336067401e852480c30b4c00b847480b701e456c8419025611a41af807b009a01540188357076e016c0738a49058e0e4c052833f0295016e095807b00aa00c402681a1033606740cf805b10de20a40ad888280b710641ab83b7025601ec02a8031009a067c0d0835f08d20674074805b0e8e209c416800503d61ad430a8a49004201841bd8a2e80b704ac028805506ae0edc018804d1492067c1af819d00b6048443b405b833e017402d87630296035203dc41908d2026407380e500f603940d0835f02560cc40cd819d066a00c41ae81fd01b206dc702812d109622ec0ad891e80f710641748123033a0684169846901ce0d7c19a8323047a09c41ae812b01a2137c19a8567066207f40ce81a105a604ac0cd832b028204fc03d82150bee06dc5a2821a842b137c19a8567066207f40d0819b033a0cac0968215042d09c60d0835f02560cc40cd819d0656137c19a800900320d740a0813f03fe04b410a856700f6085e4258921125222ec493856d123d03961ae821705d2048c095835f066a0c8c11d829081330d7c09583310336067419a827101320d74072841b027e003400c81ff04e6073220dc0d102550a46345846c81cb00c419a8323046a067c0d0835f02560cc40ce833503fa036470281b7025a21c44158897113237cc02d8a0081b304ac0cd819d0012) (ReplayFast.packedGroup 6 0x3b407383590c8a056c6978551101e16b4303881a82b70d7405040ed8682137c69880a101a60864664859b068204b46998d3105a60d742c68d2e817b0d0469c80a106aa034c1a080a1025a34cc26f8d31017a0864664859b0f6203b416987b481db14b429887bb06221eaa05ec0d3068202840968d3309be0d6432280bd04b6086c061831d0fca1f7c0e2852d0fd102f606980a1068202f4639812d1a66074420c86eb0c0e34dc2e6859d0fd233dc13380ec81cf039c1ac815a8187096c37c40bd817a034c15280a0817b0284069812b09be034c212842702ba0d04096835d0c0e17bc2f98bf101a604b426f8425084e0574169835d0c0e17bc2f985f50bee0d7c1a08d7f018617ec3a7850d0a121d2c3ad825b017a0b9c37b821e8be717d41a0812d05a617cc2e685f88bef0d041af80c30bee1d542e685fb984a02ac5d445f5868204b41698c29035204ac5f9835f0bea2eaa2fcc3411afa1544095835f0bef0d045fa8c2b175a17d606180ab0ea917ce6c185cd1b0917be1a0812d05a61fd440d85ef18460d7c5d3812b01862fbc055875c81e7005c07945ef8a1a14243dd882505ce171a2f6c5b701561d6a2f4c5b70b16207a2f3c7150c7a17aa069c341067e0cf46ac835d01a517961a0833f1ada137c6b385e51add034e19f833d068235641af8d6d1aca137c6b38d6f1ad6110c2db858b103e171424685c709220ca419380d28bcb35a430385510b9a206a2eece1513e21a521d1c1a907460eae2a8858b1b010e8e6c3858b1aed06a66c18d890aa235ea0c5c18b019627b419089ce82bb0e940d4414180aa05740a0435388a2196a0a0c05502820e320aec3ab07460d4c0ae45978b9a13942c585971045137e05084df0ba70cfc1a08d208b7f042c3a344df80f60e9c1ac815b06aa0e22050c33d09bd01ce0298072805b026c02883390142095c016454b88420a04209854b123516d60b9824b0ab2093c09083348b53122c1e086ac8293033c0bf8051029204fc13c82e1149d16962f58dc7123516862078dc70bd50b9660682e51945097e0db87b704bd166e1028bd28a9334c427e8d388a8b12ac12843e383ea1c1c2cd42e98bba0f8a096c2e9074e04b21e9c3ab07460262185c30b0a890ba609682e906ba0394258825086170c2c2ee85490642270a096c3d307120e3417484a700aa04b434b459d851e277c33685868b37075c276437d976a0df4600412d800e04b212fce190436097c2a4458f83ba077c019447786ba11da2c4c0530b0b0e9c16b8ab30692384c20b41878bd217942f38a0a814f014c269807507b6121419c80a7030e119a2c1c41d0db904de2e681368afb12bc05045778a0a06ca254c33f095115c602383bb00cd15b62828bd08acf10740ca86c714a5159626c84cb06ad154e20e8413081515361dd823e801f003c079437986f2240a2a1c20517b114fe02880a6875b0eb4269453d96e6300c2a88bc9018a02ac3aa82fe8a6b2a9c1c783ab013114ce0058dc3048a0bbc223852587b202620a8c34102a213aa28ec309022d146e1d484d28a230f5c04c45078a0a0a9a277c99f0e22246a184c2b90f4904de27d813685db0cfc1764087810e0c22271c37b08d90bb60be82ec89bf0d04689445388a613aa1ccc4ff0732017226dc413049906d602481b489ab0cfc08a82ec899b115c27544bd8576163a254c0470229043e0eb86cf021d0c16182862a89070114241408f867a023a1fdc04907f501862648060893f038c358449d901a1baa245c33d0a3501de0298076891300442a143f5890a0fd223ac487012505de19e8176820703340814037880a00dc30544699422072a232c0cf05360412205c34108150fde20280c487bb002c06389ee8787081448143b583fe05bc15681ce86fb0814608436784be159a1a9c485094e0262180c34106010d3e0208bbc85b7254c0ca42d7874e385a088c1110b6a0ed434f405d80920172109c04f002a084c00642558d5a0652128c4c904a1057e12a830302bd0ace211810b0d6602c2157c33d054d062e050818b014509461eb8544849302c43548194841f074c0ea8b8883f300640a541e7808606d20d4c3a1013106761a081a483330894128419786820f0a0cac33d0321064e2e98b8c81db0b5c17d849301d905a61be885a8223104c140858481db0acc01940c787ee1014050408f8a360f044b9407387960e32033c33d069d018e157814905b6031a010cae3032e018c54c80730326008456b80ed0c761a9c1ca406380c6004c6d5803d068207940318013019e01cc32686c500ce2b747228aab14a62c0a033c063002636ac01e807300422b5c0338aab013629a41dd808e80cf06540c9806680c7018c5608197145205a400c8a83156e074c08841699452033c0d4408f8332064c0478deb06a5036e282819c80c72a0c03186311b3e008456b807306a1018e0b48ab700e6008456b806301b628a413d81e703a21a920b4c6bb03a205a20f3c19703320d4430d801e82d3065c088c43d15f501ce0108ad7083a2bfa037c03d1b55018e1b3836906c6065c0ca819901b6037413d84110d4a1bac09c8995006e01cc4134027809e0922010c1970326008454c835f1452009c30b863b01da108457f403587ba07e2010c0cf0041009e0cb819906ba009c57481d103ae07640888ac08043018c010835d020a))) (q (ReplayFast.packedGroup 6 0x42c10b411d91ca0ee421a40e98006107413b40e78006141a072c3b707c5031600184ff036102f638b83e6814b129c16a40a18c86347a048c00302c101ae25a85d880bf29fc0fa403b80060a9a01bc0030451007617e82368007174c19e83411a2604ac1ac800307aa014c00e80a300d6193c1c584df025a27fc1ae80e701c90076001864f017a137c096840502560d741af856304ba04ca001c11f0006007405e8356803b0d7c01d8341025a00dc0e6812704721d343d0812b06ba0292001c35f007604b41ae801d00be073c249800300f307fc18f89fc800701ac1ac83d106aa017c1ad80990076073c295835d025a2844249835f003a04ac00186f701d2077c519848d091e0dec11d8155023a0c4405082fd0286099c0b6405f86aa0d741af801d02560f440358359025a00dc19f816f0dee03a411c82d302ae12343e087bd0e9a1efc519846f132a04740c380a1092e0fc41cd87650d6e067a00ec03b025a073411c803b039a049c1ae835f00d60d641a0812d006e1d343d0812b02b60074048876500f6112c03c4003868230ac01d8359025a00dc0018bad02562fd406280ab0e9a08e40e681d1017a0d5c1db861e807704ac1af834100762eb46158359006e2fd406280ab0e9a057c0e3805e82bf0d7c1a0803b175a30ac5fa80ab06b203143a4835d1afa075c0ec8d0f04e633b201dc12d00760d640958565018a05e40e38273031e137c4ff835d031a0ac40af418d868206343aa875d0e9206a42e68d7703b2339a0c7c1c704e615941a0835706ba0d6c3f58a0502be06343a887570eaa1d743a484e70af635ea0afc34102be2e943d4881b09ce208a0c6c341031e02ac61083f3031a300a0c7c34117e62fc45f68bc90b9a06360ec87a882f300ec1ac812b018a15941a0812d006e0dfc0bc87c90e9a0d743df83f302be02ac2cc8bf30af61f12052c0a502b602ac5e681d717d905e61a0812d006e02f409584d90d121e843e4876502be00741fb874c82bf2ea42e68baa807704b411c811f006e1d3402f87a1024e0d7c1a0835d02b600743b2835b0075056e5bc8ba503aa2dca093c35f068204b401b806b0dee05e41ac86a506ba08e41b38127056a1e843a687c30f8a1d94273801d1749017e096803700d6057c156835f0f7a1d341f8835d03fa05bc120825b034e1bdc37587ab146a017c6ff87c6823f04ac08f413382f2039208fc35f07ed039610c83411a6634c46648d2f0b361632050c03700d6028412980e482070e2407dc3c90a2103b62018682814301ac05080ed0a16143c3f740ed80d61fcc286881881cb1ef43e385090f85034e5a28ab301ca1482065c3cb0a49028603587b901a61eba042c6f7091207e4223836a806f02840658221068200dc0e580850886174a072c2e701590216072835f010903960358a27006e08840e580cb06821102042c427006e0d74065833f068202146b28b9d01da1e9a052cc0716aa075c6104085867e0d046b285511acd00de1ae806b06be088407d83b504b6109c29080bd08ba0d741af822101f60ed4194808506b60d5c1e885c705ee032c29381cf014a0c844ca864f006e04ac38080e481f7117411081cf0532109c0658221017a11741ad835d155e0d5c04283d1013201ac37b82f70a4e073c052821f091e123451980e900322654327803702560d7c07285f502b6040c0c680fb1c89040e21380cb0682040c08f831d1af9039621380cb0442087c2938341031e03941d181c5096204ca0b6c34117de308c62d816d19750296183899c810b02f422e8221039e0d5c0658527010a0f7c05283070bbd029619f834106be2e7422e8221084e032c4ca8c570762042c3808c84810b02f41ab8aaf06b6021419f83411835021606585270102253401b8a37014a12c4297875d010a1e72258c4270eaa02143cc445d817a032c1a085d30c9e1102213c4270196149c050835d0da2174c0658341088701dc220ccf7044a3032213c2210396032c29382d2884b005c02782708757131426384168197032c050405b80b6041a065c5d3068202be0968d3280d702bc2e9402b84c21004035802b019503961a08c8718422e945f683ab18b102be05780e506ae02821f9cc2518561734614416d829a0cfc1a0877d0f221e1c3c7816d08b90ec63b9877b0a5e1d92072c0e50141099e2e68267101615fc3ee43ab815616fa072c3d101c90c761a08c211aea2fb45d285ed1af10c461a08d7f1752361c5f885ed184904ce1a08c27184604cc6144091876e000c1a089f9062230845f68d771a122e9467282250156074c048431182de03141d58341018a05bc1888ba71846342c18e8bee87570d045d48d0d17e2309418ec0ab03ae1d22188c003068214f42a883f30f4d099e41188070b021f6210fc8230f8a14bc40a411f86820eac2c5880f0f32047c65e41c5868236146c58d7d1b1e26146c6415b8f061e442bd878a815f0e840ad8341067a02bc68940ed83b2075c66e82731a0902be1a08d2f015e04b4220815d09620d046998d391a6e165c69a40af838a0d5405e84df067e0d040578d6501da0c2c2f240ed8bba15a407641c587520ec41a0833f1ada137c6b38d6f1aca17146b584430bd103b619f834119ba359c6b28d0517ca075410282190f3d034e28487b4817b034c050812b01a60d04050812d09be02f46988d331a72) (q (ReplayFast.packedGroup 6 0x11c1df84210701100617d836d09fe0b142008429897a0632200c2fb09fe00bc66a8c650636334a1abc357067301843b8402f870a03442e2829b02fe00bc0e642fb85f613fc19c80cf08010ce617d833909fe03fc200ccd519a6322c632845906010bee19c84ff01a2300437f82d081ff0a6c38089fd05f603fc13c43e9853601e4380433986720b121efc0cf0c9e1dc425983dd87aa0d7c09583dc86730a94663428389e20a0a181c0d11c89098e234826313410b462838bc4858b160c662419983320ce2084c1090201095e01d821587be08545df405b87d2131c25784b700b508de024800908f5052655982d10675044e16c825c820f0cec0b880d308060fa2014c101020e044c014857d085100be017810080d305fc1fe866904ae08dc16283030291007604d817f00aa0ff433480690182007409f43f588020fd433445c5853605fc1f786a113cd16fe0218bc481ef10741d380f6856b0ad452045ad883a0a0a1f8c05507e1168e2288ab2897312e46e1459981a225bc14d817f13ce0fba2cbc45908d5160e66984ff0b05164e1e089e8811f107404745858012002c2c24583847a332202fc05f0b06335c66d850107c5160e2c18cc686a3075c0ab40f78796001c1a4841101ee0d422c1c05f0b0633522c6c4590082071a2c1c4fd09fe33246688ccd074e134c669842518022f1401f85531879160627e8ccc8aff0e9c559817108ce133c26882ef027113fe66a8501199d017e02f84ff19ae149c1f144ff89fe331a2bdc2ff1ba113fe27f8cc88adb116405a44ff832213fc1668cd2830b06440d281b30d521b2c30280e581ca164202fccc71996333c6628cc300be33242b68013030a151c2c4839d02be33320c2cc8b1802335422c83c1030915b62b68053191633545b8845903ae11ac01b839d199a36cc19d8bc5076e0104033456d980215b45b8405f998633246658ccf00be33120ccc9ed0cd1017e02f80d10a8e01545b881d7006e333419d8ab3076e11446e68cd280bf015460083c1044a066402f8ccd07362dc22bcc1d709c515de1e9838c8adb0f04112805e8ad314145c9456580920dca2b1c04316a114f62e5803a85ef0bdc55245338cba0672298c04301b514be28284bc8a5b045433187228a5734ac0218bdc8a4b010c5e545218b460792281c5031a59146614782388a2315b45ef406b8c0e01ac1ab44a38946348a15dc2bb198d143e1c38d28826f31d463e8c7f026e31da286c0410075142e01f8bc08a1300fc5e54507807e00ea281c2391a4d13fe01e811489cf04b469644e3844a140404844df8a02306226cc045181501e624980790399132e0dc86fd0375131628185051aa113062828d56896b0a3c63d42bb8a0a3352001c2bb000512c619484e2894f010c0238bb4894714146a144978a0a340a246c3a70d05034e1d380d28633012418c448b874e148a088c4130221120e08a827688ff0ecc23ec349018f1044086401f8216007a016c0c700590966004825888f7115c12cc289115e0962237c04309a910b65ea8da91711017602e88af0859117630481ea868f10741a3445b80a23742225c049055d110e22b804907cd09ae1dc8457009209aa220c043087f36cc5e9402d82fe00b221dcdb3177110d66d98bdc8867011c6904431807e2f421bbc03f17c10dd61bb83751b99056e1798582811302240ad4427883a02e2206c04503d610261e08592880b154c62241e98156075c50481e881ab005c06a43f7993e04b465443f383a628821f8c0cd1ba10f8e662812d199d0f7e020804517650f46020821e832b0654166c6c70d52107416643cf86760edc2c843cb95660cec22883b71b990f0e35489ba83330f040cc435386a610321dac041008a2ed2039c3a900e614ca1d8c0170752091406a84a287470ad4206439b802609c2057c0af1a250dfe021826a85cb140c172437b8a0a0baa1bcc1ff0391067e20f819e850b1044142434793d606521a0c5590a3d0cfe4ba81948413108c104418d9942328c0c68caf1956115405a8c38867b1b140d8431d808e02f605e826a831f14140c7417d82fa06420c7c0db03220edc363818f06ad0c6e22a8300851711541454311808e00ea049c09304f10c3e37d816a860f10fc0ca42ff807a00ea17bc66503650bce6cf816a85cf0a3409342e58772065a16ac04708b50ad636281e48007000c2bb4169800605a2158c00305c90ab60018378826f000c09b42a780060bca0ccc0030331021e001808684ef000c218426f80060c6a133c00308650996001840884bb000c28c42538006120a0e0c0030381000600180008117000c045423980060d1a114c00308f5087e00182fe81c3000c0704217800609ba105c00304c905f6001817c8413000c10541eb800607aa0f4c00303d1079600181e48367000c0d941b1800606c20d2c0030349068e00181a28323000c0c8416b800605aa002c00300090196001806483eb075c09341c7883a0f9a0e2c003079d06a620e819f8bc206520c7c41904d104560018114831b14146574187851e049a0bcc43b0996092a082c101138204120b6c1210ff21baa0b0c5e70505057e260848a82b71af405d412f800604bc2db839310da15e20abc41d0dea0d420aac4130502267c277847d0cc215fc187414388420a3c2f58de513bd04ce001847f0785049e0018208823f) (ReplayFast.packedGroup 6 0x126c02482ec8247025c01480d1024606342e58d1308963482091c02901a2025c09a8ca3024601040398bd28277092469b41238b9e00ea04bc029012e0f7c23b802f0276033c068818d0a5e1164091413b8052025c1ef8477005e0024068818d00ba34b204bc02901a2025c0ac818d02ba03d4320813a82bb025c688815982b2057428284550052034404b813b0319057604b81590052034465085970052025c27041598052025c69680d102b209d43f64159805e08dc0c6413b8092096209bc3431a39025e04b813b005200242c4813502b2145422c86490602347204bc029026a00242c4813b00e60344067813718f232a45ec841f012d04de068815902ba033c2b3813682bb12ec0af8ca6827700a409a80cf0275056628083d48277002468f8d5118fe16240af8d4a826f34746a78c7d02be352209ac2330fda01d41ed83fd027624bc182412398e20c04695411d833e3192015c02b0dad045e2108238818307640ab402f898a1702014c02908ee00bc69982a51a42110415284d51a4100be0148477054a00bc0c6811700520a94017818d08ee03042e08d2d08b202d4694402f80520a9423b802f023a31446228c53185e131418d411d805200bc23b811d098a048c09a8455005e36cc22d8357076e04dc1bf8434826f11542108381016a010c5ed41359b66116c1ab8bbd076e14c2091cd511b6611bc5ef411d805e01ac1528c711a4e34ac69684210b9a36cc22d83570a3a2e1408583551169045e62280c1898a12f2030c01d199d00a60308d1300520184051c6411a22025668f84550196310a030c061005202542e5818d036a348204ac061005202540c680a30fda1c240e880c1013e0adc14d8c7c818334b4622845908a634a2051c0a31a5634b42e085668147131404f826b1a9d027e22b8049038d025601480610b06322c66387ed05360adc632406180a2374405187ed051a08cc02880610052171404f8d211a6e31cc2208094813f1fb414c828d04661c2402880c1022e047422a809f05f504761468c531aae0acc5c94117851a34ac62282b3170903062e2870903a231f4617841d09de31ea051c0290b8a10bc05185cf1a4234dc6998c471a722e1c63984230b9a058438e811c8147028c060811708aa189c24080431b662f6208bcd51077212940218db317bd0306051841f1a4e34ac6968c45170a17340b0810b051a14740e783451169028e6388c7d18fe183c63c40958846025445c8520813f059429f809f026a030414a8123006605640a3813f08a2059417d40619992160c384823300a200a466a8cc700c236cc22d8bc508da010c1308067076e028a030c455187a1fb4146823313022dc4030859918c9018620f85a0805300a40308d130dae00ac3168d1f193e310c22c80cb816a346a030c6d7005601842e780291b660276651850d17a50186030802900a615fc03086d70056160c0658db30432151c014809d085e0e2a065c02900c204dc04ec5471b660a6c0e781cd092607fc0c5809d0629018608b8d1301961b5c01581170c5a00a40298061156605c419d845108ce0edc2438b450a9e13d468e81cb02ba0884210840f0d820b3c29c8d1880c3045c06586d7005636cc16282911a2e347468c86d7005618b463782170602108432e84510356074403041178052032c21786d70056045c2e781491a6d06862cd8d30829305ac6cf80b118e5045e36b802b0b06014c0d0833b076e2acc22883a70292045c0888c2d186a377c61941a18dae00ac6d985470b0608641c5864703420f4463e41a19b661b5c0158583083a0f440d281b10cba1b14207845100c207440d581a10ace31fa08bc1490795025e0208096819700a46d985470536073c0c583d9013a0872030c1cd03960a3406583f912320c3a014c6d700560184162862d005210bc0298db308b631bc6898d1d022e2acc2288300822f108410c8291034a0d0c32e8c43035e06ac06b81d1113e073414a811682bb30c405a8c8080c300a403086d70056014c19d83b702ba0bce2e7825482bb0cec1db814918f231f42d982f313d1018636b802b02ba34cc01486d70056160c030845b02ba31cc2e78c47036206440d9863b0c3219941e28365051a07340e8899f1a690f166bd83c517550d96211840082bb1b5c015802902ba0f541e88c7882bb018401481378c8e014c16586470362188c63f8137051a057209bc1cf044204da165c41f0362065c36282ca8053014c36b829b02fe00a42e240619b66116c1b2806087970f2c64444018bd608e45d643d58b3e35121e8c42b02d50e2e28e8c4d1a9e35145c68c79083a150c085889e868b08bc2ed415d8b5a31f2065c053068a0e2a015c05307b608cc01584d280c3014c03083d9019605742dd406180a601840ae838c8317014c1c8838d090a119c256818a85f7107c32a402b814600ac0e5428388ce062e02984c907b227ba00ec527003902f614784210506294a00eccc905f6330c66a801d18020b141af8b7106ba15e4665401d89fe0b1400e818b06da063435c80490179062e00e82c5198e322c0958077178a0f44666406987aa014c1af812b0315007616284ff070a007466a8455017a010c00b8bc4803b0b1417d8cd51986331c00e8c6519a6108428c401d87aa034400e806885f713fc16282fb06da100421480d101fe33546008cd318ca)))) (q (q (ReplayFast.packedGroup 6 0x21c009836901e2086418180a518e634dc15886ab016103c608b8013060634cc2068ca2810f303407880130606152415881b2804701ac0078023010e30341a5821901db03d413583a7000e0d2416b80a381da0daa043c00f181a01ac0078087014603c62a480d7860e3482060c5490075028e2a48c73097e06cc14d866501e607340d0871a810f01ac00785490275008e0078c0d00d6003c17983c11a65003e0358023001e03040438137014603fa060c00f073600f403340a585360a7405281ce801f003c06080878592021c06b40c1801e066c09b400f8026003c18180f105420302078c0130606003c15b82dd01e1028e0ae80d1014637420aec2cf084d04de0d982df01af0634068857a81830644157803d076a0b345ff408785f630742b38c1e804701ac011808701820b246058c1703523062060c06b0046021c060823d1a560b546ab40c18336143c03c80c10566144406b80fe824b17c463840d7883a091c06b40ff898234aa06bc03f0809030628780c1094614140ec81571aad03066958d23018234a2043c08701ae03d41508c17182a107426d8bf681af2d4c60b8c0f01823052043c0d7010e0ec407a80eb01e200f40ca80ee81e3109c63e80ff17b9021e06b834b03660b7c0438055054a03c41db825481e30e441c6854507420c2a06bc0f10762035c09280f5876203d2092c30501b603fe14d81cd03a203fa091cc4b09fa314a07fc03f05b2109c3318aa51a9103c61a580ff01ae00f413580f081ff035c03380f181b60a6c05981cd03a207fc1848465083206b427e8d491a76055c6a340db98fe13f463b40d78696107c16e803d007e09ac1cf8304810f32b46528cab01822d9a011c06b0046035c0438c1681af035c6098c0b0c1e306206bc41d005e0cfc0c886a90629008e03580d7182e0d2c01180db1a9216a46a7402380461094077806783d6367c1d383cf000e019c1a440ef807e2f72011c0ef007635040118b9081df352427d8d4e81d70bfc16540d781ae01aa06dc3a704d6001c1a4848d05a615840e681cb053208ea06bc23d01ee057a051c03d084d01e62b48b8480d701ac604806b00f204b40518c0b094e054c19b40a3825a0b240be407986ba01ac051835f181a03fc5fc807905320a5425880330482098c146830101b6085c60b842102d606c40ae830f0c721b142f180eb01e203bc207812505f205ec154818d01ae16f406886790dfe080c2538bb681b70a34180803d01b6005c13a800c81b70df41da8c1701af10840d2816b036209340ae830f0cba18e43628439035e03c4077840f0ade05ec06b84710cb21b6c20a40a3860200ea035c1371a2604dc03580a301b60a6c0e681d102f2347c6888d1b08aa048a0bcc1cd03a20ec407a8d1f179e345c3218533154903d61d3823881b703d41d88d1d18de346c5e78421007e102c2098c428147036c14e80a3053607340e881cf0762029468f8bcf1a2e190c17b40a587620e9c19a84030fd60e341c482c7000e384c052839681b7036c07ac0f501a21bfc320824481eb03d40c68c6f008a130c68e40db8a4e0ec40bc80d100aa374413580db0c86091206dcd6301b6320a0bcc1c718de347c68e83f708b2130a044c08902f104de0358137025a0866219853c826f0d7409b823300d604b412c812d18e21c0414d822d039a0d7c0ff81d11a520c24232841909de311209bc06b026e31fc380829b045a07341af81ff03a20c242328419035b35542778c52826f355c6a18d550a96314a035c06b1a2601ac10c806b1a2601ac31681ad026e31ba0d6c0cf0536073c24981cd0476074417e827904f614cc0d64137848a370c20881368433347c68c828b1a21036e5cd8be31abe00fc10e84c30b463582035c35d00d6036c08bc02f01cf10cc01d40db810e00bc06d81170075036e01780ff03220d7c03c828d01ce31c402383bf01b631fa073c4210952140a043c219010e36440738d70810f120c0438d7284330114023803f031a155c37f8be8822f0114023818d0862155437f406b86ba01aa07fc0cf01fd01ae0358263042e04ac08b8d391a6608646978d311a6e06842e685511315045e13182170256057c08b831d06be0fa218ec15f177a0d7c63a8c77033a08142948b5e822f0d7c03c828d007600fc5ef8bd9022e2f72130c0cf0536098212ccd291a56348c2a58c44812f2d142018096825333540948cc6847308e412c411d8576331c66a811d19910c6e2c08cd4862b349c69585931a410c165eb84fd17bd0c0626f8c1280cf104400280670d920d4a17dc56503210bb61da8bfc801f035400742cf807a01141cd818c856f0ed4285427180aa09c2159c01707661a1c1a442a580aa09aa011c1910d52186401142919aae13f46a4408397be14045ec402383b2008c041859084d7041c19d80d30aba15642a0846c82530eec0944261839e04141848119098e11141e3425982f2073a124c11509520dda122c507179d08e62ac833484671154282831c843b00fc102852c842f0e9c341807a806b00d41f641db802e076a03cc079039d03560058245075203541c741c7807e01145e1418b803a0f8a0b8c03f17a5058602182ae826b35542808d4c805704d4015415f8c8e0f520aec587069a05aa0acc4510221048e2298c42812f122c1b38b448053025c014812308ee0f7c6648d331a42) (q (ReplayFast.packedGroup 6 0x82a089c01902260c0c0c4411380ea0f6c228825f03a202d409384b51aa50306008806b02b502c60308bd3025a34d400c8d370162151c1b48c0d1a5e05c42c580c1074e0b5c1b182710272328c34181c10a9e13a2058c0611a6e006429380af17a604b469a8d39037a2e1c0518d310a92085c12e81ff038234bc65180b1029103f61d3847c812f0e9c04b83490d02127207ac0fd0dae0e14034c06901ea0f7207cc6eb0d4a096c4ee835d064e07f2053c0ed00ea134c0538485086e0a0a06cc6a503a2030c07c40d78abe07b452540c580a636aa059c055003200e41d383610b120d241d5829f09ed02c606886d700aa086406c8147027e0e0c230818104be07b4174409d88b2328204ac28703dd01ae14381f103710186030806b1a220d7403580611a2202541af8b851a522a8c0cd8c451a4234b469180b503ae116465086e5022d02560358d2900c2344400c809d06ba348c6228d21082634b4058867300761c342d385730b1634aa035c09506be0254035801901662a8c0cd835d01ae313c6298b571892312c22a85b7018a07d4137805d0da60a3415e851304f209ec2ba8c5081af035c01d805d008e32bc1c28c1881af115406b838500ba02d465540d788aa063c02380d6816702540358019013a0d7405981a9007502ce04e80b3070a044c6578d5508ae02c2089c505034102ce0c78bdf172630640f48d42812b01ac0308641012901ae69c85cb003202cc5518d3104ba06cc0358323194501ae1c2806a8167172c00c803b013b269c068811c80c302740308aa3033602cc6228d2908260bd469540b3813a0184551819b003202cc183805d07a205fc5fb40b3813a0184551819b003202cc025812f08aa0b5406bc0b5182902ce04e80611546066c1758c7b016631fa04ec061154634840cd805701ae303421f81b5093501860308d211a5a31146948413013a047415a8ca0813b01846228d211a52034404e8b8508b60414089409d80c231146908d29013a044e2a98d2a813b31146908019020a026c638841f0b4a0a3c29540618032018404e80d108b6044c082842701fe05da089c5cb026d018600c8061013b02740898c3903520172089c11d084e0794362821d0a1e0174655409d8b960272030c0190236044c0308c530352067c0bf82d517ed0186030850f02c22f6a030c11300c2010c2a981e50d8a06dc6ab40618a2201845ef4113970e172c5e98d390086044c09d82031a6504ee00c822106c2311c1a581bd1a6e0824639809b181a04ec0b183ab07c9088669a8d2f03fe34da089c1131a61087626681b71981030e37580c30d49085e00c84cb05c2085a10cc26d05861bac4ee86a4842f26ac4da8348842b08545ed4209851e082210acbdf17ae08362db84fd09e60692105cb9304ba2e2a025c04b1b5503f636b83dd01fa193a101c043077219da0ffc1d704c904ee125824f02760cbc11a41f397be00fc60c41cf8ce22f6a076c3db09a601d40768198838f006405141b788aa13aa0bfc17f185d028e1d382d70072028c1a4402d800e0f8432b802d067106be1d380d882ff026c61c402d82fe0f8401641ad988604b462641a998a6141462241a1823a00ea0c5c0011821056e0f9815a8313034c01d417d98fe290462f417b9a7613f46a1415d82ba31ba0bccb9309fa2e2a0b3cd5509fa351a0aec12d18f1056e1de80ba829f2f3c0008c08827704842248234826f0c1c606407f844201fa097c307183104a616a8c0e823b0cc418c8ca0822f31c40c38d2a820b129c2188c0a81f30b9c13c40f58966193a079cd1b1a3203c610584e30da607440dc81b704f6080409740a9808602a2034c35900d1034e06982ec81db135c1fa40e7819a171205fc04b017d038e2928cf481ab146c1d8407380e60352069c0450a15031e02484d8805300a400740b388260aaa043c087180102c633986c909d5021e04382bb016200ea03dc12d00f612341ae89a1012e0ca407c4087810e062a058c047198d02961eb85590176113410683d30b8614d2043c00f0696021c1b6805f0762160c01c831b05a1021e05282bb010e332420e815b09b630fa052cceb19c20b54678408799be33a42a68cee80730e9c2ac8687062e034a007c039001e300201cc00f199200e40078cd2807302c40078039010e0aec0ad8cc6810f003c662406188aa02d201cc0b10072003c06880551ba209ac18d8055001e0654662403980c200e41b480b1001e09843928c5d029e31aa030c0b1001e127c030818d0d72103c36186af02523312030c0b1001e0ec410a8427198900e60588061001e021c05980a50072039a052c00f014a031c01cc0cf053607340e7803902090296007831b014a3192059c00f00c202c404380e301ce033c14d80b3039a073c0ff82b90209039e6338c6b0a9a31a2071c061001e03b418d8261018f319c62e856718d5021e058800f01c6021c063811d1989031e0078cc5047a004c18d83a706c60b5c0638138810f02c4071842f001e127c03080e7031a1ae405b816712b2062418f83210532021a073c0b100c2003c076831b0762095a058c061001e04b415d80e7001e334c00780610162034437f812d05760b42058c06106be003c1308c65025a063402286b9098501860078060810f08c41bc406b8a6e0452011c2eb06ea130c1b884a4801f01ac0078023181a) (ReplayFast.packedGroup 6 0x26427f4089811201e602680930b9e13fc02a803f00e601e409a4089809a024c02a80cd00ce0264043800f015602240518cf919ee33fc0ec81571a01028e044803f014602b469a8d531566106c20e8451039e0f9a051c03f1a7e032c096803f00ce006c01c80a2819700e469740ad807e04b403380cb1a6e0cb41d38ab309160a3423a80ad14b609e2065c4e5007e019c00d80a2815700fc0968067003633cc6898d1b01561394051c079014502ae0448d14813300fc033801b075a03b2049c04d0576019c00d804d00ca02840e985cb023203fa044c03f02e60d04248855901121fe4049406581ce003a026c0d3002a0154050829b0099018600280ca809b01940ee80070296013401f80cd00c204040c181810242163c0dd82e30a46147c1ff855b05460ebc04c4061809a019c00d806080cb001c018404d809a077c4b2404d81a60334026800702ea268c100805100aa00f400a8c0519ea2f2c03380ab03d6019430a836f04ce059408440d3819a24f205dc0cd03f5028624b8cf4807f02840af819b00ce035c00a80d506360c140e980bb054200fc06940bb82be066c03a84510142035c03380150636074c091854908a6059a050c19b02be00ac00780bb014102e60fc8028814302e40cd815f025a028205cc06702f602e406b801503ae0c6c0918291021e197c4cf816681af340c27e8cfa817315240cd815f0056003c0138305054200fc05c841d0521020e0778c1680f32acc1d3815880e731342808c5280cf019c03c819b0b96004c1af864100e611fc07f40738a2201cc6968043084e03fa039c0130a0a020c0398385023901ce282807281070414039c4271a55019e039808303262e4c5c3812d09fa2e0c5c583a70836134c5a8806716a502161408453133e169c15f4083802a020c09680850636152406b812301e60fc406d810309fa190c20f84ef1a8d040e0968d1f083e13bc6aa40f3810a020c23c80f3008a0104150851b060903ce04280d7010603cc15080d3009e0c12079c4d300ea0e9423384ab06d2094206bc015010a0c6c0ea836902f5034e0008663002a0c6c55282a718960a046a34085810604b42938013074e03cc20d82d704e2034c1a48411000a1b240428d1f1a2629041fb4085869219dc1db80f88107057c2e780f308360d7c180808300ce18b2039c07301ae02140af802b001e12240bc808580e600a406b8073026e00ac09683a700320b5c138808509a213242338102826f01cc2448192826304b40e340d780e601e4244802880e72dd467b801306be33cc681849709fa33d467d8589083630140338bca809f013c0398dd08177009c00c81e30bae02ec35287b701ae086a05dc1e3017627d41de412f8052330a094c01519a9045e08b84e7005e01ec0af411786da04a41af835d0b9606a46ab820f022d04a600a82ba823306a408bc1550a1d044e00a8c3c80cf00fc03340fd87ae0154230839081f3105c0988e130711026e5ae809b16c903d620e850505b503ce00985888117108404581870b3a1b242d5840e81e3011c67a40d9864a0e3a065c6f309d9031635483ce813b115404e40c385020832060cd43025234ba059cbcf0082327a058ccad00822f72051cb57189e310c6288351189101862278118802b018401380a300c2012c00a409780022fda025c07b012d0056051815f002a018400c804b01620d7c68f8c431a2e03cc0658c0908b2145436b40b18096006403080b1189e314c0d68c43189603c407a8bf68163012c00c80a300c2030405880b31a3e354407a81f3043d030602580190146018468d8d471a9a03d40e7821e8163005402580190146057c03081bd082602cc05a820d0162116413d80f90a2902ce0af8bd71a2e03d42838c108163083413d80d880970064051815f002a0f44059804b1a9635440588c7e8167351c6a68c7b016301bc10f404b8146057c05881910d8e005400c83d100c2104c52084bb0dae012c13d8215041a062a058c0190146057c00a8061189e314c6258c4d01e20f445fb80c5185d012e1a580190d4a030c0e882790dae0a3408b81c2802b0184058821300c202c40518d331a7234c469a825d0c3200546238dc3075203c42088145181a0834247804b04f602fc63986a50ba22e1a058c0610162344c059807b1a6102ce0588d13014634cc69a8d3900c2006407880f5181902c60518d3900c20d2c0588097803206bc059809681632f4c698825d0382328c057c0190605028e030802700c2149c051800b015e06bc09780a300c2161403080a3015e04b40588d1b1a3e1454321856c8163028c03080af01a202c40b38305052211e402085528163033c08980af8a4e02bc5e9849b097e34dc020853a8147018429380b1014600440608c53035a04dc62580fd18a104de29381ad09fa09743548395185e31441f8856718710306051801100c21b5c0588137018204b40d783a704e2045c01e83490de21a0c14f854f07120edc33b8d1b1a3a235c68a41378146004403086d7016204b408b81370321045e08b83c3029d045e5ee8001182d028e0588061025a149c00c80a3022e04be62981ad1896314427e823c822f01840968019014602c408b86d7025e04de1488167060a0a8401f8553014104be00c806f0075045e030812d0032028c05881130522059c06d828f082610844f185a50d8e))) (q (q (ReplayFast.packedGroup 6 0x2c6a984210016019c3628a531aa900de00180290012052c0678c7518e209cc2c2815d03a200dc63b40038016000c067806918da33cc0208cf506f6340a020c069000633cc0688c93019e31b4005807d008212e45e5407d800601a4679800b019e0b746364069800603446498003001601a42c280ab19e901a600180cf18da01f4005800318822f2c0a68069180a094c22c8d0280d3000c03e8bcb19f6002c06780d1073201a467a407d800603440958cf5031a01b6055800b8006002467b8029029634bc69a8d37005202240e88272800701b424d800b1a42000c69c407981c234d2005c07d00da126c068801b00b2010433282b117a6370c1d484470dda002a036c07d019e034403680791782317c0c68585194e027402d8b6706be327a03cc06d01a2002403c811d017a01746968459098634aa05ec079019e002402e8c7080f301b403e80cf0b0a01e45de834f18ee081402a82ad0c920d7c5af407980da161403c80bf003601045ec80bd17b902fe03680d1025a006c05a80b280f32f7c6a58041043e01546a8812d1a3d01b6068806d031a01b4004807900ba34b203cc0bf00da01f406780c700f231c2063c00906ba017469181d5014634aa05fc45900da033c004805d18e211ac688406d819e03446e1812b0822019c01c806d0d8a367c0be83951a3e116464f407d802a03440048087003a0e746648c8b199e335422c807d0a360174663407d803a00245e2805d0082331c24083e280170024005807d017e08044818b868187149400d4045808a006a007c00f03cd02ee0078184816f003c23d40b5801e03aa056c00f032902ae0078236814b003c1a3405d801e0172051c00f030d028600780e8813b003c0994099801e05a2049c00f04790246007819c8117003c0cb4089801e0992042c00f061901fe00785b080f3003c25e4073801e08a2038c00f016901b6007828880cf003c0d84065801e068a030c00f0279016e00783d080b3003c0d940238046246a02ac00f02ed013600781268097003c0484049801e0c4201fc70500e2072a01dc1e10d7500e6007816a806b104c0614031801e0692017c00f05fd00ae00781908047003c19e401f801e06d200dc03b001f007c00d800f006217c200dc00f070e008c014801b001e0db401f864115460d7428880ff0946010c210806d03d5008e01a8497001d006e00d801f8b92003a00dc00f006217c400780230982003e00f801b0096003c01a802f005633da017c01f0036012c007812d009100ae015801b003e012c007803905b900ae00f801b009600bc007c02b001d012e00d803500521752017c035006231b200dc01f0036012c01f401b803e00fc033801b0261007e02a81a9009a018402d86c10d7e1854317801f0b96104c287401f80ce042c0178035014200fc06e80df04f62954288810500b21c240e8801e80c30794362805b8a1e03fc4d485ca80ab00d403f404d806231c2024c03519e500e601a85d5025a00f4018803f18da33cc024850900723012024c035007e283c0df83b708a2223c67b4035806a06a40248035007e2fdc1f58072809300d40188c2f006a0124629806703a6311c0458c508093044c01ac015006a13fc00a80350576021c1f5803e80730f6c19d4035806200d403381d318e631fc01c8c7a806b00d4033803f0092173c69a833301950126033810b03a610f40a18d528073104c04240358b96019c0e98031024a050c07f4031807206a40338031002a00fc01a83b30072013408e82bb038a0a04287403180ca00a401f8035076600e40268019029601e414e805500620c9c0e8816d0a9e047403084a2806b012437b8029007201341a4801700ce028408e82bb03a600d422e8640806b012437b80390576019c03c80290142074c01f8349002e1444026811d031a006c1ac811700b606a41ae835b016e172c100814d02de00d404e8523092a236a03cc039005d012601c802f009200e403c807f8052028203cc049007200fc00c80790141019601c80a0809300e4026818d082200fc3418049002a00e40268067007e0aec01785cb0a1e074c2ac8373074607ac15384a30cde1bc404e8d9f0502039408b8c54809300540328049019e36ca024c041009200e4026803f17d62f941958bc717ce027408840658072031a02dc2ad00cd00e601f806700360194003800b00a60e9c1a482d700fe02241b5803900b603e2044c03f0806123203fc07b007d01e602a82110799019603c804d007e01941c6838f01b20f2426782ef090e04b45a28559027101e601f807900f618b203cc079007e0d2c0834079809a00fc03383a7156606bc03d84ff0c5a162406c8029090e175424581d30402182442f40558e5a0a74019829700a901961d3803e80ab0a742c781cc809b028c049805500ce006c026806500f203f403f81d103b2074c67c803f0ab213e4052844d0aed01fe044820100ce028c049807900fe006c0268065007e02ac04c8c04815702241008067014606ac331809300fe006c0268065007e02ac2128509022902ae0448201014601e4049803f013302ac1468055019a0cec559845f054603ea03fc0a30126019c00d804d00ca0224100803f01321754055828d01760fbc03f8445028218b203fc0670146022410089030cbe367c055828d00fe199a055c3f300cd028e049804d010e) (ReplayFast.packedGroup 6 0xd45ed40118002004400283690012069c014800b000a1394011802503a602746a4815500410096000800900662e445c5808f16a5008e00b802716ad00860d380290016351c04e8b8e802731f463d8acf185d001600481a70052002c0028c4900ce1b146a08d3f159e0094000835f041d00160d38029001607540028009002e0164032802b0046199439380211772314c0098c4d18a22a942e680931896000403b8c45189e115403085ae8043069c014800b03aa008c1408d53034e00a4005801703aa008c14080590cca0024049800100422f6c03d8aa51a8d00860d38029001607540118281003600840218d28800b069c014800b0012005c0028001005a015401e80bb000e04140568082805b00240028001189235040648d3e800b0d7c02c812d002e0014082802d0239008600b81a700522f540658bda8013311c01c8c0d00760084004403b988e00841af8b868073005c0b8801a8043069c014800b03a600fa00bc017034e00a40058041181a01cc0a98ca2802f01240d38029001600840e98017008e000401c8571003600f401d807d170900ee1b480d508122e32010c1a70052002c0238001004200ec02580490ae201341128c4501aa3132024c0470002024c0208c168077011c00080931aad005e0238001034e00a400580210092014401d804d002e31fc0518d56802f005c037801a809b069c014800b00ca00e4025804d0036008c03987271b3e0bc4111808d04fe09f404589e905261a3c34686910cf20b0403f403b80a202040238001034e00a400581d5041e013c01d405180ae069c014800b00a207540e980aa80a30124048802500461974365827f04fa06ac69f81a70052002c0258243009a0bc402b802109ba180c33f8685040e11cc1134049808e00040d380290016015c6298c4903aa012404c8bf6809300e46cf80590c0a024436582d509c6311462680e50199011e00b81a70052002c1a5806d06ba011c6298c4917ee075401584e3035a12a4622404786ba005c03681a70052002c0238c0f03aa009460a40478036069c014800b06ba00f40238089041e00940958d28807f009469a403b8182348a017cc45082634a2013c1a70052002c5dc809d1895004e04b8bb88017006c67b800b19f6340c0098cf501c60aac20881da802700f4015800b19f601ec06280008007000c020819909a213242318062802300e46cf802f079d002e67f8cf7188200d468140018002344c68f8c4308aa01c468d4001801600a40008cf28017002c68880110082012460440118016344468980190056017464f838504923022005c0af193e009c08d80b2800300045c18015198a074c06340019a2200ac0008075181100060278001179d00260058009019e01e40148cf500d2030a005c079007e00260058079019e002467a80110026006401d40139a0233fc01586c7083a2b3c36f8003186d00460678079001233d40058b770022000c05840098016033c0048051002600645cb802b0d8e016c0738b69099a2d6202dcb9916c2108436f838516d101460098b948013002c067800900262e8c5d0810d08262d6a004c0131722002c20e844300160144009800900320e145b78b6d09320282004c41d003201042b1800880a300cc009803300a20044034800b00f2033c67a852500060da405b8c9a80a301e40148cf30066033c03c802919ea002c001818d08ae0294068403380f200cc01fc02916e900ee02d805d013500ce0058079019e00cc5c08cf516f62ddc00c806b083a00340208051169e2d9422b8621094202140548b7f076e0e4c2da8b7c8067002c0678b83006600ec0fc8baf0fda0a6c5b1837b176100ce5c8803b0c4200cc073829b0f662daa01dc1f9173d00ce1728b5e801701e40058b86802700a400880328017004c0058cf7006702540f0803b102e101c019803f039101e60678015000e2e1c6648d2100d234e45e980030026007c0c683fb07260d242088078800f033c003804101a62e0c5c98b85083a11542b183e681a7034c6888d2d17a2000c2c6818c81a7000c009805d0319001e0678b9100fa001c01e80511a5602dc0c640d180523402067c053019e01f45c18093170d033e03a8b90803f063400f8c44819b013c5ab40bd805602f416c40cb979607540128bb8815702ac60740c79a36009462140b38166006a05fc02f001902f601e800c806708ac1178032801b006400640b180ba3252001c00308b502ae001842c8133000c21d4089800625aa03ec0031ba101d6001854680db000c6d34069800636a2020c0031b650036001800c805b00b41c240378102021a018c08700ea0b12012c1f70061008e3288030801700a467b4009850a0432001c0d10012000c014814b004632940128009000600a400581b903a2008c044856a801700940118003005200240a5800b019e034413d8041185a318401b8c628083000c014827b004a008c004814b001603442108041197e30ec209891b0d7e18bc28b848916d5010613d80250046002c0688cab187200de2098098804b1654011c0230016033c02d8c2f18fa032463d402380da000c01480090296002c0118d151a4604ac0968d4317aa34f41898276804701b401b800b004a347462184210046346a012c06d000600a4068848904e60744020808918a22e4469580250256185405881ea8083)) (q (ReplayFast.packedGroup 3 0x331c2df818f0251000e0018005017e332a001c0b90006001401b8015001203c400d40098006001401b8015003201141818c92800f001400e4003800a0024097808706ba30f40008cd519a6001c20e800b198e09a411f809f0d820edc64586390006047c632400b800a30f4018845100e23342004c0150032301467f800d070a00f402985b902a2007a002c00506ba002c0008009001e34ac017810c801f003c0058009002e2ee45ef8bd108aa01c45ed400b834e00a400580010012005c008806700aa02d4362803d002602b403e80a70105004600080111a9e024c00440118002002400b801117722f7c5ee80f717ae) (ReplayFast.packedGroup 1 0x8005017e3322000c003000e000405e800700021394002802900be335407a8cd2800f00141a580bf025e021c00383e30082))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24903 : (runProg 6 (evenMask 217) (s24903,get4 s24903 0) p24903).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4485 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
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
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h57 h67 h74 h85 h89 h98 h100 h114 h115 h121
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u36 := (R u100 Z1818 100)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
  have u122 := (R u121 (R u113 (R u89 Z2928 89) 113) 121)
  have u123 := (R u121 (R u113 (R u89 Z2934 89) 113) 121)
  have u125 := (R u121 (R u113 (R u89 Z2937 89) 113) 121)
  have u105 := (R u121 (R u113 (R u89 Z2939 89) 113) 121)
  have good : Claims4 f s24903 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z4669,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1095,Z5858,Z1095,Z1095⟩,⟨(R u112 Z2071 112),(R (R Z7083 u21 21) u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3326⟩,⟨⟨Z300,Z4921,Z300,Z300⟩,⟨Z1327,(R Z6184 u74 74),Z1327,Z1327⟩,⟨(R u48 Z2364 48),(R Z7367 u122 122),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3533⟩,⟨⟨(R Z559 u67 67),Z5146,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1602 96),(R (R (R Z6488 u21 21) u85 85) u123 123),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u49 Z2692 49),(R (R (R Z7576 u21 21) u85 85) u123 123),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3830⟩,⟨⟨Z762,Z5476,Z762,Z762⟩,⟨Z1897,(R Z6816 u123 123),Z1897,Z1897⟩,⟨Z3018,(R (R Z7824 u105 105) u122 122),Z3018,Z3018⟩,Z4161⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u36 36),Z4725,(R (R (R Z163 u2 2) u3 3) u36 36),(R (R (R Z163 u2 2) u3 3) u36 36)⟩,⟨Z1148,Z5956,Z1148,Z1148⟩,⟨Z2205,(R Z7152 u105 105),Z2205,Z2205⟩,Z3384⟩,⟨⟨(R Z348 u67 67),Z4961,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1420 32),(R Z6266 u105 105),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2408 48),(R (R Z7426 u21 21) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3620⟩,⟨⟨Z627,Z5194,Z627,Z627⟩,⟨(R u96 Z1645 96),(R Z6620 u122 122),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R Z2783 u114 114) u117 117),(R (R (R Z7660 u21 21) u85 85) u105 105),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,Z3864⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5570,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u98 Z1951 98),(R Z6860 u122 122),(R u98 Z1951 98),(R u98 Z1951 98)⟩,Z3107,Z4259⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4757,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1201,Z6040,Z1201,Z1201⟩,⟨(R u112 (R u100 Z2273 100) 112),(R (R (R Z7215 u21 21) u74 74) u85 85),(R u112 (R u100 Z2273 100) 112),(R u112 (R u100 Z2273 100) 112)⟩,Z3433⟩,⟨⟨Z382,Z5060,Z382,Z382⟩,⟨(R (R Z1487 u21 21) u25 25),(R (R Z6401 u21 21) u85 85),(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨(R u48 Z2462 48),(R (R Z7488 u123 123) u125 125),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3699⟩,⟨⟨Z666,Z5260,Z666,Z666⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6680 u122 122),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2823,(R (R (R Z7676 u21 21) u85 85) u123 123),Z2823,Z2823⟩,Z3885⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5686,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1996,(R (R Z6934 u21 21) u85 85),Z1996,Z1996⟩,Z3182,Z4403⟩⟩,⟨⟨⟨Z267,Z4854,Z267,Z267⟩,⟨(R u96 Z1244 96),(R Z6100 u125 125),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2336,Z7301,Z2336,Z2336⟩,Z3493⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5097,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1557 96),(R (R Z6464 u21 21) u85 85),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2487 112),(R Z7544 u123 123),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3765⟩,⟨⟨Z721,Z5306,Z721,Z721⟩,⟨(R u100 (R u98 Z1856 98) 100),Z6770,(R u100 (R u98 Z1856 98) 100),(R u100 (R u98 Z1856 98) 100)⟩,⟨Z2879,(R Z7790 u125 125),Z2879,Z2879⟩,Z4053⟩,⟨⟨Z1018,Z5792,Z1018,Z1018⟩,⟨Z2022,Z7001,Z2022,Z2022⟩,Z3264,Z4525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4689,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1121,Z5867,Z1121,Z1121⟩,⟨Z2084,(R (R Z7109 u21 21) u85 85),Z2084,Z2084⟩,Z3333⟩,⟨⟨Z310,Z4926,Z310,Z310⟩,⟨(R u89 Z1338 89),(R Z6198 u74 74),(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u112 Z2378 112),(R (R Z7395 u122 122) u123 123),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3564⟩,⟨⟨Z565,Z5164,Z565,Z565⟩,⟨(R u96 Z1606 96),Z6572,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2748,(R Z7612 u105 105),Z2748,Z2748⟩,Z3847⟩,⟨⟨Z771,Z5501,Z771,Z771⟩,⟨(R (R Z1918 u97 97) u117 117),(R (R Z6823 u21 21) u85 85),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z3052,(R (R Z7828 u105 105) u123 123),Z3052,Z3052⟩,Z4177⟩⟩,⟨⟨⟨Z178,Z4734,Z178,Z178⟩,⟨Z1173,(R (R Z5981 u21 21) u85 85),Z1173,Z1173⟩,⟨(R (R Z2236 u105 105) u123 123),(R (R Z7156 u105 105) u123 123),(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩,Z3395⟩,⟨⟨Z353,Z5001,Z353,Z353⟩,⟨(R u32 Z1432 32),(R Z6286 u123 123),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2429 112),(R (R Z7430 u21 21) u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3649⟩,⟨⟨Z638,Z5207,Z638,Z638⟩,⟨(R u96 Z1649 96),(R Z6636 u105 105),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2789,(R (R (R Z7664 u21 21) u85 85) u122 122),Z2789,Z2789⟩,Z3870⟩,⟨⟨Z894,Z5583,Z894,Z894⟩,⟨(R u98 Z1957 98),(R Z6865 u105 105),(R u98 Z1957 98),(R u98 Z1957 98)⟩,Z3115,Z4311⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4767,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u32 Z1215 32),(R (R Z6054 u21 21) u85 85),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2280 112),(R (R (R Z7232 u21 21) u74 74) u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3439⟩,⟨⟨Z404,Z5065,Z404,Z404⟩,⟨(R u32 Z1521 32),(R Z6422 u105 105),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2474 112),(R (R (R Z7505 u21 21) u85 85) u105 105),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3706⟩,⟨⟨Z670,Z5265,Z670,Z670⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u114 114),(R Z6700 u125 125),(R (R u98 (R Z1763 u97 97) 98) u114 114),(R (R u98 (R Z1763 u97 97) 98) u114 114)⟩,⟨(R (R Z2836 u115 115) u117 117),(R (R (R Z7680 u21 21) u85 85) u123 123),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,Z3987⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5706,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z2006,(R Z6952 u105 105),Z2006,Z2006⟩,(R (R Z3207 u122 122) u125 125),Z4419⟩⟩,⟨⟨⟨Z284,Z4889,Z284,Z284⟩,⟨(R u89 Z1283 89),(R (R Z6121 u21 21) u85 85),(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨(R Z2345 u125 125),Z7312,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3500⟩,⟨⟨Z531,Z5110,Z531,Z531⟩,⟨(R u32 Z1573 32),(R (R Z6469 u21 21) u85 85),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R (R (R Z2649 u36 36) u50 50) u51 51),(R (R Z7549 u105 105) u122 122),(R (R (R Z2649 u36 36) u50 50) u51 51),(R (R (R Z2649 u36 36) u50 50) u51 51)⟩,Z3773⟩,⟨⟨Z736,Z5339,Z736,Z736⟩,⟨(R u100 (R u98 Z1860 98) 100),Z6784,(R u100 (R u98 Z1860 98) 100),(R u100 (R u98 Z1860 98) 100)⟩,⟨Z2892,(R Z7799 u105 105),Z2892,Z2892⟩,Z4073⟩,⟨⟨Z1024,Z5810,Z1024,Z1024⟩,⟨Z2028,(R Z7014 u123 123),Z2028,Z2028⟩,(R u48 (R u32 Z3284 32) 48),Z4551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4697,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1139,Z5872,Z1139,Z1139⟩,⟨Z2136,(R (R Z7113 u21 21) u85 85),Z2136,Z2136⟩,Z3341⟩,⟨⟨(R Z323 u3 3),Z4932,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R Z1381 u25 25),(R Z6216 u74 74),(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R u112 Z2388 112),(R Z7410 u125 125),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3591⟩,⟨⟨Z591,Z5178,Z591,Z591⟩,⟨(R u32 Z1628 32),Z6588,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R Z2757 u50 50),(R (R Z7652 u21 21) u85 85),(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3854⟩,⟨⟨Z777,Z5520,Z777,Z777⟩,⟨(R (R Z1923 u97 97) u117 117),(R (R (R Z6827 u21 21) u85 85) u123 123),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨Z3075,(R (R Z7851 u123 123) u125 125),Z3075,Z3075⟩,Z4187⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4739,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1192,(R Z6002 u105 105),Z1192,Z1192⟩,⟨(R Z2240 u123 123),(R Z7179 u74 74),(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3413⟩,⟨⟨Z359,Z5030,Z359,Z359⟩,⟨(R u96 Z1446 96),Z6328,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2433 112),Z7453,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3666⟩,⟨⟨Z647,Z5224,Z647,Z647⟩,⟨(R u96 Z1653 96),(R (R Z6652 u105 105) u125 125),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2797,(R (R (R Z7668 u21 21) u85 85) u105 105),Z2797,Z2797⟩,Z3876⟩,⟨⟨Z920,Z5603,Z920,Z920⟩,⟨(R u98 Z1968 98),(R Z6873 u125 125),(R u98 Z1968 98),(R u98 Z1968 98)⟩,(R Z3127 u57 57),Z4339⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4775,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1221 32),(R Z6076 u105 105),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2295,(R (R (R (R Z7236 u21 21) u74 74) u85 85) u123 123),Z2295,Z2295⟩,Z3452⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z5069,(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨(R u32 Z1533 32),(R Z6444 u123 123),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2478 112),(R (R (R Z7509 u21 21) u85 85) u122 122),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3756⟩,⟨⟨Z680,Z5280,Z680,Z680⟩,⟨(R (R (R Z1789 u3 3) u36 36) u51 51),(R (R Z6719 u21 21) u85 85),(R (R (R Z1789 u3 3) u36 36) u51 51),(R (R (R Z1789 u3 3) u36 36) u51 51)⟩,⟨Z2841,(R (R (R Z7684 u21 21) u85 85) u125 125),Z2841,Z2841⟩,Z4027⟩,⟨⟨Z989,Z5727,Z989,Z989⟩,⟨Z2014,(R (R Z6974 u21 21) u85 85),Z2014,Z2014⟩,Z3232,Z4485⟩⟩,⟨⟨⟨Z289,Z4905,Z289,Z289⟩,⟨(R u89 Z1292 89),Z6136,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨(R u48 Z2349 48),(R (R Z7335 u21 21) u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3506⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5133,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1577 32),(R (R Z6474 u21 21) u85 85),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u100 Z2671 100),(R (R Z7566 u123 123) u125 125),(R u100 Z2671 100),(R u100 Z2671 100)⟩,Z3799⟩,⟨⟨Z740,Z5393,Z740,Z740⟩,⟨Z1885,(R (R Z6794 u21 21) u85 85),Z1885,Z1885⟩,⟨Z2965,(R Z7813 u123 123),Z2965,Z2965⟩,Z4105⟩,⟨⟨Z1030,Z5819,Z1030,Z1030⟩,⟨(R u48 Z2045 48),(R Z7018 u105 105),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u112 (R u96 Z3310 96) 112),Z4613⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4715,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z1144 u85 85),Z5930,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2189,(R (R (R Z7117 u21 21) u85 85) u125 125),Z2189,Z2189⟩,Z3357⟩,⟨⟨Z340,Z4938,Z340,Z340⟩,⟨(R u89 Z1397 89),(R (R Z6245 u21 21) u85 85),(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u48 Z2403 48),(R Z7416 u105 105),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3616⟩,⟨⟨(R Z617 u74 74),Z5186,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1640 32),(R Z6600 u125 125),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2776,(R (R Z7656 u21 21) u85 85),Z2776,Z2776⟩,Z3860⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5561,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1934,(R Z6854 u123 123),Z1934,Z1934⟩,(R (R Z3100 u122 122) u123 123),Z4239⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4747,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z1197 u85 85),(R Z6026 u125 125),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u48 Z2254 48),(R (R (R Z7190 u21 21) u74 74) u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3424⟩,⟨⟨Z377,Z5056,Z377,Z377⟩,⟨(R u96 Z1456 96),(R (R Z6354 u21 21) u85 85),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2437 112),(R Z7466 u123 123),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3675⟩,⟨⟨Z653,Z5247,Z653,Z653⟩,⟨(R u96 Z1657 96),(R Z6670 u125 125),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R Z2810 u51 51),(R (R (R (R Z7672 u21 21) u85 85) u105 105) u125 125),(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3880⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5649,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1989,(R (R (R Z6905 u21 21) u74 74) u85 85),Z1989,Z1989⟩,Z3175,Z4363⟩⟩,⟨⟨⟨Z249,Z4807,Z249,Z249⟩,⟨(R u96 Z1236 96),(R Z6090 u122 122),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2314,(R (R Z7272 u74 74) u105 105),Z2314,Z2314⟩,Z3462⟩,⟨⟨Z478,Z5077,Z478,Z478⟩,⟨(R u96 Z1547 96),(R (R Z6458 u21 21) u85 85),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2482 112),(R Z7537 u123 123),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3761⟩,⟨⟨Z705,Z5298,Z705,Z705⟩,⟨(R u100 (R u98 Z1845 98) 100),(R Z6755 u74 74),(R u100 (R u98 Z1845 98) 100),(R u100 (R u98 Z1845 98) 100)⟩,⟨Z2867,(R Z7769 u105 105),Z2867,Z2867⟩,Z4041⟩,⟨⟨Z1005,Z5744,Z1005,Z1005⟩,⟨Z2018,(R (R Z6978 u21 21) u85 85),Z2018,Z2018⟩,(R (R Z3258 u123 123) u125 125),Z4503⟩⟩,⟨⟨⟨Z296,Z4910,Z296,Z296⟩,⟨(R u89 (R Z1301 u81 81) 89),Z6156,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨(R u48 Z2360 48),(R (R Z7339 u21 21) u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3515⟩,⟨⟨Z548,Z5141,Z548,Z548⟩,⟨(R u32 Z1582 32),(R (R Z6480 u21 21) u85 85),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R Z7572 u21 21) u85 85),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3821⟩,⟨⟨Z747,Z5459,Z747,Z747⟩,⟨Z1892,(R Z6811 u105 105),Z1892,Z1892⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7820 u105 105) u122 122),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z4117⟩,⟨⟨Z1038,Z5834,Z1038,Z1038⟩,⟨(R u112 Z2064 112),(R (R Z7056 u21 21) u85 85),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3321,Z4645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4677,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1112,Z5859,Z1112,Z1112⟩,⟨(R u112 (R u100 Z2073 100) 112),(R Z7088 u105 105),(R u112 (R u100 Z2073 100) 112),(R u112 (R u100 Z2073 100) 112)⟩,Z3327⟩,⟨⟨Z304,Z4922,Z304,Z304⟩,⟨(R Z1329 u25 25),(R (R (R Z6185 u21 21) u74 74) u85 85),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u112 Z2375 112),(R Z7369 u125 125),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3534⟩,⟨⟨(R Z560 u67 67),Z5147,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1603 96),(R (R (R Z6489 u21 21) u85 85) u125 125),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u49 Z2693 49),(R (R (R Z7577 u21 21) u85 85) u125 125),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3831⟩,⟨⟨Z763,Z5480,Z763,Z763⟩,⟨Z1899,(R (R Z6820 u21 21) u85 85),Z1899,Z1899⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7825 u105 105) u123 123),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z4167⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u36 36),Z4727,(R (R (R Z164 u2 2) u3 3) u36 36),(R (R (R Z164 u2 2) u3 3) u36 36)⟩,⟨Z1154,Z5958,Z1154,Z1154⟩,⟨Z2209,(R Z7153 u105 105),Z2209,Z2209⟩,Z3385⟩,⟨⟨(R Z349 u67 67),Z4971,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1426 32),Z6272,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2410 48),(R (R (R Z7427 u21 21) u85 85) u105 105),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3644⟩,⟨⟨Z628,Z5197,Z628,Z628⟩,⟨(R u96 Z1646 96),(R Z6624 u123 123),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2785 u114 114) u117 117),(R (R Z7661 u21 21) u85 85),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,Z3866⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5577,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1953,(R Z6861 u123 123),Z1953,Z1953⟩,Z3108,Z4289⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4760,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1203 32),Z6046,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2274 112),(R (R (R Z7229 u21 21) u74 74) u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3434⟩,⟨⟨Z400,Z5061,Z400,Z400⟩,⟨(R u89 Z1498 89),(R (R Z6402 u21 21) u85 85),(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u48 Z2471 48),(R (R Z7489 u21 21) u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3701⟩,⟨⟨Z667,Z5262,Z667,Z667⟩,⟨(R u100 (R u98 Z1749 98) 100),(R Z6686 u125 125),(R u100 (R u98 Z1749 98) 100),(R u100 (R u98 Z1749 98) 100)⟩,⟨Z2833,(R (R (R Z7677 u21 21) u85 85) u125 125),Z2833,Z2833⟩,Z3886⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5692,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1997,Z6937,Z1997,Z1997⟩,Z3184,Z4407⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4868,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u96 Z1245 96),(R Z6102 u74 74),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2342 u105 105) u125 125),(R Z7304 u122 122),(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩,Z3495⟩,⟨⟨Z512,Z5100,Z512,Z512⟩,⟨(R u96 Z1558 96),(R (R (R Z6465 u21 21) u85 85) u105 105),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R Z7545 u125 125),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,Z3767⟩,⟨⟨(R Z723 u74 74),Z5309,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u100 (R u98 Z1857 98) 100),Z6773,(R u100 (R u98 Z1857 98) 100),(R u100 (R u98 Z1857 98) 100)⟩,⟨Z2887,(R (R Z7796 u123 123) u125 125),Z2887,Z2887⟩,Z4063⟩,⟨⟨Z1019,Z5801,Z1019,Z1019⟩,⟨Z2024,(R Z7008 u125 125),Z2024,Z2024⟩,(R u48 (R u32 Z3274 32) 48),Z4535⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4691,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1133,Z5869,Z1133,Z1133⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R Z7110 u21 21) u85 85),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,Z3335⟩,⟨⟨Z314,Z4928,Z314,Z314⟩,⟨(R (R Z1359 u74 74) u122 122),(R Z6200 u74 74),(R (R Z1359 u74 74) u122 122),(R (R Z1359 u74 74) u122 122)⟩,⟨(R u112 Z2385 112),(R (R Z7399 u21 21) u85 85),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3566⟩,⟨⟨Z567,Z5166,Z567,Z567⟩,⟨(R u96 Z1607 96),(R Z6574 u105 105),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2749,(R Z7613 u105 105),Z2749,Z2749⟩,Z3848⟩,⟨⟨Z773,Z5505,Z773,Z773⟩,⟨(R Z1919 u97 97),(R (R Z6824 u21 21) u85 85),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z3054,(R (R Z7829 u105 105) u125 125),Z3054,Z3054⟩,Z4179⟩⟩,⟨⟨⟨Z179,Z4735,Z179,Z179⟩,⟨Z1180,(R (R Z5982 u21 21) u85 85),Z1180,Z1180⟩,⟨(R Z2237 u105 105),(R (R Z7157 u105 105) u125 125),(R Z2237 u105 105),(R Z2237 u105 105)⟩,Z3397⟩,⟨⟨Z354,Z5007,Z354,Z354⟩,⟨(R u96 Z1440 96),(R (R Z6301 u21 21) u85 85),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2430 112),(R (R (R Z7431 u21 21) u85 85) u122 122),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3651⟩,⟨⟨(R Z640 u9 9),Z5211,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1650 96),(R (R Z6644 u105 105) u122 122),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2791,(R (R (R Z7665 u21 21) u85 85) u123 123),Z2791,Z2791⟩,Z3873⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z5585,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨Z1958,(R (R Z6867 u105 105) u123 123),Z1958,Z1958⟩,Z3119,Z4315⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4768,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1216 32),(R (R Z6056 u21 21) u85 85),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2281 112),(R (R (R Z7233 u21 21) u74 74) u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3445⟩,⟨⟨Z405,Z5066,Z405,Z405⟩,⟨(R u32 Z1522 32),(R Z6424 u105 105),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2475 112),(R (R Z7506 u21 21) u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3708⟩,⟨⟨Z671,Z5266,Z671,Z671⟩,⟨Z1765,(R (R Z6708 u122 122) u125 125),Z1765,Z1765⟩,⟨(R Z2838 u115 115),(R (R (R Z7681 u21 21) u85 85) u125 125),(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z3991⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5707,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z2007,(R (R Z6959 u21 21) u85 85),Z2007,Z2007⟩,(R Z3208 u125 125),Z4441⟩⟩,⟨⟨⟨Z286,Z4900,Z286,Z286⟩,⟨(R u121 (R u89 Z1284 89) 121),(R (R Z6122 u21 21) u85 85),(R u121 (R u89 Z1284 89) 121),(R u121 (R u89 Z1284 89) 121)⟩,⟨(R (R Z2346 u105 105) u125 125),(R Z7319 u125 125),(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,Z3501⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5116,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1574 32),(R (R Z6470 u21 21) u85 85),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7550 u105 105) u123 123),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3774⟩,⟨⟨Z737,Z5362,Z737,Z737⟩,⟨(R u100 Z1869 100),Z6787,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2958,(R (R Z7800 u105 105) u122 122),Z2958,Z2958⟩,Z4093⟩,⟨⟨Z1025,Z5813,Z1025,Z1025⟩,⟨(R u48 Z2038 48),(R Z7015 u125 125),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u112 (R u96 Z3300 96) 112),Z4601⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4701,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1140,Z5879,Z1140,Z1140⟩,⟨Z2146,(R (R Z7114 u21 21) u85 85),Z2146,Z2146⟩,Z3351⟩,⟨⟨(R Z326 u3 3),Z4933,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R Z1383 u25 25),(R (R Z6224 u74 74) u122 122),(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R u112 Z2389 112),(R (R Z7411 u21 21) u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3613⟩,⟨⟨Z600,Z5183,Z600,Z600⟩,⟨(R u32 Z1629 32),(R Z6594 u123 123),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R Z2759 u50 50),(R (R (R Z7653 u21 21) u85 85) u105 105),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3855⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5537,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1924,(R (R (R Z6828 u21 21) u85 85) u125 125),Z1924,Z1924⟩,Z3077,Z4211⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4742,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1193,Z6008,Z1193,Z1193⟩,⟨(R (R Z2241 u105 105) u123 123),(R (R Z7186 u74 74) u123 123),(R (R Z2241 u105 105) u123 123),(R (R Z2241 u105 105) u123 123)⟩,Z3417⟩,⟨⟨Z365,Z5042,Z365,Z365⟩,⟨(R u96 Z1450 96),(R Z6340 u122 122),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2434 112),(R Z7454 u105 105),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3668⟩,⟨⟨Z650,Z5227,Z650,Z650⟩,⟨(R u96 Z1654 96),Z6656,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2801,(R (R (R Z7669 u21 21) u85 85) u105 105),Z2801,Z2801⟩,Z3877⟩,⟨⟨Z923,Z5624,Z923,Z923⟩,⟨(R u98 Z1969 98),Z6887,(R u98 Z1969 98),(R u98 Z1969 98)⟩,(R Z3130 u57 57),Z4353⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4778,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1229 96),Z6080,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2311,(R (R (R (R Z7237 u21 21) u74 74) u85 85) u125 125),Z2311,Z2311⟩,Z3454⟩,⟨⟨Z471,Z5070,Z471,Z471⟩,⟨(R u32 Z1534 32),(R Z6446 u125 125),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2479 112),(R (R (R Z7510 u21 21) u85 85) u123 123),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3758⟩,⟨⟨Z694,Z5284,Z694,Z694⟩,⟨(R (R Z1791 u3 3) u51 51),(R (R Z6736 u21 21) u85 85),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨Z2864,(R (R (R (R Z7685 u21 21) u85 85) u122 122) u123 123),Z2864,Z2864⟩,Z4033⟩,⟨⟨Z992,Z5733,Z992,Z992⟩,⟨Z2015,(R (R (R Z6975 u21 21) u85 85) u105 105),Z2015,Z2015⟩,Z3234,Z4489⟩⟩,⟨⟨⟨Z293,Z4906,Z293,Z293⟩,⟨(R u121 (R u89 Z1293 89) 121),Z6138,(R u121 (R u89 Z1293 89) 121),(R u121 (R u89 Z1293 89) 121)⟩,⟨(R u48 Z2350 48),(R (R (R Z7336 u21 21) u85 85) u105 105),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3510⟩,⟨⟨Z541,Z5137,Z541,Z541⟩,⟨(R u32 Z1578 32),(R (R Z6476 u21 21) u85 85),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2672,(R (R Z7569 u21 21) u85 85),Z2672,Z2672⟩,Z3800⟩,⟨⟨Z741,Z5414,Z741,Z741⟩,⟨Z1886,(R Z6799 u105 105),Z1886,Z1886⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7817 u123 123) u125 125),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z4107⟩,⟨⟨Z1031,Z5828,Z1031,Z1031⟩,⟨(R u48 Z2050 48),(R (R Z7020 u105 105) u123 123),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3317,Z4615⟩⟩⟩,⟨⟨⟨⟨Z141,Z4719,Z141,Z141⟩,⟨(R Z1145 u85 85),Z5934,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2193,(R Z7145 u105 105),Z2193,Z2193⟩,Z3359⟩,⟨⟨Z342,Z4952,Z342,Z342⟩,⟨(R u89 Z1400 89),(R (R Z6246 u21 21) u85 85),(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u48 Z2404 48),Z7417,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3617⟩,⟨⟨Z618,Z5189,Z618,Z618⟩,⟨(R u32 Z1642 32),(R Z6602 u105 105),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2780,(R (R (R Z7657 u21 21) u85 85) u122 122),Z2780,Z2780⟩,Z3861⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5564,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1945 u34 34),(R Z6855 u125 125),(R Z1945 u34 34),(R Z1945 u34 34)⟩,(R (R Z3101 u122 122) u123 123),Z4241⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4749,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R Z1198 u85 85),Z6030,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u48 Z2255 48),(R Z7196 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3427⟩,⟨⟨Z378,Z5057,Z378,Z378⟩,⟨(R u96 Z1457 96),(R (R Z6356 u21 21) u85 85),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2456 48),(R Z7469 u105 105),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3677⟩,⟨⟨Z657,Z5253,Z657,Z657⟩,⟨(R u96 Z1658 96),(R Z6672 u125 125),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R Z2813 u51 51),(R (R Z7673 u21 21) u85 85),(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3881⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5652,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1990,(R Z6909 u74 74),Z1990,Z1990⟩,Z3176,Z4367⟩⟩,⟨⟨⟨Z261,Z4812,Z261,Z261⟩,⟨(R u96 Z1238 96),(R Z6092 u122 122),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2315,(R (R Z7273 u74 74) u105 105),Z2315,Z2315⟩,Z3465⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z5083,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1548 96),(R (R Z6460 u21 21) u85 85),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2483 112),(R Z7538 u125 125),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3762⟩,⟨⟨Z706,Z5303,Z706,Z706⟩,⟨(R u100 (R u98 Z1846 98) 100),(R Z6756 u74 74),(R u100 (R u98 Z1846 98) 100),(R u100 (R u98 Z1846 98) 100)⟩,⟨Z2869,(R Z7775 u125 125),Z2869,Z2869⟩,Z4043⟩,⟨⟨Z1015,Z5745,Z1015,Z1015⟩,⟨Z2019,(R (R (R Z6979 u21 21) u85 85) u122 122),Z2019,Z2019⟩,(R (R Z3259 u123 123) u125 125),Z4509⟩⟩,⟨⟨⟨Z297,Z4912,Z297,Z297⟩,⟨Z1307,(R Z6158 u122 122),Z1307,Z1307⟩,⟨(R u48 Z2361 48),(R (R (R Z7340 u21 21) u85 85) u122 122),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3527⟩,⟨⟨Z550,Z5143,Z550,Z550⟩,⟨(R u96 Z1599 96),(R (R (R Z6481 u21 21) u85 85) u122 122),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u49 Z2682 49),(R (R Z7573 u21 21) u85 85),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3823⟩,⟨⟨Z748,Z5462,Z748,Z748⟩,⟨Z1893,Z6812,Z1893,Z1893⟩,⟨Z3005,(R (R Z7821 u105 105) u123 123),Z3005,Z3005⟩,Z4119⟩,⟨⟨Z1039,Z5837,Z1039,Z1039⟩,⟨(R u112 Z2065 112),Z7068,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3322,Z4649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z4681,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨Z1114,Z5862,Z1114,Z1114⟩,⟨(R u112 (R u100 Z2074 100) 112),(R (R Z7095 u21 21) u85 85),(R u112 (R u100 Z2074 100) 112),(R u112 (R u100 Z2074 100) 112)⟩,Z3328⟩,⟨⟨Z308,Z4923,Z308,Z308⟩,⟨Z1333,(R (R (R Z6186 u21 21) u74 74) u85 85),Z1333,Z1333⟩,⟨(R u112 Z2376 112),(R Z7370 u105 105),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3540⟩,⟨⟨(R Z562 u67 67),Z5157,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1604 96),(R (R (R Z6490 u21 21) u85 85) u125 125),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u49 Z2698 49),(R Z7605 u105 105),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3832⟩,⟨⟨Z765,Z5484,Z765,Z765⟩,⟨Z1901,(R (R Z6821 u21 21) u85 85),Z1901,Z1901⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7826 u105 105) u125 125),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4169⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u36 36),Z4731,(R (R (R Z165 u2 2) u3 3) u36 36),(R (R (R Z165 u2 2) u3 3) u36 36)⟩,⟨Z1167,(R Z5962 u74 74),Z1167,Z1167⟩,⟨Z2224,(R Z7154 u105 105),Z2224,Z2224⟩,Z3393⟩,⟨⟨(R Z351 u67 67),Z4974,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1430 32),Z6276,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2411 48),(R (R Z7428 u21 21) u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3645⟩,⟨⟨Z633,Z5203,Z633,Z633⟩,⟨(R u96 Z1647 96),(R Z6628 u125 125),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R Z2786 u114 114),(R (R Z7662 u21 21) u85 85),(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3868⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5580,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u98 Z1955 98),(R Z6863 u105 105),(R u98 Z1955 98),(R u98 Z1955 98)⟩,Z3109,Z4297⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4762,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1206 32),Z6048,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2275 112),(R (R (R Z7230 u21 21) u74 74) u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3436⟩,⟨⟨Z401,Z5062,Z401,Z401⟩,⟨(R u89 Z1504 89),(R (R Z6404 u21 21) u85 85),(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u112 Z2472 112),(R (R Z7503 u21 21) u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3703⟩,⟨⟨Z668,Z5263,Z668,Z668⟩,⟨(R u100 (R u98 Z1751 98) 100),(R Z6696 u123 123),(R u100 (R u98 Z1751 98) 100),(R u100 (R u98 Z1751 98) 100)⟩,⟨(R (R Z2834 u115 115) u117 117),(R (R Z7678 u21 21) u85 85),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,Z3973⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5693,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z2002,(R (R Z6947 u21 21) u85 85),Z2002,Z2002⟩,(R (R Z3205 u122 122) u125 125),Z4411⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4870,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u96 Z1247 96),(R Z6104 u74 74),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2343 u105 105),(R (R Z7308 u21 21) u85 85),(R Z2343 u105 105),(R Z2343 u105 105)⟩,Z3496⟩,⟨⟨Z518,Z5101,Z518,Z518⟩,⟨(R u96 Z1559 96),(R (R (R Z6466 u21 21) u85 85) u105 105),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2628,(R Z7546 u105 105),Z2628,Z2628⟩,Z3769⟩,⟨⟨Z724,Z5312,Z724,Z724⟩,⟨(R u100 (R u98 Z1858 98) 100),Z6780,(R u100 (R u98 Z1858 98) 100),(R u100 (R u98 Z1858 98) 100)⟩,⟨Z2890,(R Z7797 u105 105),Z2890,Z2890⟩,Z4067⟩,⟨⟨Z1021,Z5807,Z1021,Z1021⟩,⟨Z2025,(R Z7009 u105 105),Z2025,Z2025⟩,(R u48 (R u32 Z3280 32) 48),Z4539⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z4693,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨Z1134,Z5870,Z1134,Z1134⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R (R Z7111 u21 21) u85 85) u105 105),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,Z3337⟩,⟨⟨Z316,Z4929,Z316,Z316⟩,⟨Z1360,(R Z6202 u74 74),Z1360,Z1360⟩,⟨(R u112 Z2386 112),Z7403,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3572⟩,⟨⟨Z588,Z5167,Z588,Z588⟩,⟨(R u96 Z1608 96),Z6580,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2750,(R Z7614 u105 105),Z2750,Z2750⟩,Z3849⟩,⟨⟨Z774,Z5508,Z774,Z774⟩,⟨(R (R Z1920 u97 97) u117 117),(R (R Z6825 u21 21) u85 85),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨Z3066,(R (R (R Z7831 u105 105) u122 122) u125 125),Z3066,Z3066⟩,Z4181⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4736,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1181,Z5994,Z1181,Z1181⟩,⟨(R (R Z2238 u105 105) u123 123),(R Z7173 u74 74),(R (R Z2238 u105 105) u123 123),(R (R Z2238 u105 105) u123 123)⟩,Z3399⟩,⟨⟨Z356,Z5023,Z356,Z356⟩,⟨(R u96 Z1444 96),(R (R Z6302 u21 21) u85 85),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2431 112),(R (R (R Z7432 u21 21) u85 85) u123 123),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3663⟩,⟨⟨(R Z644 u9 9),Z5213,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1651 96),(R (R Z6646 u105 105) u123 123),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2795,(R (R (R Z7666 u21 21) u85 85) u125 125),Z2795,Z2795⟩,Z3874⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z5586,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨Z1960,(R (R Z6868 u105 105) u125 125),Z1960,Z1960⟩,Z3121,Z4333⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4769,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u32 Z1218 32),Z6070,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 (R u100 Z2285 100) 112),(R (R (R Z7234 u21 21) u74 74) u85 85),(R u112 (R u100 Z2285 100) 112),(R u112 (R u100 Z2285 100) 112)⟩,Z3446⟩,⟨⟨(R u65 Z443 65),Z5067,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1523 32),Z6426,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2476 112),(R (R Z7507 u21 21) u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3710⟩,⟨⟨Z676,Z5267,Z676,Z676⟩,⟨(R (R Z1786 u36 36) u51 51),(R (R Z6712 u123 123) u125 125),(R (R Z1786 u36 36) u51 51),(R (R Z1786 u36 36) u51 51)⟩,⟨(R (R Z2839 u115 115) u117 117),(R (R (R Z7682 u21 21) u85 85) u122 122),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,Z3995⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5720,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z2009,(R Z6964 u105 105),Z2009,Z2009⟩,Z3222,Z4449⟩⟩,⟨⟨⟨Z287,Z4903,Z287,Z287⟩,⟨(R u121 (R u89 Z1287 89) 121),(R (R Z6124 u21 21) u85 85),(R u121 (R u89 Z1287 89) 121),(R u121 (R u89 Z1287 89) 121)⟩,⟨(R (R Z2347 u105 105) u125 125),(R (R Z7320 u21 21) u85 85),(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,Z3503⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5122,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1575 32),(R (R Z6472 u21 21) u85 85),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R (R (R Z2651 u36 36) u50 50) u51 51),(R (R Z7551 u105 105) u125 125),(R (R (R Z2651 u36 36) u50 50) u51 51),(R (R (R Z2651 u36 36) u50 50) u51 51)⟩,Z3793⟩,⟨⟨Z738,Z5368,Z738,Z738⟩,⟨Z1871,Z6789,Z1871,Z1871⟩,⟨Z2959,(R (R Z7801 u105 105) u123 123),Z2959,Z2959⟩,Z4097⟩,⟨⟨Z1028,Z5815,Z1028,Z1028⟩,⟨(R u48 Z2039 48),(R Z7016 u105 105),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u112 (R u96 Z3306 96) 112),Z4605⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4711,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1142 u85 85),Z5883,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R Z2162 u34 34),(R (R (R Z7115 u21 21) u85 85) u122 122),(R Z2162 u34 34),(R Z2162 u34 34)⟩,Z3352⟩,⟨⟨Z334,Z4936,Z334,Z334⟩,⟨(R u89 Z1388 89),(R (R Z6228 u74 74) u123 123),(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u112 Z2390 112),Z7414,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3614⟩,⟨⟨(R Z614 u74 74),Z5184,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1633 32),(R Z6596 u123 123),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2774,(R (R Z7654 u21 21) u85 85),Z2774,Z2774⟩,Z3856⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5540,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1927,Z6848,Z1927,Z1927⟩,Z3078,Z4225⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4745,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R Z1195 u85 85),Z6012,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u48 Z2248 48),(R (R Z7187 u74 74) u125 125),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3418⟩,⟨⟨Z366,Z5046,Z366,Z366⟩,⟨(R u96 Z1451 96),Z6350,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2435 112),(R Z7460 u125 125),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3670⟩,⟨⟨Z651,Z5230,Z651,Z651⟩,⟨(R u96 Z1655 96),(R Z6664 u122 122),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2807,(R (R (R (R Z7670 u21 21) u85 85) u105 105) u122 122),Z2807,Z2807⟩,Z3878⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5628,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1974,(R (R Z6889 u21 21) u85 85),Z1974,Z1974⟩,Z3158,Z4355⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4779,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1232 96),Z6084,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2312,(R (R Z7264 u74 74) u125 125),Z2312,Z2312⟩,Z3455⟩,⟨⟨Z472,Z5071,Z472,Z472⟩,⟨(R u32 Z1535 32),(R Z6448 u125 125),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2480 112),(R (R (R Z7511 u21 21) u85 85) u125 125),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3759⟩,⟨⟨Z695,Z5287,Z695,Z695⟩,⟨(R u100 Z1796 100),(R Z6741 u105 105),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2865,(R (R (R (R Z7686 u21 21) u85 85) u122 122) u125 125),Z2865,Z2865⟩,Z4035⟩,⟨⟨Z993,Z5738,Z993,Z993⟩,⟨Z2016,(R (R Z6976 u21 21) u85 85),Z2016,Z2016⟩,Z3235,Z4493⟩⟩,⟨⟨⟨Z294,Z4907,Z294,Z294⟩,⟨(R u121 (R u89 Z1296 89) 121),(R Z6142 u105 105),(R u121 (R u89 Z1296 89) 121),(R u121 (R u89 Z1296 89) 121)⟩,⟨(R u48 Z2351 48),(R (R Z7337 u21 21) u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3512⟩,⟨⟨Z544,Z5139,Z544,Z544⟩,⟨(R u32 Z1580 32),(R (R Z6477 u21 21) u85 85),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u100 Z2673 100),(R (R Z7570 u21 21) u85 85),(R u100 Z2673 100),(R u100 Z2673 100)⟩,Z3810⟩,⟨⟨Z745,Z5417,Z745,Z745⟩,⟨Z1887,(R (R Z6806 u21 21) u85 85),Z1887,Z1887⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7818 u105 105),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z4109⟩,⟨⟨Z1036,Z5832,Z1036,Z1036⟩,⟨(R u112 Z2058 112),(R (R Z7021 u105 105) u125 125),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3319,Z4619⟩⟩⟩,⟨⟨⟨⟨Z158,Z4721,Z158,Z158⟩,⟨(R Z1146 u85 85),(R Z5943 u122 122),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2203,(R Z7150 u123 123),Z2203,Z2203⟩,Z3375⟩,⟨⟨Z346,Z4957,Z346,Z346⟩,⟨Z1403,Z6258,Z1403,Z1403⟩,⟨(R u48 Z2405 48),(R Z7422 u125 125),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3618⟩,⟨⟨Z621,Z5192,Z621,Z621⟩,⟨(R u96 Z1643 96),Z6612,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2781 u114 114) u117 117),(R (R (R Z7658 u21 21) u85 85) u123 123),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,Z3862⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5565,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1948,(R Z6856 u105 105),Z1948,Z1948⟩,(R Z3103 u123 123),Z4251⟩⟩,⟨⟨⟨Z194,Z4750,Z194,Z194⟩,⟨Z1199,(R Z6034 u74 74),Z1199,Z1199⟩,⟨(R u48 Z2261 48),(R (R (R Z7203 u21 21) u74 74) u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3428⟩,⟨⟨Z379,Z5058,Z379,Z379⟩,⟨Z1466,Z6378,Z1466,Z1466⟩,⟨(R u48 Z2457 48),(R (R Z7471 u105 105) u122 122),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3680⟩,⟨⟨Z658,Z5257,Z658,Z658⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6674,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2821,(R (R Z7674 u21 21) u85 85),Z2821,Z2821⟩,Z3883⟩,⟨⟨Z936,Z5658,Z936,Z936⟩,⟨Z1992,(R (R Z6920 u21 21) u85 85),Z1992,Z1992⟩,Z3180,Z4387⟩⟩,⟨⟨⟨Z262,Z4818,Z262,Z262⟩,⟨(R u96 Z1241 96),(R Z6096 u123 123),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2316,Z7293,Z2316,Z2316⟩,Z3488⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5091,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1549 96),(R (R Z6461 u21 21) u85 85),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2484 112),(R Z7539 u105 105),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3763⟩,⟨⟨(R Z719 u74 74),Z5304,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u100 (R u98 Z1847 98) 100),Z6766,(R u100 (R u98 Z1847 98) 100),(R u100 (R u98 Z1847 98) 100)⟩,⟨Z2870,(R (R Z7781 u105 105) u125 125),Z2870,Z2870⟩,Z4047⟩,⟨⟨Z1016,Z5746,Z1016,Z1016⟩,⟨Z2020,(R (R (R Z6980 u21 21) u85 85) u123 123),Z2020,Z2020⟩,(R (R Z3260 u123 123) u125 125),Z4511⟩⟩,⟨⟨⟨Z298,Z4915,Z298,Z298⟩,⟨Z1321,(R Z6166 u125 125),Z1321,Z1321⟩,⟨(R u48 Z2362 48),(R (R (R Z7341 u21 21) u85 85) u123 123),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3528⟩,⟨⟨Z551,Z5144,Z551,Z551⟩,⟨(R u96 Z1600 96),(R (R (R Z6484 u21 21) u85 85) u122 122),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u49 Z2686 49),(R (R Z7574 u21 21) u85 85),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3827⟩,⟨⟨Z749,Z5463,Z749,Z749⟩,⟨Z1894,Z6813,Z1894,Z1894⟩,⟨Z3006,(R (R Z7822 u105 105) u125 125),Z3006,Z3006⟩,Z4123⟩,⟨⟨Z1040,Z5849,Z1040,Z1040⟩,⟨(R u112 (R u100 Z2067 100) 112),(R (R Z7070 u21 21) u85 85),(R u112 (R u100 Z2067 100) 112),(R u112 (R u100 Z2067 100) 112)⟩,Z3323,Z4661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4683,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1119 u21 21),Z5865,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u112 Z2076 112),(R Z7100 u105 105),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3331⟩,⟨⟨Z309,Z4924,Z309,Z309⟩,⟨(R u89 Z1335 89),(R (R (R Z6188 u21 21) u74 74) u85 85),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u112 Z2377 112),(R Z7377 u105 105),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3542⟩,⟨⟨(R Z564 u67 67),Z5160,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1605 96),(R (R (R Z6492 u21 21) u85 85) u125 125),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2734,(R Z7611 u125 125),Z2734,Z2734⟩,Z3842⟩,⟨⟨Z768,Z5494,Z768,Z768⟩,⟨Z1912,(R (R (R Z6822 u21 21) u85 85) u105 105),Z1912,Z1912⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7827 u105 105) u122 122),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4171⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u36 36),Z4733,(R (R Z166 u3 3) u36 36),(R (R Z166 u3 3) u36 36)⟩,⟨(R Z1172 u21 21),(R Z5964 u74 74),(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z2233,(R (R Z7155 u105 105) u122 122),Z2233,Z2233⟩,Z3394⟩,⟨⟨(R Z352 u67 67),Z4993,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1431 32),(R Z6284 u122 122),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2428 112),(R (R Z7429 u21 21) u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3647⟩,⟨⟨Z634,Z5204,Z634,Z634⟩,⟨(R u96 Z1648 96),(R Z6632 u105 105),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2787,(R (R Z7663 u21 21) u85 85),Z2787,Z2787⟩,Z3869⟩,⟨⟨Z883,Z5581,Z883,Z883⟩,⟨(R u98 Z1956 98),(R Z6864 u105 105),(R u98 Z1956 98),(R u98 Z1956 98)⟩,Z3113,Z4299⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4763,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u32 Z1209 32),(R (R Z6053 u21 21) u85 85),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 (R u100 Z2279 100) 112),(R (R (R (R Z7231 u21 21) u74 74) u85 85) u105 105),(R u112 (R u100 Z2279 100) 112),(R u112 (R u100 Z2279 100) 112)⟩,Z3437⟩,⟨⟨Z403,Z5064,Z403,Z403⟩,⟨(R (R Z1516 u85 85) u125 125),Z6420,(R (R Z1516 u85 85) u125 125),(R (R Z1516 u85 85) u125 125)⟩,⟨(R u112 Z2473 112),(R (R Z7504 u21 21) u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3704⟩,⟨⟨Z669,Z5264,Z669,Z669⟩,⟨(R u100 (R u98 Z1753 98) 100),(R Z6698 u125 125),(R u100 (R u98 Z1753 98) 100),(R u100 (R u98 Z1753 98) 100)⟩,⟨(R (R Z2835 u115 115) u117 117),(R (R (R Z7679 u21 21) u85 85) u122 122),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z3975⟩,⟨⟨Z967,Z5704,Z967,Z967⟩,⟨Z2004,Z6951,Z2004,Z2004⟩,(R (R Z3206 u122 122) u125 125),Z4415⟩⟩,⟨⟨⟨Z282,Z4875,Z282,Z282⟩,⟨(R u89 Z1281 89),Z6106,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R (R Z2344 u105 105) u125 125),Z7311,(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩,Z3498⟩,⟨⟨Z519,Z5104,Z519,Z519⟩,⟨(R u96 Z1560 96),(R (R (R Z6468 u21 21) u85 85) u105 105),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2646,(R Z7548 u105 105),Z2646,Z2646⟩,Z3771⟩,⟨⟨Z735,Z5332,Z735,Z735⟩,⟨(R u100 (R u98 Z1859 98) 100),(R (R Z6781 u21 21) u85 85),(R u100 (R u98 Z1859 98) 100),(R u100 (R u98 Z1859 98) 100)⟩,⟨Z2891,(R Z7798 u105 105),Z2891,Z2891⟩,Z4069⟩,⟨⟨Z1023,Z5809,Z1023,Z1023⟩,⟨Z2027,(R Z7013 u122 122),Z2027,Z2027⟩,(R u48 (R u32 Z3283 32) 48),Z4541⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4695,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1138,Z5871,Z1138,Z1138⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R Z7112 u21 21) u85 85),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,Z3339⟩,⟨⟨(R Z322 u3 3),Z4931,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1380,(R Z6212 u74 74),Z1380,Z1380⟩,⟨(R u112 Z2387 112),(R Z7404 u105 105),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3574⟩,⟨⟨Z590,Z5173,Z590,Z590⟩,⟨(R u32 Z1627 32),Z6582,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2754,(R (R Z7617 u105 105) u125 125),Z2754,Z2754⟩,Z3852⟩,⟨⟨Z775,Z5514,Z775,Z775⟩,⟨(R (R Z1922 u97 97) u117 117),(R (R (R Z6826 u21 21) u85 85) u122 122),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨Z3067,(R (R (R Z7832 u105 105) u123 123) u125 125),Z3067,Z3067⟩,Z4183⟩⟩,⟨⟨⟨Z181,Z4737,Z181,Z181⟩,⟨Z1191,Z5998,Z1191,Z1191⟩,⟨(R (R Z2239 u105 105) u123 123),(R (R (R Z7176 u21 21) u74 74) u85 85),(R (R Z2239 u105 105) u123 123),(R (R Z2239 u105 105) u123 123)⟩,Z3412⟩,⟨⟨Z357,Z5028,Z357,Z357⟩,⟨(R u96 Z1445 96),(R (R Z6304 u21 21) u85 85),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2432 112),(R (R (R Z7433 u21 21) u85 85) u125 125),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3665⟩,⟨⟨Z645,Z5217,Z645,Z645⟩,⟨(R u96 Z1652 96),(R (R Z6648 u105 105) u123 123),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2796,(R (R (R Z7667 u21 21) u85 85) u105 105),Z2796,Z2796⟩,Z3875⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z5597,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u98 Z1967 98),Z6870,(R u98 Z1967 98),(R u98 Z1967 98)⟩,(R Z3126 u57 57),Z4335⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4773,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1219 32),(R Z6074 u105 105),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 (R u100 Z2286 100) 112),(R (R (R (R Z7235 u21 21) u74 74) u85 85) u122 122),(R u112 (R u100 Z2286 100) 112),(R u112 (R u100 Z2286 100) 112)⟩,Z3451⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z5068,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨(R u32 Z1532 32),Z6428,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2477 112),(R (R Z7508 u21 21) u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3739⟩,⟨⟨Z679,Z5279,Z679,Z679⟩,⟨(R (R (R Z1788 u3 3) u36 36) u51 51),Z6718,(R (R (R Z1788 u3 3) u36 36) u51 51),(R (R (R Z1788 u3 3) u36 36) u51 51)⟩,⟨Z2840,(R (R (R Z7683 u21 21) u85 85) u123 123),Z2840,Z2840⟩,Z4015⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5724,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z2010,(R (R Z6973 u21 21) u85 85),Z2010,Z2010⟩,Z3226,Z4457⟩⟩,⟨⟨⟨Z288,Z4904,Z288,Z288⟩,⟨(R u121 (R u89 Z1290 89) 121),Z6134,(R u121 (R u89 Z1290 89) 121),(R u121 (R u89 Z1290 89) 121)⟩,⟨Z2348,(R (R Z7334 u21 21) u85 85),Z2348,Z2348⟩,Z3505⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5127,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1576 32),(R (R Z6473 u21 21) u85 85),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R (R (R Z2652 u36 36) u50 50) u51 51),(R (R Z7565 u122 122) u125 125),(R (R (R Z2652 u36 36) u50 50) u51 51),(R (R (R Z2652 u36 36) u50 50) u51 51)⟩,Z3794⟩,⟨⟨Z739,Z5389,Z739,Z739⟩,⟨Z1874,(R Z6790 u122 122),Z1874,Z1874⟩,⟨Z2962,(R (R Z7802 u105 105) u125 125),Z2962,Z2962⟩,Z4101⟩,⟨⟨Z1029,Z5816,Z1029,Z1029⟩,⟨(R u48 Z2044 48),(R Z7017 u105 105),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u112 (R u96 Z3309 96) 112),Z4607⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4713,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z1143 u85 85),(R (R Z5906 u21 21) u85 85),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R (R (R Z2185 u74 74) u105 105) u122 122),(R (R (R Z7116 u21 21) u85 85) u123 123),(R (R (R Z2185 u74 74) u105 105) u122 122),(R (R (R Z2185 u74 74) u105 105) u122 122)⟩,Z3355⟩,⟨⟨Z336,Z4937,Z336,Z336⟩,⟨Z1394,(R (R Z6232 u74 74) u125 125),Z1394,Z1394⟩,⟨(R u48 Z2402 48),Z7415,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3615⟩,⟨⟨Z616,Z5185,Z616,Z616⟩,⟨(R u32 Z1636 32),(R Z6598 u125 125),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2775,(R (R Z7655 u21 21) u85 85),Z2775,Z2775⟩,Z3859⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5541,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1932,(R Z6853 u122 122),Z1932,Z1932⟩,(R (R Z3099 u122 122) u123 123),Z4235⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4746,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z1196 u85 85),(R Z6020 u122 122),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u48 Z2249 48),(R Z7189 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3422⟩,⟨⟨Z374,Z5053,Z374,Z374⟩,⟨(R u96 Z1452 96),(R (R Z6353 u21 21) u85 85),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2436 112),Z7464,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3672⟩,⟨⟨Z652,Z5242,Z652,Z652⟩,⟨(R u96 Z1656 96),(R Z6668 u123 123),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R Z2809 u51 51),(R (R (R (R Z7671 u21 21) u85 85) u105 105) u123 123),(R Z2809 u51 51),(R Z2809 u51 51)⟩,Z3879⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5638,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1977,Z6893,Z1977,Z1977⟩,Z3163,Z4361⟩⟩,⟨⟨⟨Z247,Z4805,Z247,Z247⟩,⟨(R u96 Z1235 96),Z6086,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2313,(R (R Z7265 u74 74) u105 105),Z2313,Z2313⟩,Z3460⟩,⟨⟨Z475,Z5072,Z475,Z475⟩,⟨(R u96 Z1546 96),(R (R Z6457 u21 21) u85 85),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2481 112),Z7531,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3760⟩,⟨⟨Z697,Z5293,Z697,Z697⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z6752 u21 21) u74 74) u85 85),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z2866,(R (R (R (R Z7687 u21 21) u85 85) u123 123) u125 125),Z2866,Z2866⟩,Z4039⟩,⟨⟨Z999,Z5743,Z999,Z999⟩,⟨Z2017,(R (R Z6977 u21 21) u85 85),Z2017,Z2017⟩,Z3236,Z4501⟩⟩,⟨⟨⟨Z295,Z4909,Z295,Z295⟩,⟨(R u121 (R u89 Z1299 89) 121),Z6148,(R u121 (R u89 Z1299 89) 121),(R u121 (R u89 Z1299 89) 121)⟩,⟨(R u48 Z2352 48),(R (R Z7338 u21 21) u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3514⟩,⟨⟨Z545,Z5140,Z545,Z545⟩,⟨(R u32 Z1581 32),(R (R Z6478 u21 21) u85 85),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u100 Z2674 100),(R (R (R Z7571 u21 21) u85 85) u105 105),(R u100 Z2674 100),(R u100 Z2674 100)⟩,Z3820⟩,⟨⟨Z746,Z5453,Z746,Z746⟩,⟨Z1891,Z6809,Z1891,Z1891⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7819 u105 105),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z4113⟩,⟨⟨Z1037,Z5833,Z1037,Z1037⟩,⟨(R u112 (R u100 Z2061 100) 112),(R (R (R Z7041 u21 21) u74 74) u85 85),(R u112 (R u100 Z2061 100) 112),(R u112 (R u100 Z2061 100) 112)⟩,Z3320,Z4633⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4723,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1147,(R Z5951 u125 125),Z1147,Z1147⟩,⟨Z2204,(R Z7151 u125 125),Z2204,Z2204⟩,Z3382⟩,⟨⟨(R Z347 u67 67),Z4960,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1419 32),Z6262,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2407 48),(R (R Z7425 u21 21) u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3619⟩,⟨⟨Z622,Z5193,Z622,Z622⟩,⟨(R u96 Z1644 96),Z6616,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2782 u114 114) u117 117),(R (R (R Z7659 u21 21) u85 85) u125 125),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,Z3863⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5569,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1950 u34 34),Z6857,(R Z1950 u34 34),(R Z1950 u34 34)⟩,(R Z3104 u122 122),Z4255⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4751,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1200 u85 85),(R Z6036 u74 74),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u112 Z2269 112),(R Z7207 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3430⟩,⟨⟨Z380,Z5059,Z380,Z380⟩,⟨Z1482,Z6380,Z1482,Z1482⟩,⟨(R u48 Z2458 48),(R Z7476 u122 122),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3697⟩,⟨⟨Z665,Z5259,Z665,Z665⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6676,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2822,(R (R (R Z7675 u21 21) u85 85) u122 122),Z2822,Z2822⟩,Z3884⟩,⟨⟨(R Z958 u51 51),Z5679,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨Z1993,Z6932,Z1993,Z1993⟩,Z3181,Z4399⟩⟩,⟨⟨⟨Z263,Z4848,Z263,Z263⟩,⟨(R u96 Z1242 96),(R Z6098 u125 125),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2330,(R (R Z7295 u21 21) u85 85),Z2330,Z2330⟩,Z3489⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5094,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1556 96),(R (R Z6462 u21 21) u85 85),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2485 112),(R Z7543 u122 122),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3764⟩,⟨⟨(R Z720 u74 74),Z5305,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u100 (R u98 Z1848 98) 100),(R (R Z6767 u21 21) u85 85),(R u100 (R u98 Z1848 98) 100),(R u100 (R u98 Z1848 98) 100)⟩,⟨Z2873,(R Z7786 u125 125),Z2873,Z2873⟩,Z4049⟩,⟨⟨Z1017,Z5749,Z1017,Z1017⟩,⟨Z2021,(R (R (R Z6981 u21 21) u85 85) u125 125),Z2021,Z2021⟩,(R Z3261 u125 125),Z4523⟩⟩,⟨⟨⟨Z299,Z4916,Z299,Z299⟩,⟨Z1324,(R Z6172 u74 74),Z1324,Z1324⟩,⟨(R u48 Z2363 48),(R (R (R Z7342 u21 21) u85 85) u125 125),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3531⟩,⟨⟨Z557,Z5145,Z557,Z557⟩,⟨(R u96 Z1601 96),(R (R (R Z6485 u21 21) u85 85) u123 123),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u49 Z2687 49),(R (R (R Z7575 u21 21) u85 85) u122 122),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3829⟩,⟨⟨Z761,Z5473,Z761,Z761⟩,⟨Z1896,Z6814,Z1896,Z1896⟩,⟨Z3009,(R Z7823 u105 105),Z3009,Z3009⟩,Z4147⟩,⟨⟨Z1041,Z5852,Z1041,Z1041⟩,⟨(R u112 Z2070 112),(R Z7080 u123 123),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3325,Z4665⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24903 ok24903)

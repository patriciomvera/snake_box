import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s35996 : Store4 := (node (node (node (node (node (node (lf 1171593) (lf 3449251) (lf 1171593) (lf 1171593)) (node (lf 128655344124075) (lf 747686058761961492) (lf 128655344124075) (lf 128655344124075)) (node (lf 1477229061658451976) (lf 882786898073387028) (lf 1477229061658451976) (lf 1477229061658451976)) (lf 2105565)) (node (node (lf 9346855575561) (lf 7822194189957278826520) (lf 9346855575561) (lf 9346855575561)) (node (lf 32439284441139) (lf 909820594022334506) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436448785) (lf 9224317877447106904090) (lf 5436448785) (lf 5436448785)) (lf 1974449)) (node (node (lf 101715094462613) (lf 8043591150937750011934) (lf 101715094462613) (lf 101715094462613)) (node (lf 3825639449) (lf 801715507710803976) (lf 3825639449) (lf 3825639449)) (node (lf 52232641470487) (lf 9002893906963499352106) (lf 52232641470487) (lf 52232641470487)) (lf 69277555056698)) (node (node (lf 7010483411371519295630) (lf 8043699252721969889338) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12685107357) (lf 909804097791148044) (lf 12685107357) (lf 12685107357)) (lf 120410684874907) (lf 3490073))) (node (node (node (lf 10268844169) (lf 6198790635077291409424) (lf 10268844169) (lf 10268844169)) (node (lf 95119232770189) (lf 10805755926) (lf 95119232770189) (lf 95119232770189)) (node (lf 129207314784459) (lf 93468555034646) (lf 129207314784459) (lf 129207314784459)) (lf 16443547813)) (node (node (lf 7674638256168252850312) (lf 8043492070646436053020) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 64324987412517) (lf 1098986072023400516) (lf 64324987412517) (lf 64324987412517)) (node (lf 5772050515) (lf 107763145932836) (lf 5772050515) (lf 5772050515)) (lf 68177774944340)) (node (node (lf 49480036745243) (lf 8043708244528061857822) (lf 49480036745243) (lf 49480036745243)) (node (lf 33539064487963) (lf 6272559594774731063308) (lf 33539064487963) (lf 33539064487963)) (node (lf 5973401625) (lf 9224471008630530801706) (lf 5973401625) (lf 5973401625)) (lf 9372076526007534436538)) (node (node (lf 2953117733) (lf 738678858701897736) (lf 2953117733) (lf 2953117733)) (node (lf 8523341855) (lf 747675610717143054) (lf 8523341855) (lf 8523341855)) (lf 6241755165) (lf 3506473))) (node (node (node (lf 41783321034765) (lf 6346436645261274316816) (lf 41783321034765) (lf 41783321034765)) (node (lf 97318524510375) (lf 909815645750247450) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344827939109294114947084) (lf 9002749782979330211866) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 136354744303784)) (node (node (lf 116560313385109) (lf 6862999529118679597084) (lf 116560313385109) (lf 116560313385109)) (node (lf 134702591025301) (lf 16778215457) (lf 134702591025301) (lf 134702591025301)) (node (lf 46734814781461) (lf 7748398214159633039398) (lf 46734814781461) (lf 46734814781461)) (lf 9298276040563618382004)) (node (node (lf 33537051025421) (lf 7527082324569524437036) (lf 33537051025421) (lf 33537051025421)) (node (lf 103916399648939) (lf 6567779557548658819084) (lf 103916399648939) (lf 103916399648939)) (node (lf 16711884953) (lf 9224471013028577312818) (lf 16711884953) (lf 16711884953)) (lf 1153060609204125884)) (node (node (lf 11745435815) (lf 765700456734605324) (lf 11745435815) (lf 11745435815)) (node (lf 96718788214909369626001440) (lf 9002956941965119864846) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 6376087583) (lf 3457353))) (node (node (node (lf 25290780835855) (lf 7822320286348798918672) (lf 25290780835855) (lf 25290780835855)) (node (lf 7583703087) (lf 1157522971909570598) (lf 7583703087) (lf 7583703087)) (node (lf 52232104534031) (lf 97866870046746) (lf 52232104534031) (lf 52232104534031)) (lf 16175161551)) (node (node (lf 14429659287) (lf 8855419025868775440412) (lf 14429659287) (lf 14429659287)) (node (lf 101717107957911) (lf 78074452492296) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704470319253) (lf 137450094542886) (lf 134704470319253) (lf 134704470319253)) (lf 139654218825910)) (node (node (lf 8117414157133615890572) (lf 9150485875051465343020) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9224227824150620029098) (lf 7231925394598193938444) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 104575551798932480008470554) (lf 14093746258) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 2105597)) (node (node (lf 11879653541) (lf 725164211931660302) (lf 11879653541) (lf 11879653541)) (node (lf 9445588753034933305504) (lf 7231871355800711905300) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 17114587295) (lf 3440993)))) (node (node (node (node (lf 1368207) (lf 3391869) (lf 1368207) (lf 1368207)) (node (lf 59926672416811) (lf 801729254290505748) (lf 59926672416811) (lf 59926672416811)) (node (lf 14564270277) (lf 134150351650836) (lf 14564270277) (lf 14564270277)) (lf 1777825)) (node (node (lf 44533509398537) (lf 7822320290746845429784) (lf 44533509398537) (lf 44533509398537)) (node (lf 102816619602099) (lf 1125993376136511530) (lf 102816619602099) (lf 102816619602099)) (node (lf 14027448525) (lf 6272640672762163413028) (lf 14027448525) (lf 14027448525)) (lf 16443662547)) (node (node (lf 119309428007061) (lf 7527109338470707314718) (lf 119309428007061) (lf 119309428007061)) (node (lf 8120639513) (lf 115457848393736) (lf 8120639513) (lf 8120639513)) (node (lf 1540282755513507862) (lf 11409391658) (lf 1540282755513507862) (lf 1540282755513507862)) (lf 140204713140459)) (node (node (lf 8191210140627843072142) (lf 8855419042361449857082) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 16980091061) (lf 7231790287708884205582) (lf 16980091061) (lf 16980091061)) (lf 8191345281055680184474) (lf 3440925))) (node (node (node (lf 13490135177) (lf 5829873768000938803216) (lf 13490135177) (lf 13490135177)) (node (lf 846773498580123812) (lf 1098966829831716886) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 128657491853515) (lf 882787997585014806) (lf 128657491853515) (lf 128657491853515)) (lf 16175112393)) (node (node (lf 46731190542357) (lf 9371657643955939688476) (lf 46731190542357) (lf 46731190542357)) (node (lf 64324987297813) (lf 13557047370) (lf 64324987297813) (lf 64324987297813)) (node (lf 133605361361107) (lf 115459727441956) (lf 133605361361107) (lf 133605361361107)) (lf 136905641320629)) (node (node (lf 120407194837147) (lf 9150566932148176764958) (lf 120407194837147) (lf 120407194837147)) (node (lf 67624059232283) (lf 7453151215494289850380) (lf 67624059232283) (lf 67624059232283)) (node (lf 8120901705) (lf 9002893911361545863218) (lf 8120901705) (lf 8120901705)) (lf 68727732084797)) (node (node (lf 125906229502117) (lf 17248092168) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325179) (lf 7748398200965493506062) (lf 17114325179) (lf 17114325179)) (lf 16980353243) (lf 3359035))) (node (node (node (lf 112711552868493) (lf 6420241635954756255760) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702671) (lf 1098966830100152346) (lf 11879702671) (lf 11879702671)) (node (lf 112713566560397) (lf 7231871359099246788634) (lf 112713566560397) (lf 112713566560397)) (lf 1925291)) (node (node (lf 30238650343447) (lf 7600896313666168111132) (lf 30238650343447) (lf 30238650343447)) (node (lf 6936804533563976614036) (lf 945866983227408458) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327135043605) (lf 97867675353126) (lf 64327135043605) (lf 64327135043605)) (lf 17114800371)) (node (node (lf 85837127663781805736280076) (lf 8043591158634331406380) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 138001394393259) (lf 7748371178268217606156) (lf 138001394393259) (lf 138001394393259)) (node (lf 51133398212635) (lf 134153572876356) (lf 51133398212635) (lf 51133398212635)) (lf 14093889002893577273406)) (node (node (lf 31338833174565) (lf 1157532865769537548) (lf 31338833174565) (lf 31338833174565)) (node (lf 1564833) (lf 6272586620770541846548) (lf 1564833) (lf 1564833)) (lf 8523604047) (lf 3359055))) (node (node (node (lf 10671497359) (lf 6346382606463792283672) (lf 10671497359) (lf 10671497359)) (node (lf 7583703081) (lf 909818394999078950) (lf 7583703081) (lf 7583703081)) (node (lf 114912858300559) (lf 107762474844186) (lf 114912858300559) (lf 114912858300559)) (lf 16174932143)) (node (node (lf 118209782210711) (lf 6862945487022662680606) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015642841255) (lf 7748299118475156291592) (lf 105015642841255) (lf 105015642841255)) (node (lf 134705007206597) (lf 9002956955159259398182) (lf 134705007206597) (lf 134705007206597)) (lf 2040053)) (node (node (lf 52228882915351) (lf 9150666019036560490540) (lf 52228882915351) (lf 52228882915351)) (node (lf 9224227823600260169882) (lf 9224173754562449391628) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138003542139091) (lf 16778215532) (lf 138003542139091) (lf 138003542139091)) (lf 3482023)) (node (node (lf 6789194545579406164104) (lf 801729253887852558) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5100863557) (lf 9002758786880050085908) (lf 5100863557) (lf 5100863557)) (lf 1056863) (lf 3539297)))) (node (node (node (node (lf 22541666230281) (lf 3359103) (lf 22541666230281) (lf 22541666230281)) (node (lf 59927477723179) (lf 909815645347594260) (lf 59927477723179) (lf 59927477723179)) (node (lf 14564270217) (lf 945837292856688660) (lf 14564270217) (lf 14564270217)) (lf 1925349)) (node (node (lf 82209907429036952849055752) (lf 6420178592157042720796) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1089973376620331187) (lf 11946434610) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 14027432137) (lf 7748380198661611896868) (lf 14027432137) (lf 14027432137)) (lf 1990835)) (node (node (lf 7969822190145161576584) (lf 8043618172535514284062) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16711622839) (lf 909801898767892488) (lf 16711622839) (lf 16711622839)) (node (lf 14967038163) (lf 909820590465564714) (lf 14967038163) (lf 14967038163)) (lf 139105067032763)) (node (node (lf 270361) (lf 9298140910026889052236) (lf 270361) (lf 270361)) (node (lf 1564735) (lf 9002677718788222386190) (lf 1564735) (lf 1564735)) (lf 9224371956382669815962) (lf 3359007))) (node (node (node (lf 110512261243017) (lf 7600761199080276983824) (lf 110512261243017) (lf 110512261243017)) (node (lf 846773498580074636) (lf 1157516374034399258) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 51132458688581) (lf 134150485868566) (lf 51132458688581) (lf 51132458688581)) (lf 15369576617)) (node (node (lf 46181367611413) (lf 7527046286976412385308) (lf 46181367611413) (lf 46181367611413)) (node (lf 103915996995749) (lf 17248698450) (lf 103915996995749) (lf 103915996995749)) (node (lf 133055538430163) (lf 7748542328248197529636) (lf 133055538430163) (lf 133055538430163)) (lf 139104933028021)) (node (node (lf 119857371906203) (lf 8043618178033072422952) (lf 119857371906203) (lf 119857371906203)) (node (lf 67624193450011) (lf 9224038646573628030988) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564384969) (lf 134152364916786) (lf 14564384969) (lf 14564384969)) (lf 114852675792889672658288700)) (node (node (lf 125356406538405) (lf 1125988426656464904) (lf 125356406538405) (lf 125356406538405)) (node (lf 17114325167) (lf 882783599538503694) (lf 17114325167) (lf 17114325167)) (lf 14832803997) (lf 3440961))) (node (node (node (lf 112161729937549) (lf 7600833256674315042832) (lf 112161729937549) (lf 112161729937549)) (node (lf 11745452175) (lf 11007172644) (lf 11745452175) (lf 11745452175)) (node (lf 990906280989769924) (lf 747682207786909722) (lf 990906280989769924) (lf 990906280989769924)) (lf 68727060930637)) (node (node (lf 29688827412503) (lf 8855274910680699322396) (lf 29688827412503) (lf 29688827412503)) (node (lf 9002857884217955877012) (lf 1098993768604794962) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311307530437) (lf 7748515307749944885286) (lf 119311307530437) (lf 119311307530437)) (lf 17114800311)) (node (node (lf 121506572230805) (lf 9371756731943835041836) (lf 121506572230805) (lf 121506572230805)) (node (lf 138001528610995) (lf 91268860657676) (lf 138001528610995) (lf 138001528610995)) (node (lf 52232909905947) (lf 9224281871739832057924) (lf 52232909905947) (lf 52232909905947)) (lf 2089183)) (node (node (lf 10920724719606218145800) (lf 909815644810723340) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1548449) (lf 9002704743684521541652) (lf 1548449) (lf 1548449)) (lf 14967070927) (lf 3359063))) (node (node (node (lf 113810124972175) (lf 6641539518842936737816) (lf 113810124972175) (lf 113810124972175)) (node (lf 11879702673) (lf 1125991177113255974) (lf 11879702673) (lf 11879702673)) (node (lf 14966972559) (lf 9002893898167406329882) (lf 14966972559) (lf 14966972559)) (lf 139654084772046)) (node (node (lf 13745439023113) (lf 6862963501421172195358) (lf 13745439023113) (lf 13745439023113)) (node (lf 12282388631) (lf 90169080578056) (lf 12282388631) (lf 12282388631)) (node (lf 9003002018649834406084) (lf 7453286339975785627690) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2039993)) (node (node (lf 86441664369572614550798358) (lf 9298140893534214635566) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4094124061) (lf 882782500026875916) (lf 4094124061) (lf 4094124061)) (node (lf 138003542139035) (lf 9224471030620763357266) (lf 138003542139035) (lf 138003542139035)) (lf 3408145)) (node (node (lf 3087368235) (lf 909815644944941070) (lf 3087368235) (lf 3087368235)) (node (lf 125908377247941) (lf 7748398204264028389396) (lf 125908377247941) (lf 125908377247941)) (lf 106390194915959185433296928) (lf 3375473)))) (node (node (node (node (lf 21991843299337) (lf 3473791) (lf 21991843299337) (lf 21991843299337)) (node (lf 59927477723149) (lf 1125988427461771284) (lf 59927477723149) (lf 59927477723149)) (node (lf 5235114059) (lf 7231862349700968775702) (lf 5235114059) (lf 5235114059)) (lf 2007269)) (node (node (lf 114908697043081) (lf 7526983236581629083676) (lf 114908697043081) (lf 114908697043081)) (node (lf 1482805) (lf 1125997774183022642) (lf 1482805) (lf 1482805)) (node (lf 14027399313) (lf 7453250307880231714852) (lf 14027399313) (lf 14027399313)) (lf 2007157)) (node (node (lf 50029859676187) (lf 9371783745845017919518) (lf 50029859676187) (lf 50029859676187)) (node (lf 12416524441) (lf 78074720927756) (lf 12416524441) (lf 12416524441)) (node (lf 1777753) (lf 9002956957358282653738) (lf 1777753) (lf 1777753)) (lf 9372081034555501134010)) (node (node (lf 1319065) (lf 1319041) (lf 1319065) (lf 1319065)) (node (lf 8523341883) (lf 90169483231246) (lf 8523341883) (lf 8523341883)) (lf 8389369947) (lf 3490079))) (node (node (node (lf 42333143965709) (lf 6346391609265000529936) (lf 42333143965709) (lf 42333143965709)) (node (lf 25841409253391) (lf 10335035418) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928820162629) (lf 90170288537626) (lf 59928820162629) (lf 59928820162629)) (lf 16711753897)) (node (node (lf 117110136316053) (lf 6862972507520915324956) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702322573477) (lf 16375513121) (lf 134702322573477) (lf 134702322573477)) (node (lf 48933972369429) (lf 1125990074984267812) (lf 48933972369429) (lf 48933972369429)) (lf 139104664461493)) (node (node (lf 1286173) (lf 7600842279266732589100) (lf 1286173) (lf 1286173)) (node (lf 67623924883483) (lf 84671790792716) (lf 67623924883483) (lf 67623924883483)) (node (lf 16711885013) (lf 9002920932959310135346) (lf 16711885013) (lf 16711885013)) (lf 139105067049149)) (node (node (lf 3691323431) (lf 725162012774154252) (lf 3691323431) (lf 3691323431)) (node (lf 499769) (lf 134149948997646) (lf 499769) (lf 499769)) (lf 1826911) (lf 3547567))) (node (node (node (lf 25840603766799) (lf 9150359758868735950864) (lf 25840603766799) (lf 25840603766799)) (node (lf 1450033) (lf 90170758889508) (lf 1450033) (lf 1450033)) (node (lf 990904631520952460) (lf 765696606296424474) (lf 990904631520952460) (lf 990904631520952460)) (lf 68177238007852)) (node (node (lf 10671562903) (lf 8043681221830785957916) (lf 10671562903) (lf 10671562903)) (node (lf 34638307680279) (lf 5460866824533992112136) (lf 34638307680279) (lf 34638307680279)) (node (lf 134705007206611) (lf 111061815083046) (lf 134705007206611) (lf 134705007206611)) (lf 139654621708502)) (node (node (lf 121506572181645) (lf 8855274919476792344620) (lf 121506572181645) (lf 121506572181645)) (node (lf 138001260109995) (lf 93467883945996) (lf 138001260109995) (lf 138001260109995)) (node (lf 67626072694859) (lf 115462277578826) (lf 67626072694859) (lf 67626072694859)) (lf 1056893)) (node (node (lf 11342766245) (lf 88520082161676) (lf 11342766245) (lf 11342766245)) (node (lf 2105529) (lf 7748371182666264117268) (lf 2105529) (lf 2105529)) (lf 17114587351) (lf 3391835))) (node (node (node (lf 13892968591) (lf 7822176175558769311768) (lf 13892968591) (lf 13892968591)) (node (lf 11879653521) (lf 11408850977) (lf 11879653521) (lf 11879653521)) (node (lf 5436465225) (lf 10335649818) (lf 5436465225) (lf 5436465225)) (lf 139653681889454)) (node (node (lf 84628054252200188107210772) (lf 6862972508620426952734) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 3825655849) (lf 93467615510536) (lf 3825655849) (lf 3825655849)) (node (lf 9003002017000365523092) (lf 107763548586026) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 69827377979483)) (node (node (lf 105014032031895) (lf 8043618185729653817398) (lf 105014032031895) (lf 105014032031895)) (node (lf 4094009373) (lf 9396125708) (lf 4094009373) (lf 4094009373)) (lf 138003676356811) (lf 3522833)) (node (node (lf 129205167038635) (lf 1125988427059118094) (lf 129205167038635) (lf 129205167038635)) (node (lf 125358554316997) (lf 97866467393556) (lf 125358554316997) (lf 125358554316997)) (lf 2105567) (lf 3506545))))) (node (node (node (node (node (lf 1237129) (lf 3473785) (lf 1237129) (lf 1237129)) (node (lf 1417261) (lf 1157516373631746068) (lf 1417261) (lf 1417261)) (node (lf 12101460473106039078920) (lf 111060607123476) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 1810593)) (node (node (lf 26939175854093) (lf 7527055291976643887128) (lf 26939175854093) (lf 26939175854093)) (node (lf 3624304691) (lf 945849391041364010) (lf 3624304691) (lf 3624304691)) (node (lf 7583965257) (lf 1098962979259252762) (lf 7583965257) (lf 7583965257)) (lf 16174948529)) (node (node (lf 119307280507029) (lf 6863008537417445982238) (lf 119307280507029) (lf 119307280507029)) (node (lf 8120639541) (lf 9002812823478508863496) (lf 8120639541) (lf 8120639541)) (node (lf 1540282755513507922) (lf 9224254835848416624682) (lf 1540282755513507922) (lf 1540282755513507922)) (lf 68177976049722)) (node (node (lf 8191075032088930599054) (lf 8043708259921224646714) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 16980091067) (lf 1125976880844734476) (lf 16980091067) (lf 16980091067)) (lf 138003407855771) (lf 3522841))) (node (node (node (lf 11342585993) (lf 6346364587667236257808) (lf 11342585993) (lf 11342585993)) (node (lf 103915460059277) (lf 17248206870) (lf 103915460059277) (lf 103915460059277)) (node (lf 129207314800843) (lf 9002776802378071228438) (lf 129207314800843) (lf 129207314800843)) (lf 15369543845)) (node (node (lf 7674638256168252833928) (lf 8855148809891132719132) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 64324987412501) (lf 1126007669787672644) (lf 64324987412501) (lf 64324987412501)) (node (lf 6040485971) (lf 7748515306650433257508) (lf 6040485971) (lf 6040485971)) (lf 68177774944308)) (node (node (lf 49481915793435) (lf 8043735266125826129950) (lf 49481915793435) (lf 49481915793435)) (node (lf 67624059232307) (lf 6567707499954620760076) (lf 67624059232307) (lf 67624059232307)) (node (lf 5973385289) (lf 107764085456946) (lf 5973385289) (lf 5973385289)) (lf 2072701)) (node (node (lf 3489988645) (lf 765700456466169864) (lf 3489988645) (lf 3489988645)) (node (lf 12819325111) (lf 9002758783581515202574) (lf 12819325111) (lf 12819325111)) (lf 8389369885) (lf 3457327))) (node (node (node (lf 41784394776589) (lf 6420223621556246741008) (lf 41784394776589) (lf 41784394776589)) (node (lf 97318524510351) (lf 945844442769276954) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912724082885) (lf 9224110711864247484442) (lf 114912724082885) (lf 114912724082885)) (lf 136355549610152)) (node (node (lf 116560313417877) (lf 7822230220953321111580) (lf 116560313417877) (lf 116560313417877)) (node (lf 103915996881045) (lf 16778535034) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327135158293) (lf 765703203366191142) (lf 64327135158293) (lf 64327135158293)) (lf 9150688575524852891828)) (node (node (lf 51129237069837) (lf 7600869300864496861228) (lf 51129237069837) (lf 51129237069837)) (node (lf 103916399648923) (lf 7231862344203410636812) (lf 103916399648923) (lf 103916399648923)) (node (lf 9150562459341049888920) (lf 111063828348996) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 2089087)) (node (node (lf 12282355879) (lf 801729253753634828) (lf 12282355879) (lf 12282355879)) (node (lf 1564861) (lf 1098956382189486094) (lf 1564861) (lf 1564861)) (lf 6376054863) (lf 3490121))) (node (node (node (lf 42882966880271) (lf 7600977371862391160848) (lf 42882966880271) (lf 42882966880271)) (node (lf 3288703017) (lf 11140382753) (lf 3288703017) (lf 3288703017)) (node (lf 12322848423588720623630) (lf 7748434236359582302234) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 16175161519)) (node (node (lf 118209782161559) (lf 9150566931048665137180) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639155) (lf 7231790284410349322248) (lf 12416639155) (lf 12416639155)) (node (lf 134704738771141) (lf 7748542329347709157414) (lf 134704738771141) (lf 134704738771141)) (lf 2039929)) (node (node (lf 1302559) (lf 9298077842039919706156) (lf 1302559) (lf 1302559)) (node (lf 9224227824150620029082) (lf 97865930522636) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 104576584825608357357961242) (lf 134154512400466) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2105593)) (node (node (lf 101716168319113) (lf 738678859104550926) (lf 101716168319113) (lf 101716168319113)) (node (lf 1613893) (lf 91269397528596) (lf 1613893) (lf 1613893)) (lf 778333) (lf 3473761)))) (node (node (node (node (lf 1368215) (lf 3416479) (lf 1368215) (lf 1368215)) (node (lf 33538124898341) (lf 882794047583322132) (lf 33538124898341) (lf 33538124898341)) (node (lf 119310502109321) (lf 137448886583316) (lf 119310502109321) (lf 119310502109321)) (lf 2105553)) (node (node (lf 82209907356971112272592904) (lf 8043699234030272217112) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 133602945179827) (lf 882803394304573490) (lf 133602945179827) (lf 133602945179827)) (node (lf 14027448521) (lf 6567788577942053109796) (lf 14027448521) (lf 14027448521)) (lf 16443662515)) (node (node (lf 6789122479188201341064) (lf 7600896314765679738910) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12416639157) (lf 9127690248) (lf 12416639157) (lf 12416639157)) (node (lf 14564384979) (lf 134151828045866) (lf 14564384979) (lf 14564384979)) (lf 140204713140443)) (node (node (lf 1318945) (lf 9150566947541339553850) (lf 1318945) (lf 1318945)) (node (lf 12684992669) (lf 81373390077966) (lf 12684992669) (lf 12684992669)) (lf 9224371956933029675162) (lf 3473693))) (node (node (node (lf 92919001391241) (lf 6198808649475800924176) (lf 92919001391241) (lf 92919001391241)) (node (lf 792728653582860428) (lf 1125988427595989014) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 128657491869899) (lf 111060741341206) (lf 128657491869899) (lf 128657491869899)) (lf 16175112361)) (node (node (lf 46732801155093) (lf 6862945485923151052828) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973740197) (lf 14093533217) (lf 101716973740197) (lf 101716973740197)) (node (lf 1089990970954121427) (lf 11006738468) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 139104664576213)) (node (node (lf 120409073885339) (lf 9298140884738121613342) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638576115755) (lf 7748299120674179547148) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973286937) (lf 111062620389426) (lf 5973286937) (lf 5973286937)) (lf 68727732019293)) (node (node (lf 98967590600869) (lf 909815644542287880) (lf 98967590600869) (lf 98967590600869)) (node (lf 12819292335) (lf 97866064740366) (lf 12819292335) (lf 12819292335)) (lf 14832853149) (lf 3391803))) (node (node (node (lf 112711552966797) (lf 6641602564839673528336) (lf 112711552966797) (lf 112711552966797)) (node (lf 11745452199) (lf 1125988427864424474) (lf 11745452199) (lf 11745452199)) (node (lf 121509793849485) (lf 91269800181786) (lf 121509793849485) (lf 121509793849485)) (lf 16846250187)) (node (node (lf 47830836387863) (lf 7822257242551085383708) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002857885867424759972) (lf 111061479817290) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762089264516544363790356) (lf 7748434242956652068902) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16712098007)) (node (node (lf 85837127663781805736230924) (lf 8855247897879028072492) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 138001394393243) (lf 9002749775282748817420) (lf 138001394393243) (lf 138001394393243)) (node (lf 67626206978075) (lf 137452107808836) (lf 67626206978075) (lf 67626206978075)) (lf 1720445434923302974)) (node (node (lf 22542605918217) (lf 10805673996) (lf 22542605918217) (lf 22542605918217)) (node (lf 2105535) (lf 84672327663636) (lf 2105535) (lf 2105535)) (lf 6375989279) (lf 3391829))) (node (node (node (lf 11745239183) (lf 6862891440528599253016) (lf 11745239183) (lf 11745239183)) (node (lf 7583703057) (lf 945847192018108454) (lf 7583703057) (lf 7583703057)) (node (lf 14027448463) (lf 7453367395972985421850) (lf 14027448463) (lf 14027448463)) (lf 17114685647)) (node (node (lf 14429905047) (lf 8043537107742221467678) (lf 14429905047) (lf 14429905047)) (node (lf 105015642841239) (lf 7231799291609604079624) (lf 105015642841239) (lf 105015642841239)) (node (lf 121510330671253) (lf 9224317884044176670758) (lf 121510330671253) (lf 121510330671253)) (lf 16712114393)) (node (node (lf 34636696870927) (lf 8043618181331607306286) (lf 34636696870927) (lf 34636696870927)) (node (lf 1548349) (lf 107761535320076) (lf 1548349) (lf 1548349)) (node (lf 121510733439131) (lf 137455329034356) (lf 121510733439131) (lf 121510733439131)) (lf 3514795)) (node (node (lf 1400875) (lf 882794047180668942) (lf 1400875) (lf 1400875)) (node (lf 5637734469) (lf 7231889370199221420052) (lf 5637734469) (lf 5637734469)) (lf 761945) (lf 3359079)))) (node (node (node (node (lf 40133852274697) (lf 3383707) (lf 40133852274697) (lf 40133852274697)) (node (lf 59926403964941) (lf 945844442366623764) (lf 59926403964941) (lf 59926403964941)) (node (lf 972891882211803272) (lf 9002956945263654748180) (lf 972891882211803272) (lf 972891882211803272)) (lf 1990885)) (node (node (lf 97316511015053) (lf 6641539521041959993372) (lf 97316511015053) (lf 97316511015053)) (node (lf 133053122248883) (lf 17248436274) (lf 133053122248883) (lf 133053122248883)) (node (lf 16174948557) (lf 747687705345048612) (lf 16174948557) (lf 16174948557)) (lf 16846315731)) (node (node (lf 7969822190145161560200) (lf 8855274911780210950174) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12416622761) (lf 945830695786921992) (lf 12416622761) (lf 12416622761)) (node (lf 122609976631447) (lf 9002920928561263624234) (lf 122609976631447) (lf 122609976631447)) (lf 140204578791611)) (node (node (lf 270353) (lf 88520082333708) (lf 270353) (lf 270353)) (node (lf 4228341815) (lf 82472901722126) (lf 4228341815) (lf 4228341815)) (lf 1810525) (lf 3408159))) (node (node (node (lf 900812294652559497) (lf 7822122127965194256400) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1433647) (lf 765700457674129434) (lf 1433647) (lf 1433647)) (node (lf 59928551710789) (lf 137449020801046) (lf 59928551710789) (lf 59928551710789)) (lf 16712081609)) (node (node (lf 46182978224149) (lf 7822194192156302082076) (lf 46182978224149) (lf 46182978224149)) (node (lf 103915996995733) (lf 884769) (lf 103915996995733) (lf 103915996995733)) (node (lf 133055538446547) (lf 9224281854147646013476) (lf 133055538446547) (lf 133055538446547)) (lf 136905641205941)) (node (node (lf 981886983952629915) (lf 7822320299542938452008) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 32439015923739) (lf 6124994649384040972300) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711885015) (lf 137450899849266) (lf 16711885015) (lf 16711885015)) (lf 114852675792889672121417788)) (node (node (lf 125356406571173) (lf 725157614727577612) (lf 125356406571173) (lf 125356406571173)) (node (lf 17114325151) (lf 111060204470286) (lf 17114325151) (lf 17114325151)) (lf 16980353229) (lf 3473729))) (node (node (node (lf 112161730035853) (lf 7895981161854204739600) (lf 112161730035853) (lf 112161730035853)) (node (lf 12819226791) (lf 17248321572) (lf 12819226791) (lf 12819226791)) (node (lf 8117504253868195217548) (lf 9224119719063502241818) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 68727060930605)) (node (node (lf 47281013456919) (lf 9150422815860589019164) (lf 47281013456919) (lf 47281013456919)) (node (lf 9002857885867424645268) (lf 1126015366369067090) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704738771155) (lf 882796793678037030) (lf 134704738771155) (lf 134704738771155)) (lf 16711868599)) (node (node (lf 103914386186381) (lf 7379535393577343860780) (lf 103914386186381) (lf 103914386186381)) (node (lf 105015911211163) (lf 7748380185467472363532) (lf 105015911211163) (lf 105015911211163)) (node (lf 67626341195851) (lf 9224317900536851087428) (lf 67626341195851) (lf 67626341195851)) (lf 2089151)) (node (node (lf 10920724719606218129416) (lf 909804099200434188) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 2105533) (lf 9224065672569438814228) (lf 2105533) (lf 2105533)) (lf 17114587355) (lf 3424599))) (node (node (node (lf 113811198713999) (lf 6862900447727854010392) (lf 113811198713999) (lf 113811198713999)) (node (lf 11879686313) (lf 1157562554328760358) (lf 11879686313) (lf 11879686313)) (node (lf 999913480378728590) (lf 9224254827052323602458) (lf 999913480378728590) (lf 999913480378728590)) (lf 139654084772014)) (node (node (lf 31337759301653) (lf 7527046288075924013086) (lf 31337759301653) (lf 31337759301653)) (node (lf 12819292327) (lf 91268592222216) (lf 12819292327) (lf 12819292327)) (node (lf 8117540287063797563540) (lf 7748434245155675324458) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16711884985)) (node (node (lf 86441664369572614550798350) (lf 7822257255745224917044) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8389107771) (lf 9002893890470824935436) (lf 8389107771) (lf 8389107771)) (lf 122610245066955) (lf 3440913)) (node (node (lf 3892674603) (lf 945844441963970574) (lf 3892674603) (lf 3892674603)) (node (lf 116561924391109) (lf 9002776801278559600660) (lf 116561924391109) (lf 116561924391109)) (lf 1827037) (lf 3408241)))) (node (node (node (node (lf 39584029343753) (lf 3506559) (lf 39584029343753) (lf 39584029343753)) (node (lf 97318390292645) (lf 765700457405693974) (lf 97318390292645) (lf 97318390292645)) (node (lf 6040420427) (lf 90170020102166) (lf 6040420427) (lf 6040420427)) (lf 1876165)) (node (node (lf 114910844559501) (lf 7600770212876601507868) (lf 114910844559501) (lf 114910844559501)) (node (lf 31339638579237) (lf 13154656324) (lf 31339638579237) (lf 31339638579237)) (node (lf 16174948497) (lf 7748398213060121411620) (lf 16174948497) (lf 16174948497)) (lf 68727597867093)) (node (node (lf 50031738724379) (lf 8043681222930297585694) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622809) (lf 9002650696090946486284) (lf 16711622809) (lf 16711622809)) (node (lf 5973401685) (lf 9224317886243199926314) (lf 5973401685) (lf 5973401685)) (lf 9372081034555501002938)) (node (node (lf 1319057) (lf 137449759055994) (lf 1319057) (lf 1319057)) (node (lf 4228309023) (lf 7231871352502177021966) (lf 4228309023) (lf 4228309023)) (lf 6241869853) (lf 3522847))) (node (node (node (lf 42334217707533) (lf 6862900443329807499280) (lf 42334217707533) (lf 42334217707533)) (node (lf 34637770743823) (lf 10805788698) (lf 34637770743823) (lf 34637770743823)) (node (lf 44535388872717) (lf 7453223280784909303834) (lf 44535388872717) (lf 44535388872717)) (lf 136355549839560)) (node (node (lf 117110136348821) (lf 7527055294175667142684) (lf 117110136348821) (lf 117110136348821)) (node (lf 134702322573461) (lf 16375881844) (lf 134702322573461) (lf 134702322573461)) (node (lf 51132995625029) (lf 6567806593440074252326) (lf 51132995625029) (lf 51132995625029)) (lf 139104664330421)) (node (node (lf 15944730714125) (lf 6715425585324827770924) (lf 15944730714125) (lf 15944730714125)) (node (lf 94905178124558541550665770) (lf 693631315676971020) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564368537) (lf 945853785531105330) (lf 14564368537) (lf 14564368537)) (lf 1153060609606975708)) (node (node (lf 3691372583) (lf 725164211797442572) (lf 3691372583) (lf 3691372583)) (node (lf 466993) (lf 137448483930126) (lf 466993) (lf 466993)) (lf 6376087639) (lf 3375433))) (node (node (node (lf 43432789811215) (lf 7527055287578597376016) (lf 43432789811215) (lf 43432789811215)) (node (lf 3288719405) (lf 1125990077601628196) (lf 3288719405) (lf 3288719405)) (node (lf 990906280989720716) (lf 9002776804577094483994) (lf 990906280989720716) (lf 990906280989720716)) (lf 61579966644268)) (node (node (lf 100615985504407) (lf 8043699236229295472668) (lf 100615985504407) (lf 100615985504407)) (node (lf 30239992635415) (lf 6567671468958578475016) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510330785941) (lf 115459861659686) (lf 121510330785941) (lf 121510330785941)) (lf 139654621708470)) (node (node (lf 8117288054694580748428) (lf 7896107278036934131756) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 138001260109979) (lf 7748398199865981878284) (lf 138001260109979) (lf 138001260109979)) (node (lf 50033349713947) (lf 13556875338) (lf 50033349713947) (lf 50033349713947)) (lf 1056889)) (node (node (lf 11879653543) (lf 1098966829160628236) (lf 11879653543) (lf 11879653543)) (node (lf 1450145) (lf 738671709997269012) (lf 1450145) (lf 1450145)) (lf 14967038111) (lf 3490139))) (node (node (node (lf 113811198828687) (lf 6641602569237720039448) (lf 113811198828687) (lf 113811198828687)) (node (lf 16174686377) (lf 11409825834) (lf 16174686377) (lf 16174686377)) (node (lf 7583965263) (lf 134150754304026) (lf 7583965263) (lf 7583965263)) (lf 1974385)) (node (node (lf 84628054252200188107210760) (lf 8043564129339985739806) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 3825655833) (lf 7748398197666958622728) (lf 3825655833) (lf 3825655833)) (node (lf 9003002018649834291348) (lf 7453367404769078444074) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 69827377979451)) (node (node (lf 122606218076311) (lf 9297996782744185028662) (lf 122606218076311) (lf 122606218076311)) (node (lf 8389107741) (lf 134149814779916) (lf 8389107741) (lf 8389107741)) (lf 122610245001371) (lf 3408153)) (node (node (lf 102266259734699) (lf 725164212334313492) (lf 102266259734699) (lf 102266259734699)) (node (lf 1646665) (lf 7748434233061047418900) (lf 1646665) (lf 1646665)) (lf 1826977) (lf 3375481))))) (node (node (node (node (node (lf 1368201) (lf 3506553) (lf 1368201) (lf 1368201)) (node (lf 26941055131685) (lf 765700457271476244) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027399365) (lf 115458653700116) (lf 14027399365) (lf 14027399365)) (lf 1777873)) (node (node (lf 26939175837705) (lf 7822230218754297856024) (lf 26939175837705) (lf 26939175837705)) (node (lf 3892740147) (lf 93469293772842) (lf 3892740147) (lf 3892740147)) (node (lf 5436416017) (lf 1125984577426128922) (lf 5436416017) (lf 5436416017)) (lf 2007283)) (node (node (lf 101715094446217) (lf 8043600158137004769310) (lf 101715094446217) (lf 101715094446217)) (node (lf 3825541145) (lf 107761266884616) (lf 3825541145) (lf 3825541145)) (node (lf 12617996333166656897046) (lf 111062083518506) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 69277487677498)) (node (node (lf 8191210140627843104918) (lf 8043735281518988918842) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12685058221) (lf 9224470992137856385036) (lf 12685058221) (lf 12685058221)) (lf 138003407790235) (lf 3375389))) (node (node (node (lf 13490069641) (lf 7526956208386795044880) (lf 13490069641) (lf 13490069641)) (node (lf 97318390243469) (lf 909809593067249686) (lf 97318390243469) (lf 97318390243469)) (node (lf 119860593524939) (lf 97866601611286) (lf 119860593524939) (lf 119860593524939)) (lf 2932774)) (node (node (lf 1220629) (lf 9150296715071022415900) (lf 1220629) (lf 1220629)) (node (lf 64325255864357) (lf 13556596769) (lf 64325255864357) (lf 64325255864357)) (node (lf 6040502355) (lf 9224254832549881741348) (lf 6040502355) (lf 6040502355)) (lf 65978550091828)) (node (node (lf 49481915809819) (lf 8043744273325080887326) (lf 49481915809819) (lf 49481915809819)) (node (lf 33539064422427) (lf 7231790286609372577804) (lf 33539064422427) (lf 33539064422427)) (node (lf 8120901717) (lf 7748515314347014651954) (lf 8120901717) (lf 8120901717)) (lf 68727732084845)) (node (node (lf 3490021413) (lf 801729253485199368) (lf 3490021413) (lf 3490021413)) (node (lf 12819325103) (lf 7231889366900686536718) (lf 12819325103) (lf 12819325103)) (lf 14832853205) (lf 3522863))) (node (node (node (lf 41784394874893) (lf 7822176171160722800656) (lf 41784394874893) (lf 41784394874893)) (node (lf 11879702699) (lf 1157540563290570778) (lf 11879702699) (lf 11879702699)) (node (lf 114912724082829) (lf 6272640667264605274138) (lf 114912724082829) (lf 114912724082829)) (lf 2056427)) (node (node (lf 954862087519273109) (lf 6863008536317934354460) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 134702859460773) (lf 16778272890) (lf 134702859460773) (lf 134702859460773)) (node (lf 48933972254741) (lf 9224137740059081523238) (lf 48933972254741) (lf 48933972254741)) (lf 9298262528114529304756)) (node (node (lf 85835946946058649289785356) (lf 7822230229749414133804) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 138001394393267) (lf 90169349013516) (lf 138001394393267) (lf 138001394393267)) (node (lf 1794139) (lf 115461874925636) (lf 1794139) (lf 1794139)) (lf 1720445434923532350)) (node (node (lf 100067236446375) (lf 882794047046451212) (lf 100067236446375) (lf 100067236446375)) (node (lf 1564857) (lf 82473304375316) (lf 1564857) (lf 1564857)) (lf 8523604055) (lf 3539273))) (node (node (node (lf 42884040622095) (lf 9298140877041540218896) (lf 42884040622095) (lf 42884040622095)) (node (lf 3288702993) (lf 11141390374) (lf 3288702993) (lf 3288702993)) (node (lf 1504253957957607438) (lf 801725403315453978) (lf 1504253957957607438) (lf 1504253957957607438)) (lf 17114734799)) (node (node (lf 12282224791) (lf 9298140883638609985564) (lf 12282224791) (lf 12282224791)) (node (lf 12416639143) (lf 81372987424776) (lf 12416639143) (lf 12416639143)) (node (lf 119311307415701) (lf 9224281855247157641254) (lf 119311307415701) (lf 119311307415701)) (lf 13872528070710125068344)) (node (node (lf 17044242358287) (lf 8043708252224643252268) (lf 17044242358287) (lf 17044242358287)) (node (lf 9224227824150619963546) (lf 7453286323483111211020) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 104576584825608357357895706) (lf 137453047332946) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2105585)) (node (node (lf 12416524453) (lf 747686058359308302) (lf 12416524453) (lf 12416524453)) (node (lf 46734412161093) (lf 7748380189865518874644) (lf 46734412161093) (lf 46734412161093)) (lf 778329) (lf 3490145)))) (node (node (node (node (lf 91269532598408) (lf 3506557) (lf 91269532598408) (lf 91269532598408)) (node (lf 24741897609229) (lf 10805739540) (lf 24741897609229) (lf 24741897609229)) (node (lf 13490495625) (lf 909808495837659156) (lf 13490495625) (lf 13490495625)) (lf 1712289)) (node (node (lf 82209907429036952849072140) (lf 6198817663272125448220) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 133603213615283) (lf 11945787425) (lf 133603213615283) (lf 133603213615283)) (node (lf 16174948559) (lf 7231871364596804927524) (lf 16174948559) (lf 16174948559)) (lf 2056435)) (node (node (lf 7969714099905612644488) (lf 7822257243650597011486) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12416639145) (lf 134149546344456) (lf 12416639145) (lf 12416639145)) (node (lf 119311441748119) (lf 137450362978346) (lf 119311441748119) (lf 119311441748119)) (lf 139105067229403)) (node (node (lf 270367) (lf 9298140900131284402234) (lf 270367) (lf 270367)) (node (lf 16980091053) (lf 7748299121773691174926) (lf 16980091053) (lf 16980091053)) (lf 9224371956933029609626) (lf 3490077))) (node (node (node (lf 110511187435657) (lf 6420169578360718196752) (lf 110511187435657) (lf 110511187435657)) (node (lf 846773498580123788) (lf 738678859909857306) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1679437) (lf 115458787917846) (lf 1679437) (lf 1679437)) (lf 16711983305)) (node (node (lf 46732801187861) (lf 8043537106642709839900) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973740181) (lf 14094180434) (lf 101716973740181) (lf 101716973740181)) (node (lf 119861130461395) (lf 134151425392676) (lf 119861130461395) (lf 119861130461395)) (lf 139104664576181)) (node (node (lf 120409073901723) (lf 9371927861033094037534) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638576115739) (lf 666609717912698892) (lf 34638576115739) (lf 34638576115739)) (node (lf 8120901657) (lf 115460666966066) (lf 8120901657) (lf 8120901657)) (lf 68727732019261)) (node (node (lf 1026919682631073957) (lf 945844441561317384) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 12819292319) (lf 9002812826777043746830) (lf 12819292319) (lf 12819292319)) (lf 14832804045) (lf 3375425))) (node (node (node (lf 94568470151309) (lf 6862963493724590800912) (lf 94568470151309) (lf 94568470151309)) (node (lf 105015105904783) (lf 765702107411333156) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912724033677) (lf 7453232287984164061210) (lf 114912724033677) (lf 114912724033677)) (lf 16846250155)) (node (node (lf 47832447000599) (lf 7896044218846057807900) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857885867424759956) (lf 1098989370558283850) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400632852) (lf 801732000385220646) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16712097975)) (node (node (lf 86322065875085) (lf 9150395803058917769260) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015911276715) (lf 6567788564747913576460) (lf 105015911276715) (lf 105015911276715)) (node (lf 52232909905995) (lf 7748542345840383574084) (lf 52232909905995) (lf 52232909905995)) (lf 2089211)) (node (node (lf 26940786647049) (lf 17248124940) (lf 26940786647049) (lf 26940786647049)) (node (lf 1548473) (lf 7748326146669990330388) (lf 1548473) (lf 1548473)) (lf 8523603999) (lf 3424597))) (node (node (node (lf 13892722831) (lf 7526974227183351070744) (lf 13892722831) (lf 13892722831)) (node (lf 11879702701) (lf 1157540564095877158) (lf 11879702701) (lf 11879702701)) (node (lf 14966972619) (lf 7748515301152875118618) (lf 14966972619) (lf 14966972619)) (lf 17114685615)) (node (node (lf 963870386419859607) (lf 6420241643651337650206) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12819292339) (lf 82472499068936) (lf 12819292339) (lf 12819292339)) (node (lf 134705007206549) (lf 7231925411090868355114) (lf 134705007206549) (lf 134705007206549)) (lf 16712114361)) (node (node (lf 52228882915343) (lf 9297996778346138517550) (lf 52228882915343) (lf 52228882915343)) (node (lf 4094124085) (lf 7453367388276404027404) (lf 4094124085) (lf 4094124085)) (node (lf 138003542139083) (lf 9002956974950468698186) (lf 138003542139083) (lf 138003542139083)) (lf 3547567)) (node (node (lf 32438747504683) (lf 10805690382) (lf 32438747504683) (lf 32438747504683)) (node (lf 5637767237) (lf 93468420816916) (lf 5637767237) (lf 5637767237)) (lf 761937) (lf 3424615)))) (node (node (node (node (lf 40134926016521) (lf 3408255) (lf 40134926016521) (lf 40134926016521)) (node (lf 59927477723173) (lf 88520619032596) (lf 59927477723173) (lf 59927477723173)) (node (lf 1663051) (lf 9224317874148572020756) (lf 1663051) (lf 1663051)) (lf 1990891)) (node (node (lf 114908697059469) (lf 6862900449926877265948) (lf 114908697059469) (lf 114908697059469)) (node (lf 133053390684339) (lf 909824992068845618) (lf 133053390684339) (lf 133053390684339)) (node (lf 14027432081) (lf 7231889378995314442276) (lf 14027432081) (lf 14027432081)) (lf 16846315699)) (node (node (lf 1269787) (lf 9150422816960100646942) (lf 1269787) (lf 1269787)) (node (lf 12416622745) (lf 1098953083654602760) (lf 12416622745) (lf 12416622745)) (node (lf 14430134423) (lf 9224281857446180896810) (lf 14430134423) (lf 14430134423)) (lf 140204578660539)) (node (node (lf 1319071) (lf 88520216551438) (lf 1319071) (lf 1319071)) (node (lf 4228341807) (lf 84671925010446) (lf 4228341807) (lf 4228341807)) (lf 6241869909) (lf 3440927))) (node (node (node (lf 1155085) (lf 8043483056850111528976) (lf 1155085) (lf 1155085)) (node (lf 26941189349391) (lf 801729254693158938) (lf 26941189349391) (lf 26941189349391)) (node (lf 42336231399437) (lf 945838392368316438) (lf 42336231399437) (lf 42336231399437)) (lf 16712081577)) (node (node (lf 46182978256917) (lf 8043555121041219354652) (lf 46182978256917) (lf 46182978256917)) (node (lf 134702859460787) (lf 1319020) (lf 134702859460787) (lf 134702859460787)) (node (lf 1744981) (lf 945846088949710884) (lf 1744981) (lf 1744981)) (lf 136905641074869)) (node (node (lf 119859250954395) (lf 6641611587432091074604) (lf 119859250954395) (lf 119859250954395)) (node (lf 67623924949035) (lf 82472767504396) (lf 67623924949035) (lf 67623924949035)) (node (lf 14564384921) (lf 7748542335944778924082) (lf 14564384921) (lf 14564384921)) (lf 114852675792886373586534460)) (node (node (lf 1368103) (lf 725160913262510092) (lf 1368103) (lf 1368103)) (node (lf 516153) (lf 115458251046926) (lf 516153) (lf 516153)) (lf 14832738461) (lf 3506497))) (node (node (node (lf 918828892453732493) (lf 8043555114444149587984) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12819226767) (lf 909817295487451172) (lf 12819226767) (lf 12819226767)) (node (lf 936861435992506508) (lf 7231889373497756303386) (lf 936861435992506508) (lf 936861435992506508)) (lf 68726792233005)) (node (node (lf 47282624069655) (lf 9297996768450533867548) (lf 47282624069655) (lf 47282624069655)) (node (lf 1499191) (lf 134151224066156) (lf 1499191) (lf 1499191)) (node (lf 119311307530389) (lf 9002893904764476096550) (lf 119311307530389) (lf 119311307530389)) (lf 17114751159)) (node (node (lf 121506572230797) (lf 7527109346167288709164) (lf 121506572230797) (lf 121506572230797)) (node (lf 138001528610971) (lf 747674511205515276) (lf 138001528610971) (lf 138001528610971)) (node (lf 52232909840411) (lf 1098986069003436100) (lf 52232909840411) (lf 52232909840411)) (lf 17114587327)) (node (node (lf 97318121824421) (lf 945844441829752844) (lf 97318121824421) (lf 97318121824421)) (node (lf 1515697) (lf 6125057704176870785044) (lf 1515697) (lf 1515697)) (lf 14967070879) (lf 3539287))) (node (node (node (lf 11745353871) (lf 7526983234382605828120) (lf 11745353871) (lf 11745353871)) (node (lf 11879686289) (lf 801734202965245994) (lf 11879686289) (lf 11879686289)) (node (lf 1712209) (lf 111061009776666) (lf 1712209) (lf 1712209)) (lf 131957100495022)) (node (node (lf 31337759285257) (lf 7600833264370896437278) (lf 31337759285257) (lf 31337759285257)) (node (lf 12819292311) (lf 7748380183268449107976) (lf 12819292311) (lf 12819292311)) (node (lf 9003002018649834406036) (lf 801734199408476202) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16712114393)) (node (node (lf 86441664369572614550765582) (lf 8043618184630142189620) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4094074909) (lf 111060070252556) (lf 4094074909) (lf 4094074909)) (lf 138003676356819) (lf 3457297)) (node (node (lf 3892690987) (lf 88520216379406) (lf 3892690987) (lf 3892690987)) (node (lf 125358017413317) (lf 9224137730163476873236) (lf 125358017413317) (lf 125358017413317)) (lf 1827033) (lf 3457393)))) (node (node (node (node (lf 39585103085577) (lf 3539327) (lf 39585103085577) (lf 39585103085577)) (node (lf 97318390292621) (lf 801729254424723478) (lf 97318390292621) (lf 97318390292621)) (node (lf 6040436811) (lf 91269531746326) (lf 6040436811) (lf 6040436811)) (lf 1876133)) (node (node (lf 7674566190327676371080) (lf 7822131141761518780444) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 33538661834789) (lf 909834887673495620) (lf 33538661834789) (lf 33538661834789)) (node (lf 1728595) (lf 7231925407792333471780) (lf 1728595) (lf 1728595)) (lf 68727597867061)) (node (node (lf 50031738740763) (lf 7600977379558972555294) (lf 50031738740763) (lf 50031738740763)) (node (lf 1531963) (lf 5682263784414951669772) (lf 1531963) (lf 1531963)) (node (lf 5973401673) (lf 1098971775352274986) (lf 5973401673) (lf 5973401673)) (lf 9372081034554964132026)) (node (node (lf 1351717) (lf 725160912994074632) (lf 1351717) (lf 1351717)) (node (lf 4228243487) (lf 91268994875406) (lf 4228243487) (lf 4228243487)) (lf 6241820749) (lf 3424553))) (node (node (node (lf 42334217805837) (lf 7526983229984559317008) (lf 42334217805837) (lf 42334217805837)) (node (lf 34637770711055) (lf 10335821850) (lf 34637770711055) (lf 34637770711055)) (node (lf 51132458639373) (lf 7748371185964799000602) (lf 51132458639373) (lf 51132458639373)) (lf 136355549839528)) (node (node (lf 98966516727957) (lf 7600842270470639566876) (lf 98966516727957) (lf 98966516727957)) (node (lf 101716973625493) (lf 16375619700) (lf 101716973625493) (lf 101716973625493)) (node (lf 51132995624981) (lf 7231889380094826070054) (lf 51132995624981) (lf 51132995624981)) (lf 9298276040563618513108)) (node (node (lf 33537051025429) (lf 6862999537914772619308) (lf 33537051025429) (lf 33537051025429)) (node (lf 94905178124558541550665754) (lf 9002704739286475030540) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711885001) (lf 9002956961756329164850) (lf 16711885001) (lf 16711885001)) (lf 1153060609606975676)) (node (node (lf 29689901285415) (lf 738678858970333196) (lf 29689901285415) (lf 29689901285415)) (node (lf 1056825) (lf 9002920913168100835342) (lf 1056825) (lf 1056825)) (lf 6376087631) (lf 3408201))) (node (node (node (lf 43433863553039) (lf 8043564121643404345360) (lf 43433863553039) (lf 43433863553039)) (node (lf 3288719401) (lf 765703206922960934) (lf 3288719401) (lf 3288719401)) (node (lf 1695823) (lf 9224137733462011756570) (lf 1695823) (lf 1695823)) (lf 68177036410924)) (node (node (lf 118208171548823) (lf 8043708243428550230044) (lf 118208171548823) (lf 118208171548823)) (node (lf 11437260579666835947542) (lf 76974940848136) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 134704470319301) (lf 11140956198) (lf 134704470319301) (lf 134704470319301)) (lf 136355683942582)) (node (node (lf 8117414157133615939732) (lf 8043681230626878980140) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 138001260044443) (lf 9002776796880513089548) (lf 138001260044443) (lf 138001260044443)) (node (lf 67626072694811) (lf 134153975529546) (lf 67626072694811) (lf 67626072694811)) (lf 1056881)) (node (node (lf 12416524455) (lf 1125988426924900364) (lf 12416524455) (lf 12416524455)) (node (lf 2105521) (lf 9224110708565712601108) (lf 2105521) (lf 2105521)) (lf 17114587343) (lf 3375457))) (node (node (node (lf 927837191354318991) (lf 6862963498122637312024) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16174686353) (lf 11409563690) (lf 16174686353) (lf 16174686353)) (node (lf 5436465169) (lf 137449289236506) (lf 5436465169) (lf 5436465169)) (lf 1657395039200477232)) (node (node (lf 84628054252200188107194376) (lf 6862999530218191224862) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8120639543) (lf 9002776794681489833992) (lf 8120639543) (lf 8120639543)) (node (lf 1761367) (lf 7748515309948968140842) (lf 1761367) (lf 1761367)) (lf 68727731871803)) (node (node (lf 105014032031887) (lf 9298140897932261146678) (lf 105014032031887) (lf 105014032031887)) (node (lf 12685107381) (lf 137448349712396) (lf 12685107381) (lf 12685107381)) (lf 138003676356763) (lf 3424537)) (node (node (lf 128654538801323) (lf 693635715132768276) (lf 128654538801323) (lf 128654538801323)) (node (lf 1477229061658452036) (lf 9002812830075578630164) (lf 1477229061658452036) (lf 1477229061658452036)) (lf 1810649) (lf 3408249))))) (node (node (node (node (node (lf 1237135) (lf 3539321) (lf 1237135) (lf 1237135)) (node (lf 26941055131661) (lf 1157518572655034388) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912455598217) (lf 9932996628) (lf 114912455598217) (lf 114912455598217)) (lf 2105561)) (node (node (lf 44531361882121) (lf 8043618169236979400728) (lf 44531361882121) (lf 44531361882121)) (node (lf 3892756531) (lf 1098971778372239402) (lf 3892756531) (lf 3892756531)) (node (lf 7583965201) (lf 9224470999834437779482) (lf 7583965201) (lf 7583965201)) (lf 16846332147)) (node (node (lf 119307280490633) (lf 7379535385880762466334) (lf 119307280490633) (lf 119307280490633)) (node (lf 8120639529) (lf 111059801817096) (lf 8120639529) (lf 8120639529)) (node (lf 12617996333166656897046) (lf 115460130095146) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 140204713140467)) (node (node (lf 8191210140627843104910) (lf 8043744288718243676218) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12685058205) (lf 6567707501054132387854) (lf 12685058205) (lf 12685058205)) (lf 9224371956933029675210) (lf 3391773))) (node (node (node (lf 11342651529) (lf 7822104113566684741648) (lf 11342651529) (lf 11342651529)) (node (lf 103915460010125) (lf 88520753250326) (lf 103915460010125) (lf 103915460010125)) (node (lf 128656686547147) (lf 107762206408726) (lf 128656686547147) (lf 128656686547147)) (lf 16712081637)) (node (node (lf 29139004497941) (lf 9297870667660967264284) (lf 29139004497941) (lf 29139004497941)) (node (lf 64325524299813) (lf 13557309514) (lf 64325524299813) (lf 64325524299813)) (node (lf 120410953392339) (lf 111061680865316) (lf 120410953392339) (lf 120410953392339)) (lf 68177573347380)) (node (node (lf 102815008792731) (lf 8855419026968287068190) (lf 102815008792731) (lf 102815008792731)) (node (lf 67624059232299) (lf 81373255860236) (lf 67624059232299) (lf 67624059232299)) (node (lf 5973385241) (lf 882803390747803698) (lf 5973385241) (lf 5973385241)) (lf 68727732084829)) (node (node (lf 99517413531813) (lf 10805641224) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819325087) (lf 93468018163726) (lf 12819325087) (lf 12819325087)) (lf 14832853197) (lf 3359031))) (node (node (node (lf 95118293082253) (lf 8043537100045640073232) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702695) (lf 88521021685786) (lf 11879702695) (lf 11879702695)) (node (lf 121509793849541) (lf 6567788572444494970906) (lf 121509793849541) (lf 121509793849541)) (lf 1925323)) (node (node (lf 1237015) (lf 8043600157037493141532) (lf 1237015) (lf 1237015)) (node (lf 134702322458773) (lf 17249026170) (lf 134702322458773) (lf 134702322458773)) (node (lf 51132995510293) (lf 7231925408891845099558) (lf 51132995510293) (lf 51132995510293)) (lf 9298276040562678857908)) (node (node (lf 85837127663781805736280084) (lf 7896017206044386557996) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 103916399583387) (lf 7453223273088327909388) (lf 103916399583387) (lf 103916399583387)) (node (lf 51133398278171) (lf 13154222148) (lf 51133398278171) (lf 51133398278171)) (lf 14093889002893577273406)) (node (node (lf 1384489) (lf 882782501436162060) (lf 1384489) (lf 1384489)) (node (lf 1564849) (lf 6125012668180596998164) (lf 1564849) (lf 1564849)) (lf 6376054815) (lf 3391821))) (node (node (node (lf 42884040736783) (lf 5829873772398985314328) (lf 42884040736783) (lf 42884040736783)) (node (lf 3288670225) (lf 11141128230) (lf 3288670225) (lf 3288670225)) (node (lf 14027448523) (lf 9002812833374113513498) (lf 14027448523) (lf 14027448523)) (lf 17114734767)) (node (node (lf 14429708439) (lf 9371927859933582409756) (lf 14429708439) (lf 14429708439)) (node (lf 12416639127) (lf 7453151213295266594824) (lf 12416639127) (lf 12416639127)) (node (lf 134704738771093) (lf 945847188461338662) (lf 134704738771093) (lf 134704738771093)) (lf 1693423836756377656)) (node (node (lf 34636696870935) (lf 8855419034664868462636) (lf 34636696870935) (lf 34636696870935)) (node (lf 9224218816401005428890) (lf 9002812825677532119052) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 121510733439179) (lf 16375513196) (lf 121510733439179) (lf 121510733439179)) (lf 3449251)) (node (node (lf 11342749833) (lf 765700456868823054) (lf 11342749833) (lf 11342749833)) (node (lf 46184589230149) (lf 747678909252026388) (lf 46184589230149) (lf 46184589230149)) (lf 778321) (lf 3514795)))) (node (node (node (node (lf 1122313) (lf 3539325) (lf 1122313) (lf 1122313)) (node (lf 59926403964965) (lf 17248190484) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027399305) (lf 9002920916466635718676) (lf 14027399305) (lf 14027399305)) (lf 9445732885817342951584)) (node (node (lf 82209907429036952849072136) (lf 6346391615862070296604) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 102266796671155) (lf 11946696754) (lf 102266796671155) (lf 102266796671155)) (node (lf 14027448465) (lf 91270471270436) (lf 14027448465) (lf 14027448465)) (lf 1990867)) (node (node (lf 7969822190145161576596) (lf 7896044219945569435678) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12416639129) (lf 137448081276936) (lf 12416639129) (lf 12416639129)) (node (lf 14564384919) (lf 7748542331546732412970) (lf 14564384919) (lf 14564384919)) (lf 139105067163867)) (node (node (lf 270365) (lf 9371927876426256826426) (lf 270365) (lf 270365)) (node (lf 16980091037) (lf 666610817424326670) (lf 16980091037) (lf 16980091037)) (lf 9224362949183415074970) (lf 3522845))) (node (node (node (lf 110512261177481) (lf 6862891436130552741904) (lf 110512261177481) (lf 110512261177481)) (node (lf 846771849111306380) (lf 747686059164614682) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535388921925) (lf 10067214358) (lf 44535388921925) (lf 44535388921925)) (lf 16711983273)) (node (node (lf 28589181566997) (lf 6641602571436743295004) (lf 28589181566997) (lf 28589181566997)) (node (lf 134702591025331) (lf 14093918290) (lf 134702591025331) (lf 134702591025331)) (node (lf 133055269994707) (lf 137449960325156) (lf 133055269994707) (lf 133055269994707)) (lf 139104933028053)) (node (node (lf 102265185861787) (lf 6641602578033813061672) (lf 102265185861787) (lf 102265185861787)) (node (lf 67624193450035) (lf 9002677717688710758412) (lf 67624193450035) (lf 67624193450035)) (node (lf 14564384981) (lf 11946262578) (lf 14564384981) (lf 14564384981)) (lf 68727329366077)) (node (node (lf 125355869667493) (lf 1098966828892192776) (lf 125355869667493) (lf 125355869667493)) (node (lf 12819226783) (lf 107761669537806) (lf 12819226783) (lf 12819226783)) (lf 16980353237) (lf 3408193))) (node (node (node (lf 112160656195725) (lf 7379472327789397770256) (lf 112160656195725) (lf 112160656195725)) (node (lf 12819226795) (lf 801730904430362660) (lf 12819226795) (lf 12819226795)) (node (lf 121509793800333) (lf 7748380193164053757978) (lf 121509793800333) (lf 121509793800333)) (lf 15772246187)) (node (node (lf 47832447049751) (lf 8043618171436002656284) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002839869819446395028) (lf 1126010968322555978) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400518164) (lf 107763280150566) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 17114800343)) (node (node (lf 103914386186389) (lf 9297969755648862617644) (lf 103914386186389) (lf 103914386186389)) (node (lf 105015911276699) (lf 7231871351402665394188) (lf 105015911276699) (lf 105015911276699)) (node (lf 67626341195859) (lf 909834884116725828) (lf 67626341195859) (lf 67626341195859)) (lf 17114816703)) (node (node (lf 31338833158153) (lf 909804095509110796) (lf 31338833158153) (lf 31338833158153)) (node (lf 1548465) (lf 693635713723482132) (lf 1548465) (lf 1548465)) (lf 14967070935) (lf 3539285))) (node (node (node (lf 96217938927759) (lf 8043483061248158040088) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879702697) (lf 1157559255793827878) (lf 11879702697) (lf 11879702697)) (node (lf 13893197967) (lf 882790196608270362) (lf 13893197967) (lf 13893197967)) (lf 17114456239)) (node (node (lf 1253401) (lf 6641602572536254922782) (lf 1253401) (lf 1253401)) (node (lf 12282388647) (lf 84671522357256) (lf 12282388647) (lf 12282388647)) (node (lf 134704470204565) (lf 97867943788586) (lf 134704470204565) (lf 134704470204565)) (lf 2040025)) (node (node (lf 52231030431771) (lf 9371783754641110941742) (lf 52231030431771) (lf 52231030431771)) (node (lf 4094124077) (lf 7748515293456293724172) (lf 4094124077) (lf 4094124077)) (node (lf 121510733373595) (lf 1098989367538319434) (lf 121510733373595) (lf 121510733373595)) (lf 3383707)) (node (node (lf 31888924573739) (lf 17248141326) (lf 31888924573739) (lf 31888924573739)) (node (lf 117111747322053) (lf 7453250299084138692628) (lf 117111747322053) (lf 117111747322053)) (lf 1056857) (lf 3457383)))) (node (node (node (node (lf 40134926082057) (lf 3441023) (lf 40134926082057) (lf 40134926082057)) (node (lf 59926403915789) (lf 1098966829697499156) (lf 59926403915789) (lf 59926403915789)) (node (lf 50033081294923) (lf 84672461881366) (lf 50033081294923) (lf 50033081294923)) (lf 16242262244)) (node (node (lf 97316510998665) (lf 7379409283991684235292) (lf 97316510998665) (lf 97316510998665)) (node (lf 133053390700723) (lf 945853789087875122) (lf 133053390700723) (lf 133053390700723)) (node (lf 16174948553) (lf 93469494558756) (lf 16174948553) (lf 16174948553)) (lf 16309182643)) (node (node (lf 32437673631771) (lf 9297996769550045495326) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622837) (lf 6272532573176966791180) (lf 16711622837) (lf 16711622837)) (node (lf 999917878962176150) (lf 945849387484594218) (lf 999917878962176150) (lf 999917878962176150)) (lf 9372081034555501134042)) (node (node (lf 1319069) (lf 93469293944874) (lf 1319069) (lf 1319069)) (node (lf 4228341791) (lf 9002704740385986658318) (lf 4228341791) (lf 4228341791)) (lf 6241869901) (lf 3473695))) (node (node (node (lf 24740957921293) (lf 6198817656675055681552) (lf 24740957921293) (lf 24740957921293)) (node (lf 34637770743847) (lf 882794047985975322) (lf 34637770743847) (lf 34637770743847)) (node (lf 59928551710733) (lf 7231862351899992031258) (lf 59928551710733) (lf 59928551710733)) (lf 16174882985)) (node (node (lf 117108525703317) (lf 6715398554930970476572) (lf 117108525703317) (lf 117108525703317)) (node (lf 99517816152213) (lf 1056876) (lf 99517816152213) (lf 99517816152213)) (node (lf 48933972369477) (lf 9224317882944665042980) (lf 48933972369477) (lf 48933972369477)) (lf 139104664461525)) (node (node (lf 119859250970779) (lf 7527055302971760164908) (lf 119859250970779) (lf 119859250970779)) (node (lf 67623924949019) (lf 6272586616372495335436) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564368585) (lf 909824988512075826) (lf 14564368585) (lf 14564368585)) (lf 139105067245757)) (node (node (lf 3154452519) (lf 666609719321985036) (lf 3154452519) (lf 3154452519)) (node (lf 516145) (lf 9530343438) (lf 516145) (lf 516145)) (lf 16980353181) (lf 3522881))) (node (node (node (lf 1171471) (lf 8855211853688846254096) (lf 1171471) (lf 1171471)) (node (lf 7010555477762724118670) (lf 945846092506480676) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 990906280989769868) (lf 93468823470106) (lf 990906280989769868) (lf 990906280989769868)) (lf 68177238007884)) (node (node (lf 47282624118807) (lf 9371783744745506291740) (lf 47282624118807) (lf 47282624118807)) (node (lf 31339772796951) (lf 137449758998636) (lf 31339772796951) (lf 31339772796951)) (node (lf 121510330785989) (lf 9224254833649393369126) (lf 121510330785989) (lf 121510330785989)) (lf 17114521783)) (node (node (lf 103914386137229) (lf 8043618180232095678508) (lf 103914386137229) (lf 103914386137229)) (node (lf 102816351084699) (lf 6567806579146423091212) (lf 102816351084699) (lf 102816351084699)) (node (lf 67626341195803) (lf 9224471022924181962820) (lf 67626341195803) (lf 67626341195803)) (lf 1056895)) (node (node (lf 101716168335525) (lf 1157540562351046668) (lf 101716168335525) (lf 101716168335525)) (node (lf 1515681) (lf 90169885884436) (lf 1515681) (lf 1515681)) (lf 14967038159) (lf 3359067))) (node (node (node (lf 13892837519) (lf 8043492068447412797464) (lf 13892837519) (lf 13892837519)) (node (lf 16174686381) (lf 882798996258062378) (lf 16174686381) (lf 16174686381)) (node (lf 5436465229) (lf 115459056353306) (lf 5436465229) (lf 5436465229)) (lf 139654084542638)) (node (node (lf 48932092846101) (lf 8043555122140730982430) (lf 48932092846101) (lf 48932092846101)) (node (lf 7010591510958326464662) (lf 747672312182259720) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9002984002601856041108) (lf 9002812842170206535722) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2056315)) (node (node (lf 87421577519247) (lf 9298113875234985246772) (lf 87421577519247) (lf 87421577519247)) (node (lf 8389107765) (lf 115458116829196) (lf 8389107765) (lf 8389107765)) (lf 122610245066907) (lf 3490065)) (node (node (lf 102816082665643) (lf 1098966829294845966) (lf 102816082665643) (lf 102816082665643)) (node (lf 125358554284229) (lf 7231925398996240449556) (lf 125358554284229) (lf 125358554284229)) (lf 1827025) (lf 3482023)))) (node (node (node (node (lf 39585103151113) (lf 5756068777307456864272) (lf 39585103151113) (lf 39585103151113)) (node (lf 103915460059301) (lf 882794047717539862) (lf 103915460059301) (lf 103915460059301)) (node (lf 120410416455883) (lf 747680008763654166) (lf 120410416455883) (lf 120410416455883)) (lf 16443547845)) (node (node (lf 7674638256168252850316) (lf 7895918118056491204636) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 29140480991253) (lf 107762944933956) (lf 29140480991253) (lf 29140480991253)) (node (lf 50033618231379) (lf 97867541135396) (lf 50033618231379) (lf 50033618231379)) (lf 68727329169461)) (node (node (lf 31887850700827) (lf 8043699237328807100446) (lf 31887850700827) (lf 31887850700827)) (node (lf 33539064487979) (lf 6051198665889813790732) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120901719) (lf 1125993373519151146) (lf 8120901719) (lf 8120901719)) (lf 9298289549712696230074)) (node (node (lf 29140078370853) (lf 666607520298729480) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341871) (lf 7453232281387094294542) (lf 8523341871) (lf 8523341871)) (lf 6241820701) (lf 3457321))) (node (node (node (lf 24191134990349) (lf 8043492064049366286352) (lf 24191134990349) (lf 24191134990349)) (node (lf 11142112670088899641358) (lf 17248239642) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 59928551661581) (lf 738675008532152346) (lf 59928551661581) (lf 59928551661581)) (lf 131956697792680)) (node (node (lf 116558702772373) (lf 8043564128240474112028) (lf 116558702772373) (lf 116558702772373)) (node (lf 134702591025317) (lf 17248977012) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327135158341) (lf 93469628776486) (lf 64327135158341) (lf 64327135158341)) (lf 9298276040563618513076)) (node (node (lf 51129237069845) (lf 7379508371979579588652) (lf 51129237069845) (lf 51129237069845)) (node (lf 94905178124558541550600218) (lf 6125057699778824273932) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564270233) (lf 1098976173398786098) (lf 14564270233) (lf 14564270233)) (lf 1153060609606779068)) (node (node (lf 100617059377319) (lf 1157515273583230988) (lf 100617059377319) (lf 100617059377319)) (node (lf 1056817) (lf 945833994321805326) (lf 1056817) (lf 1056817)) (lf 8523604059) (lf 3424585))) (node (node (node (lf 43433863667727) (lf 8043618164838932889616) (lf 43433863667727) (lf 43433863667727)) (node (lf 3288719377) (lf 1157518573862993958) (lf 3288719377) (lf 3288719377)) (node (lf 44535523139599) (lf 7231925402294775332890) (lf 44535523139599) (lf 44535523139599)) (lf 17114734827)) (node (node (lf 12282175639) (lf 8043744272225569259548) (lf 12282175639) (lf 12282175639)) (node (lf 101717107957927) (lf 9002641686692668473352) (lf 101717107957927) (lf 101717107957927)) (node (lf 117112149942421) (lf 134151559610406) (lf 117112149942421) (lf 117112149942421)) (lf 139654621479094)) (node (node (lf 8117414157133615939724) (lf 8855337969871575646252) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 7010609527555859234970) (lf 9224137725765430362124) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 67626072629275) (lf 137452510462026) (lf 67626072629275) (lf 67626072629275)) (lf 2105599)) (node (node (lf 97318121808009) (lf 725160913396727822) (lf 97318121808009) (lf 97318121808009)) (node (lf 2105505) (lf 6567788569145960087572) (lf 2105505) (lf 2105505)) (lf 14966972575) (lf 3408225))) (node (node (node (lf 1187857) (lf 7527046284777389129752) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 17248370730) (lf 1466419) (lf 1466419)) (node (lf 5436448841) (lf 9002956948562189631514) (lf 5436448841) (lf 5436448841)) (lf 1974481)) (node (node (lf 84122774184073) (lf 7822230222052832739358) (lf 84122774184073) (lf 84122774184073)) (node (lf 3825639465) (lf 97865662087176) (lf 3825639465) (lf 3825639465)) (node (lf 48934106587159) (lf 882798992701292586) (lf 48934106587159) (lf 48934106587159)) (lf 69827243499579)) (node (node (lf 122606218076303) (lf 8043681238323460374586) (lf 122606218076303) (lf 122606218076303)) (node (lf 12685107373) (lf 7748542315054057996300) (lf 12685107373) (lf 12685107373)) (lf 138003407855819) (lf 3473689)) (node (node (lf 128655344107691) (lf 738678859507204116) (lf 128655344107691) (lf 128655344107691)) (node (lf 12101460473106039078920) (lf 107762072190996) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 1810641) (lf 3424633))))))
set_option maxRecDepth 524288 in
private def p35996 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x151421443df87be0f2c6c2868f0b020d5c14b82f11d6528c63b1875f0c0e17e41ec83cb05ee145c36f46018c9217e46ba87630ec218041e983cb1d8e36147418a3f14c228c45368a6f15621a341b18a730b16361a558c7630ebe0f641e586db0db203ac17b4a3f8ec61d8430085f91b26390c2c58ac7152628fc55f8ab11b0f0cdc2ae898b1b0e2632763c75f0eca1924338867304a208cc22e87631aee1a5c36d82f113de28fc75e8a229d870f741ec8ec31d8b000c0f44d778ec61d7c30385f90d2235dc36d4ec38eca1d8c30586070c8618f430d800308253b062c0842a90c7157c20e485b90b6218c02f883c90bb20fc02f885c9d7f016c02e88fa9d7b05940334ebb831e02a418280fc9d731aac35b86169d6f09d404f4eb5820a0302759c1370966176c0c44111804e0442758c49b04fa0282757c38f0e7d38562448e149d5b12442d3860e8cfb1d7433e4eab833203740c44ea98932027a0b0c19702c13a9e34884b29d4b0dec3994e4d8c363932751c5f30bee115a730c5310bae122c30741758be239840ba4ea1831e0dc408d81469cbf180c2f983a71cbd3a7e29080cb01f13a760c980390b42052a74dc2a105522fe274cc68909c212c23bac3090a5a17c43ba80f89d2f14d40874e95860e074a749c449009d3a46054859f1cb13a3e17b86910db127364d4808113993a363fc87778fce1dda745c26b090e0232744c58108513a1e10180529d0b13bc1fb4e838d0a3a0630c86169b2f182c2fc8472931f18846cb47358b46398c39a892d901a1e363f3878c92331a1430b48e78d16185a46bc61f0c2d22a648c88e711ae04744544919925a246408c898e9cff1884118479b87de116a3b6c76d0f3524b608d8117125939f619c81f29cf3063c73c4e7b8a4a063c18480a91cf303f43bd81469cef0a241b14e758c460fe2739c62307ed39c60c885a3014e398a3cfc7f70f3d39660c88e589cdf0f0407d87b10efb20043be4e6d8f620f02705c7650ebe182c70586769cd7064407e80911cd31df440087728f4f204c3d34e6781c21b7a6fdcdfb0291399640287818fce1e02071c0e31b95398e1bd814a9cc31e443ee47758efa20043f047698ed21dd272fc0010311397634784b08f23204c3c84e5b805203646e54e5981fa1dec0a54e578c4206c272ac2c70c4202f4729c027036139463b2876307ba0f640f4863c9c9f13bc6fb4e4d881a0fd23bcc76d0ef135d63248d748f0f18743b2876303b218f23bdc78710161dea3fac7690fe91f0640186c78fee1f02360c6c70c261b02725c0a509f539260f381ae9013202c40447838eda1e0a723c0071b95391634b82969c870f4c1e58d9306c5390634a835b052d38fe1ad812e9c7b03c400f4e3b8552069271cc559094538de3af85dd0c1d38d62cd85bb1c5d38ce13981a703d138c61e086e70ece1ec270fc4911c3d38be6fd814a9c1717e43af8e0a9c5b186c1fc4e1d8eae165437f87478be238743a34e2b8be236c470ecdef0fb920460cb85ab1c391dbe3b788111b6138a60cb838107460f82703c3ab1c0d383e70785889c4f188c0d84e258c3a06c2711c69505253886136822c9c3f0fbc2094e1d8ba2183a70dc53709e9384624585d11c2e3844307841f0a6e0fe24e4c9c513920f8270cc5f90bf60f82229c3ef0b5a114a70bc5a50b4e0fe270ac41f08e51ebe3d783c09c27089c0d94e11891611ca707c4ad095e1a4c2c64df18e8e37c41e04e0d862e1b7a705c4730c8e19ca704ce0505ed381e3ff8e058d220a52701c68d0db1380619a82869bff147c6fd4dfd8eda1fa23ffc1bf05ed1d9e3b387fe9bf717c43c3880b0fbd37e66ed81449bef18641fc47e5832e16d4025815e8f97202c3e5476b8ed61f942f84df58bea11ca6f9c3c11b6237c63d68def902620426f6ccb70ab632ca6f5c61b07ed37a631181b2937f26fc4de83e09bcf0dfc14a4de58d1a185a6f1c6871b9137860d38ddf870a0b2a6eec62308a1042e0cc810a9bb71e341e0876b0f69280e32282530e9e19e2500ca0114060f8252fca5d14be0f826ecc30f0179375e15e81d70361374e05e8dd30185375618c8dd38a76372a6e8c2b70179281e5028a0707c1373e34a86169b9b066429f81109b9706640884181832a0e9c0c04dc98c9a185a6ddc68d1b75371e32786169b5f0dec6d74dc58c92185a6e1c64f0855370634a8db88f53204c3d44dbf8c8e10aa6dec64906b208026ddc6231b73191430b4db78e9a1b826dac74d0c8a19c26d9c42d08351d2e3ab85c90e9536c63ab874a9b5f1d642d183c102961ebc6d6c80b0f0d36ae3ae867d07821fd43fb87b29b53137c2584da78d1e12ca6d2c2210099368e6d18b1f05762d2a6d1c2b9056e2cba6d0c6210c2d367e34886169b3b0aec6cdc69105251f4640987d08fe31fc43e4c8130f91366634882969b2f0b1c0d94d858d1e36126c9c1b50eca1d843af83dd079619146c986950e320d64338867300f2095a6cac23903e9364e32281b50ec61d843af868d0e2e361436c854509fa12945584d9182ca04926c7c6930c2d363622483f89b1712fc2514d898276048a6c3c69d050936163b1875f07b20f2c36c86db0a2a0bda6c1c13b0169360615082849aff137c0614d7d8866106a6bdc217086e35e609d80449aef1b6417885169aeb1d943af824b0ce535ce24182690cf9) (ReplayFast.packedGroup 6 0x6cc50783d90a2e1fdc34786db056e0b544d44a2380f23942507c007001213f41ec49a9944626a476c8a0e9b2f365c33b4f9f83d601e43b2876307ba0f2c70582571f3b070431e4f9b8d1a36e2747c64d1ed50f663b1875f07b20f2c74786de9ef3263408b88e480f318443b2875f0ce619c47bc860b0bf201e27ccc11911e53e5e22e84189f2b156c2514f938ece1f7a7c8c4bf07d53e3e0a680529f1b10b40294f8b8a8a1c0a7c1c55d09493de61ef86110eca1d7c7c1875f0c221d9433987630ebe184c7bc4903921e240c06688729f13116c2134f878892109a7c2c45b08513e0e7bb86729f0308840d74dfb831e0de401e8dfa9eff05c43b685f09efb0aa40d14f7b8ab2106a7bcc1c30db501e603c84729eef1d943af83dd0796095c23786709eeb0cd40fa4f73838e06827b8c20303413dbe18e87189edb20243ee4f6b86ba08027b4c41f0b0d3d9e1ab82009ecb156425243bb83261f843ef87690efa023c1dd80fc82b7056c0af838701813d8e2d2858c9ebf0804213807b1ebd3d4e34a8f529ec30e2c1164f5f875e061a7aec0310632044a7adc6930b0612c27acc1af1eaf080c0f94f5585aa3c2a793c43307da106c25a8f269ea70adc14a4f518c3a185a7a7c5831e213d3622e86789e970e1413683e093af1c8438c85a91e5127564eb89d507c129165228a4307c13d2634386bb0e3d3d1e25f86a697d312fc5f44f45886e10cc5a74f439e1606c27a0c53b021d3cfe31181b3052a080c7634f3d83ca0afc72b4f3b8272011279cc4b51e6f15142514f35892a2afa799c4c91e593cc610980429e5f10b41fc4f2d88660fb2795c7210e2e0e0c3a04f2987121d02793c54509613c9616a82829e4715146d94f2188be1f7278fc54509623c7625a83ec9e37136c2584f198c3e13741fc4f178d263c563228ee28aeb15a42ba860e9e2713742574f118d2612ca787c09300993a460a68e15026202fc061834b06aa06547484f0d8c8a3bfa785c29905053c261ad8e149e0f0c741434f058c8a235a781cbff063a3852780c131032e05543074eff8d0e3a0277ec55b08393bee0058c269df310346f54ef7896a128a38ec3090f591c6e38e86150e353bd60e581a09de712d42504ef180d203640c44eef8f320f02776c6951dc53bae15081a49dd310b425a83f89dcf186c6f583f50a5e16b43074ee5841e3aaa771c61b0c2d3b8618e8d949dbf151420d4edd841e069276dc23903e13b6607880d49daf1fd433e4ecd86963b3276ac2bf03ae395a769c7e10d8e1002768c2a305053b3e24a80a09d9b0d541f04ecb8a820302764c2c303653b1e18e81f29d8b1ff440487309d87113c1fc4ebb875a062275bc29905093ace2198eb189820fb2757c49f08353aae0f981a5063a364a754c38d0e813a9614f82829d4308cc0f84e9f8102010a74bc2a105053a4618a83e09d170ccc14348d78d0e235a73dc29f0349398e1998e43850a07cc14c8203036538d63228da09c6712fc2504e2f8ed6206a32bc7230cf6195a3d1c23f0f461eca70fc213086e197270ec69506b60a526d0c6871b4138560a681349c0f10dc20c4dfd8cf215146fcc45d0839378614c81a49b5f156c2524d9385320a526c3c14d018536160c78e2e9aef063c6fc4d75831e38d2518c3991c391dd60c887748e6b063c39a4813861a381a405c5271d2120062cf8e7a8fff063c6d747f79b0a28c23f7c5271d75044618c81108fdb064474f47eb8eb23a923f3c18f1cc51ee618687fe8dcf1d6c3734149831e05220a3c18f028d05160c781448297063c0a547498eae1d223a2c7570e89022e0c9808a8dcb1d6c372409183260242046c193011903f60c880fc81f3064407c40fb832203ea398c7590e611cce3ac87328f4b1ee43d2478f8f721e3a3edc7e70fb51f0e3f387c28f331f9c3cc47e98fee1fa23d1c7f70f451f8e40087e28fa720043e947cd90021f323dfc8010f7d1f6640587d88f8f202c3e347ab90161eaa312c8130c491f5e40987d68c4b1fac31247e98fde18923f1c7ed0c4917c63f485f08fc31f8c2f847df8fc217c23eec7df0be11ed63ee85f087831ed41e047b38f660f020b8c18d02e105ce0c68172811f064c0474d738bb63aaa563c5d11c291d863b08eae957f066c75b4ab183363aa2549c1991d2d29fe0c98e8a94e7166c7504a6f8a6e387a536c3131c65114e248845294c30c4c6f040a38336028a04ec19b013902860cd80a082bb065c0ae409f8336027a0adc19702b5057e0cb815e831306540c44185832a0612529c75d1ae5044e0cc8112821b0664086410f8332043a3a0c7610e81060e0ca8182830f06540c3473f8ec21cfa39ec7610e791cee3b0873a8fcb066c75847b787161f923d8c3df14fd07460e883c10f621e76400879c8f5b0f042f88dfd0f6d0cf61e0833d0f521eb24f7c7ad078127361e087b90f6d019604080648c030b5414343df9aea1d7c3b286490ce6094430586710bf211cc30083df1aee28c43b189cd0c261b6c07586d8939b182c3af87650c9219c42fc867304a211cc52981ff1aea18041ef89ef1aee28c43b1863b0c7a0fec0e38a6103ce08844d489cd003929861ee83d91d89294e6ba875f0eca192433982510c1619c42fc84730c020f7c6bb8a931d062afc518831d03ee298430982851b020a640d98a5294c3185c30e8ec2947f)) (q (ReplayFast.packedGroup 6 0x411c36d8db7062e42fc85d871706a242f486046b38d66185a860c5cf062e14cc0e2800b048e185c28b83670d66129c7e7861d05a542fe322874d05de1a4485d8351208e1b6c35890bd038a091c1b386031e5142f617786910e9a1b6c322862f0c2d42ee1778d98a08f0d148238389052142e613682308b5716ac0ae4fbb8b563eea85bc343052942d61a08294a16708340d050b1862a02e429d8112a15f192433a50ad8b56057a855c51d0b8617c2854c64f084d429e0259002a14b09d405144e98a7613c2271c4e309d20da2851c20f03e5428632482510401427e2148489085542766b9853501ba0f14087509b8b4e115a84cc4370835425e05a811b05093f661ab82b7051e0a5430a86131ece07fc0d8826d0756087c7ec5095896a030a849c3571fb942467608581211f18542594243849a090c1b3508d852a0c2c14b508b88921092844c29f034a0a14843c203063a07fa842c64b1e553f961d181b31fca395a7e3c4890d263ab43498f111f8e12c2841c4d11bd5420626084a2a0ff135428684aca0fb0d4417682969ed719341288f6aa0f71834301845120c941e61ae812e90f3085c0d04845908a004c43c5077849619d283ac3d107b608a48335073832e06541e883c91fa141c630686031dc6116a834d069155941be0cd819504a211bc03e506d863a04ba835c72509920aa435350698b0228ea833c19b032e0132832c19b032e013a831c29f0509418637486bea0bf1a3c30b505d8d1e3b8a82dc19b032a065c03e841f009d41660a381710f221e1282bc3d707a20f6c1e489d50982271282ac77d1cd9414e2e683a102e541461bd8730a09f18643748640a09b080c0d2504b872a0f02824c4b505320312823c695068a1c62812c48f204908be15b8e2482c304bc2d58160845708ac1e7822ea08b09ac243867c9cd30c2429680fb1cd2023a821c42f08621f7a820c5e1031103a634b80e9052e06060c083a7030e144c82040e98d2e0eb4074818720831754259503f8aba128a81ec5ab0b1540ee112822706cd40e63258de4a06f191c2378426a06b12d405f503383b200143f2809d093218fa818c1d9000a06bc3f282250c7e1264050502f844207fa816c5a90e7d40ae10d821f03b218740fb81c5074606c4185836688b3187422c500584424012188c31106cd40a630e8e0aa04f188448c500583fa07fc7669004a04b09c4039809ea04712fc1f650218442116a80fc64f07630ec41d48200a03b193c1d583a30401406e38d87210d0e1d0280cc6230c9e3ffc0d981af03fe0df48045017870607fa80ac64f2023404421350138c1e175c739852f06d140463118e7508520fd429b85d10b4a122c1b44fe98b9e3fa2802c2211f023fec80281b2a01f1c943534f6d9eda1cc2803c1ff03fa06bc0d98fff06fa401a802c37d2009403632481fca0170d7409a50098c9e3f740fe9007874a40161378366a00716d40b050018b6205827ffc1b3062606ba7fec1e303613fee1108f81062606ca00ec08100393fe62d683689fef0b0c7bb4ff5835e0e140d8445983b206ba22ac4590bfe11527f9c55908393fc62e885d709653fbe100837f03f93fb632481fe9fd7192433c4fe98a621d7a7f3c64d04963daa1a4c34903fd3f961868fda9fc708047ed81fc81d30eb40748fe18bb606227efc64904963f7c7e583a7001606227e5c6491f953f7e2ef85e10cf13f7632781fe9fb709cc1bf83669fb30c341b34fd789920faa7eac1d90c813f4e0ca819706ae04ba6e8c197033237427e8c361025d3f3e0cb8199017d3f3634b84ae9f97092c1004fc98bb6060a7e3c52f1f8b175c1b44fc38e9a1b627e0c69505293efe21984189f7b0e9c2ea812d03093eee1c5815c9f7309c40fe4fb78c9610a27dac5151f671a3c2574fb181b6043a7d7c38d0e7d3eb62a0831b02253eae2a085350dbd3ea62a0810e9f4718c430b46298c52198c30b4f9d8e7e191477f87409eef055c05e4f4b821e044c72684f709f6145434785a509651dee3bd80f88d5b1ab41c486170c8a1cfa780c4090c813b9e2bf84289d9b07f41d281fe9d5b169c2d684b09d23014c02782750141398606180bf062a372a714c6470896109a03cc0791e95384603c8e90902301e4773476580f23c022bac0790ae91d8e03c8ecc8ebf01e4756460f80f239821f0c0791c210f7e03c8810879701e4714436980f2183a1b3c07907c10b461b383c306d10b3e16883cd059d01e61e58fa30c2a0f7c3b2875f0ce63ddc3b180791f3928fe2168a3e9f4f3de44954fa5823223527d1c3cb00f225be323861692db25b44b786f912d53e862248e4c9f3f080c0fe4f99842607c279fc5cd07421d1a728c6931b91382e3468dc891b7236c48f81171301365e2c1813094473e644584a0f911e23dc08d88f09353130c4bb47f78c9a0d740ff47b18b46052a3c3c1490cab29fc3b4878a8c1703cc3d64607861214b4373867d0fea200a2fcc69705290f760f986550e050f6619c81f487970f2c3d843d385b60a0a1e5c3cb04063a847cf8001000e0f641e587650ebe19cc30a81eb07a60f7411480790eca1d8c30586070c7a18ec0d384131e7e1fda1ecc1eb07a60f741e5878704510f2e03c83cb07b21d943b1863d0382382a1e5c1eb07b20f741e582570eca1d7c6cb43d980f21d8c3af86070bf2002400380011446) (q (ReplayFast.packedGroup 6 0x18c619886d507ce0cec31846d5832a24440cb83a1073622a4368897887cf065c19888cf032a24441e8860306ea0dec4ba83e71ef118c60cc8887032e233c0cd885f03160f042f2863912fd17963c087770a56201a1dac6990d5e3de42d187308677066c42f826704d624c431a8988866302240cd81950316065c7c98331022e0dc441f833b0bca17bc290852b0a5a249448d8929076a1b3c45486310daa2734133826b11d618dc49346d5832a0c1431c88ea8c6320743a443b5832a065c1c98399120a1b44454433b832a0cc408b819b107e0dc47c9808907ae062c0cb83d1067623ac0088267060a0ed44548631124e1d7424386d50726241436889290df239ac04880a5014e1dcc48087670f3a1b9474a8699033a0b4a37cc30504ce00440ca819707a20f6c01a80370276283c07e82310efe06743cf8e948dab0c14133801107821be43bb872c8c63066c0ca883f03161994333892100fa23ec23e8ebf072a26547d343b59f260c140cd8195022e20fc133801106e2062c3ab83990df227341e0813b103a1ddc04885e70e910cee0ca8331022e066c41f8f930112062c0cb83d10c0618c419d83b505f60c2418089051252240431a8927090e1b4445486d3124a17143a4881b0ed642ec1f3c6b10e810cee19881170c6206547c9819706760edc1ca8393073223ec48288a90cce249c450866d21760f9c48d86d51f4522861e886030e7e203e2ab87408f53193438f43e78336065441f866f12420f9c3bf86bb8fea41121f3c19b032a20fc242818b100e1de485586d712490cee19881170c62066c0ca883f0112062c0cb83d10c060cec12f826b11f6249c33186370cd2199c48d89211152406c24285c90e7e1d2485d8e2e86770cc408b86310336065441f83711f26062c73683c10efa1ddc403891b067618e4494433b8662045c0ca83e712023e4c0cd883f031618c41b88e6d0efa0f043bb8807123618dc493878d13de1ea44e687cf101e0f44301833b0e821a6435d89230b3e20d21f3c18b0662045c31883711cda1df47c980a707ce03f241ac0a91d3a0fa4267433b86620dc408b8089032a065c1e883db217624ac3f587310d3a194c34c8901141e29840d3827f045207ac19d4807802612143eac0fd0e5b04ec0484631832a1d743ad89270c6a24a21f3c1950662045c1e8860307ce1d647ce892a87cf0cc40ca81171f26066c41f80131236029c14c8371011218240c581970c1a180c1e0878d1d3a236c396892307ce0fbc55184510c62192c30b8eff0d2613c2396c197033212d4393c0c514191be6008826720aa03f2198c19706622394359c60307a23e722abc7091d050cc60ca819711420e5c7c983730662238c184852d0eb2065c0cd8835011206540c586e70ff6201c6f789cd04be09ac45f88e10cce1d14454454b8d220a5c36b8ea686631c8c7c983310e3602240cb819b106a0654450854b1362004c00888d90c7222b22a5c001000627e40b28a2a8a0f00cc00889b0866306540cb88a11f2602240cc86d10d9e231c16ec0ed01921d345154089832a065c1e8860303321bdc39f86f905ba1b2436886cf01da0224198833706723e4c2a581171ef2237c46380cf0a0d152e0ca819901da180c1e886f70e7e24ac4828925019a141e5138a1d14361c9414886490d6628a2198c195033203b430183d10dee1cfc488898d130e25e40678a270e4a1ba451440898dee180c1e8873f032a062c0cc854b0aba155c19886fb0e561d6404481190e4e240c48785210fbe1f4c28340898eb206540cc80ed0336062c0cb8895105e231446680c905f60e6c2908507144e1f543e8872d0f0627bc3da808901f50cc60ca8197116d0b7637c860307a21bdc39f8195032e0b7419888b7823a046c37e88a68663066c0cb87a706621c9c08c882f090e11f4468866511910cc619886fa9007066c0ca883b04d6244a3d3c195032e245408c88d28e5706540cb8fa48e4f066c0ca883b090e11f4489866512151bee0ca8197033221ac08c88728663155c2a5818b12d90ca653f813b01f10b7637b86f90c060f4439f8195032e1bec19b832906621c9c16e88e3022e24a216ecf930336062c0cb875b061214b437387fb1006201c3d387f5139a1cac4b690bf022e172c2e38169106a237446f82dd04be19bc36b88b6a17f066c0ca883f208a097c493866711f51cae0cd81950e56045c41f904508fa249c33289208e57066c0cb8835208a11f4470866511b91c9e19c860307a21bdc39f8195032e42ec47287270e562b5454290bd8c923a0a85dc1170b4624aa7c9c195032e066443b811710dd25b63ad83090a5a3e4c37346fb833606540c581970332244442f898d119e221c4c587590b460c2429686e7100620143fa9045131219944c185cb08fa1daa37cc60307a21bdc39f819b032a062c0cb819911521d5c37d86f91222217c4c688cf110e17342d190bb04d6099c12f8989126225b431a86370cd2262c4bf89830a5a004c242805b0fc20eec3b4813b011542ee0cb88cf0c060f4437b873f131a168c1bd8195122217341d08757031637cc0ca89110b9a0664443819b10be1d5c0c58305061224c44c586351312121c31c867d12fe1fe4295876a9f4f023c3b487b28df706540cb86ff0df63e9a37cc195032e1be47d2cfa5122d411e177869105261a4417786450e9a) (ReplayFast.packedGroup 6 0x46c414813f1146121c3ae818b07a2180c0a190450ff21dac2cc8595114e227439f87410e123ae20a1c197032a066443385210a5a227c36788a48283065c09e808d023604740ca83d10c0605041b9836d114e224c3a086b90d590506046813d023a046c0ca81970b7e22a42de889b0cde22441ca819910ce16ec44f86cf114a0c240cd8829027e228c243826b031636aa09fc13d011a046c08e8195032e04fc2df85bd1152199444d413f827a023408e811b028204fc0ca81970d66229c1b985990eb2066c414819910ce02240c5876b0be21f7c40687a10f061efc3988143112e004c20183e302d6229431a803313621d3438d416b8d3206540cc819710ce182430183090d3603f4725889c82871a640a08195032e1acc453819b1052066443383d707a218cc31b88a5111a0c2434e801104ce3a5444980fd033a02941694141832a06640cb88670a5614b444b8633114904fe0468195027a047408d81970d66229c1b98759033620a40cc88670112062c2f3847d090a226c44b86650cd218cc4548891114a0e6412f83091be1023609e8089033606540c5819707a2180c37d8141112a20ec17d81430f4e0c2404685e7090e11f4489890b0cca19a47ce88a911f21cac1cf825f06f637c2046c13d0df6050c3d3852d06120bec0ca8197028222542cd819b107602240c5808d115216fc3b585f110361de43c1813f0e920edc40381d3120e004431b88e8811b0bec09e86fb02861e9c2968195032e050444a859b031605b42f887830ef21dac4028309033620ec0b5890b0652199c35988f90dca1cac12f805d0d36201c046890d05ba241a194c19502820bec09e86fb02861e9c2968197112a166c0c5816d0ed61fe448988030cf9074e3c187790fa905b60a08195027a16f4485816b8cca04fe0a08803032a244c09e86fb02861e9c2968309032e22542cd819b1076022435990450e561fe43f9837b0eee1e34404813f0fd61a6434d869d0ca2194c48688fd1212074c507414385f606540a0813d032e05b40a1816b0b7616fc48786cf11510bee0ca81410112065c1e886030eae1d644cd88a9101e245a0a1c195028204f437d85270a56243448382dd0c66200c0ca891302da066c41d863911d20044048877702850b760ca819b1076065c44a860d0c0600d401c879b121105b60ca819b1076121c24289130c66241a0b5c13d032a065c0a088950b36066c41d86fb03161dac3ee85f1101a1e846d687cb0ef21e0c0b589130c6a18cc474890704ce0c14403416b827a06540cb8141112a166c0cd883b0df602241e8860d0c0619ec135816b0d321d0439587eb0ca2194c4848a0f02da24340e988fd060239c440380350f36241a0e9c195032e22541bd819b10760f5c1e881d3006a1ec404880a500220b4c0d388e883a70f44306860307b608c422d861d034e0fbc31f416d832a066c41d8197112a0f441ed80a90d3e1f9c47e8035046206740d388e900220c140e9416b832a066c41d8197112a0f443019051122e1d0435786b1121a23f41808375100e20d20a0c19b032e04f408c882f02da2344243826b032a05ac45481410b8202240b7c7491dae20620b6c195032e05ac45487570282066c09e8119105e170437d808903321acc3a4872b0e36205c40d881d0b322b5c3b3816d0f4e18d43198507115505b60cd8197105e062c184852d0dca1dac397847d139a232412f8669117105ae0cd8197027a04644178089032a05ac46886670cca22e403e80590e9a27e20b5c197027a046437d8089032a06640b587a70da21b3c16e88c482d7066c0cb8119105e121c135875d0b821bec0c5852d02d6065c1e886030b32235439f8709032e0f4430185990b2a23544658eb90e8105ae3b581438ff219f20a0c19b032e04f408c882f0df602240ca83b7074205ac0b3839d073622a445c88c50cce1b4446887a7090e39a400888ab037e06f43a68a70827b06540cb8331122204f44c4814107420e74454866712d505060cb8331119e0654488813d13121acc7bc837b0b46066444382fb131614b418483b50336217c044818b028222a42e68749103620743b589cd08fa097c4c1866912d505060cd885f032a24440c586670cca25ac4c1825f0b9611f43d6413f9d8a1b9209ec1990662221c17d898b0a5a0c241da8197119e066c42f81951222062c1e8860307b609ac243816f1ef21cfc3a08687028604fc1ba8379027a05044ba89571cd61ae40088931034e37241144143832a24440cb83a10aae22a209fc16d090e09ac3d683c1027e050c3bb878114fe059407c416d84d605b20b7c26b0a5a0c241bd833b02db05bc0b6816907821ddc3c0832886770dec2d1848704d614b418487ad0be205ac0b3877914fe04ec3ba42fb876a0cc40cc8887032e233c0cd885f032a2444044818b07a2180c1f3833b060a0bec180893112f225d431a86d1131222a424385cd0bca1d0431c8f7912fe168c2958f3e8bcb06644438197119e0654488818b0d321ad435889851ef2167c2938f6c876b0cc40ca89110112065c1e886030eae1d644cd88a9101e3de219dc3310daa0f9c19d8199110e065c467819b10be0654488808903160f4430183db07821ebc73687770f021794404879d12fe18c449880110fde26141da87411ef218cc2d187eb03a626240ce84870ca602444ab80350461)))) (q (q (ReplayFast.packedGroup 6 0x64e2d08192975b03c45d646b98d721c6280dc38d0e313fae09280cf050d376e6ed8e9c9fcb0cdc6864fd58c3235727e2c61919593f0e30c8d0a9f6310fc7d7c2171d3d3ea626483ec9f4f0e9c0c24f4d8e9a3d327d2c2a305092e8e5d1861f17353e8e2fa81889f3b083c49340af831e06440574f938ece0ed26b7c6191add2f4630c8bd09ef30c748504f6d842607ca7afc20d03493d7610b81a49e97186c67e4b6f8c362dba79fc43f042e01120e8c25d03a13c4e21f83ec9e03085c71d4ee7871607fa76bc43f07d13b3e2608ece965f0a7c5974bf385420a7c5f94ecf897e2fca762c2a311a13a562168f1c9d0b083c673450f8dde143a738c585085539be14f81a29cd71844734c46f2142094421587150cf1392e1d483629c630a7c76e41e383c60af40d54e2f8e4a3d1a714c6f1203a0bda70cc33503e5143e28786b09bf70a8c0594df18e4a25da6e4d097094536de26083ea97870d640ff4bc1897e3e525dec4c309452eb615484c901652e5e25f84c118112e4629784f2970f184c85a4ad7809a01442da815c946308740ff4a2b86ce38643048516945317447b14a27829a02fa50ed04d1309286e2788fce936317fc2d68e9093370ea433c49958936190a4c5c6130c220d3414b83ab040126261a0838503fd261e21584270b9e169c2c54985809a3b3c0294983870a08a24bfc3150a6a372a4bcc139024525d61be8e44921f0e1c1c2890f079e0e1c1c280a1009924ae29784fa922f07740e2483b85de07121efc38506fa3f72148c917052212d441d8bb307be2eda47cc49508a1229e392870287bf10cc30983de9077184c25a84af0962173c308856713da23e2148c291122e2ee441d89ed0532184436a88a6922f245c495883a92db0eac03c49538e9a275a495c7f3176924a604c8050924f0ccc0f9492582ae088c02649238dde1bc46e549218a8a129248dc4331155245e5dc84bf17692456302891388a23a42487c053092a0132446c3a306cd20fe222888c8f8f1f1c41f490d8856427c7e2490b8be617d427d49098bfe181427d47178e9a1c5a0c1c5d50305241e187810e90e3033c066887091fb12bc47e84b2910b04344424905875e0622481c199032e02f2480c2710141234e4698b91053e2eb247ec5a509f523ee0e382d5038923e628588b706d123ae285836891d31b8c35248e58cfe124432148e38b521cea470c12f0b19237e1258fee91bb17dc2c648db849641340fe48d98e861b6a46ac203063a3f72469c2a105522e1a468c3330509233645f84f091931d3441a48c785de0a4a462c53b017922fe2d285ad085122e607780c0916f119c22284268a1b143425748b586b217e236ac57f0daa3f1c21543118d660d2418886b085230a4445a883b096a2ecc5db84330c260f7c5da48b5916a20ea450c8a1050522d625a84bf0f8e2ef45e184331156361c5cb48ab8ab6106a41dcbb31e5a2eda27cc357052913de27c85fd09ed0f2e06182931c0a0b8c1e548078e861c121efcedf09610a463098291100e2eac1ef883b115522b616d8e9691572e645dd88a9976e2e9c451c33521450f7e403861307be20ee41d8bb487bf201c5dc8b9905222eac15088a70c26184425a84c911460f7c6e184271c5211145da857306d2142c25743df88ce2ed45c584af0962030c28583de914f2eec8078bb6914b0ccc6c048a38332065c06289de91430b5436e489f89fa0b5437186dc90771d3441d489d85b60a1a44bc1ff1d9a0d8a44ac2a111270cd414248358c26184441a84288693088c1a4489188ba08cc33c488d88960da2433c58b011120be19b828485230a444178b98907f2e342648bc0907715fc36a883588964212417c613174e3b945db480f976e20361078e3a900f1fcc25f8bb890071f9c21347f38c221fae251854508521f9e21683ec8fab12fc79b842a8f8f12fc2608b90852327b430887b90c261f5430887b90c2608047ee8291049e088c3e347d585260d341a087c785c60d9a3dcc21d048a07f21bacf371b85064e0c9837485bb064416e43a183220e8208ec19102391ec629d8f4a8f4f16846fd47a18b7e28c23cfc19112d91e7623c90aa8eef18847f24775a06240ca3b9c64f1ebd1d863ad87748e6b0dec39a47318d123c4a397c61b1e010ed629683b48e5b168c828472b8c3e3a1238ec64920ed1c2620490828df70c3c7d846f98c3a3f5236ac64b1dcd1ace3468db68d631a347e146ad84963faa34ec357026d04460cc81108d370eac3dc46538c9e10a2328c38b214d0ece1d9904086370c6c7d446318b663eba2f3c64f0401179629f8f5c8b9b188c1fa45998b6e1d822cac54509fa12ca2c8c38d0b1f16bc39f43498c9a0d222abc341048514862c885f30b1d141e34882f10525110629486e687cf09b412b43b784c219f21dac3090dcd0dce37f8372874314b41848e6e8737094403e4375890200e43ee87c708810dce1cc874886771d3439043318cde1c6a194c19b032e215401c88b485f711bc6df42dd8a5a1c720e9c0c920b105b6009895282d71864374863a82871864374863c8283193446b413f8e4a197209ec20303fd02260ca81970266022451d411d861214b4718408d814a051a044c19b032a065c044813d011a047408d8829027e228c13584870282050c454839902dd050e0a08197027a023408e819b032a) (ReplayFast.packedGroup 6 0x1a2425841c18dd21a140e181c10db6199c0a1518b83b238928c4c04f091e01b4748518781e202ca8c2c61b1f35460e297890c8e2f191438b517b8b4a14bc2e783689d9745ec1fb46c39d961b0a8c0c361074e04c28bfc31d0e0545f67f484470c1e10aa8bdc3f91fd212c28bcc33719893fe61fb83f50a5e3fe28bbc44907e9429e25f90a6a2eb15746c848e78c32239a8b9c6911ea145c61068edaa2df079c117516d8c3a3e6a8acc61d200945561638e56835b191c0d68245897e1faa0d6d155048a0b6c19083d3113a0a6419a819d1f8a185c0d6915908de45b4738868718f545b648c8d6a835b08e476d81bd0406071c0d6516984063b6a8b3c077026d4556122916922aa12fc8b3916b88de200a8b4ce6b048a067419083e31f8a45748b4906f04a211bc80390af1b8642a4249856f204145a61229167818e06d41e982991c4a45960f3800ca2c705344c2515f85b6457a122c1b504891b5632586d48eeb18743ba47358eb21cd2830c61920c1447630c911c91bf192446f48c78d1e231a5e1c64d17853fbe23d83b6916f191c45b4245a2c63fbc122800f22ca031c0065165864230e42378e71220632ba7f7d163048a003c7f75129863a04da462c14d118a361a7f7c4150642031c61c8c972252003423782512142370c85490af1fde07f409682770462012403e5163848a191c16d91630396068c150916122a9454e8ae8e8322a5458e0e58287063a179c11981bca2c3072c16d889d1dea07b40de5153896a2e5c6c38b7a848b091432391138fd612fc865ce8319bd091619082452226325c44e83350c8e32bc34690caa227191c4569153115a0b6c889915522bf0f4c11c81bd033e3b6a8aace831a15444e4569158848b09147358fc5223232b275ac163025d09164569155018e0034190864f115a457488990eb07a6227425a8299063a179c12782451d062aec60480c31d6a053c1b3515d9d0631ea8adc14d025d45667418bb8a2af0c5416551558c9e454e00091519d062c32865cc39192e227418e8335219632ba45cc0d511720a0a8a7c5851c2945360028b06a29709141b3514984e60e3411651478496179a8a2cba71f3a2eda3f9c1390fe5450e2a28d90a1c3092c8705141850a3f2e18e8fcaa27f191c741413d863a04f40d248b9853222e289bc6191bc544d63258efe9fd718748684a3f8c3a3712450c61d12dd0c867f58a3f0d1a0c84374861911413fae51f83210ab63fac7ca8333097e246c68590831c1543ce11990e0a1d3372c2fe815e91433e5425a90e9053222846d74a3f8642156c5e090f3226a3e5425a8a3f1a1a0ccc7f54a3f8c3228fa89ac3210ab62f0485e90f2914313f445050f39ad60cdc7f54a3f866e44da190ca3f06421a34879861d1faa227c65350f3947e0c848798ca71c16398c68251339c163412879ca3f064243cc682911b9f3a356a879ce0b147d227e25f82a10d4a128444f82829c531ba435848358c961faa3f9c29901850c863258eff06410cb62368dbe864340e419084bf0fe50c8619690390e9a420c7e283211f3a3f0a190cfc50c3a192c004824b21d6237c0fe867306421a042a2883504610cb681c861d0e9a1a3471484bf065a39ae25f90ea9c53031c13f8cdf22360b6c7358bb901ae13f43588e290d650cb6063911b065a323c8608c96865b192c6c0831d1e6e1c82190c4bf1772059455e8ab90c9612948998501063a0cb419090e103fe08cc10180611d7a06940d0847d04ce0a6c8794a3fa26a28fc6af513d83ce389251fc6471d0635ac25f913d1ad612fc32383ed147e3faa89ec33321d6343289dc337050d44e625f903ea26f1a1475b90e8a26b0cdc2ae8feaa26736445dc5131800a2c32830c68520c144be32690d0a083192c8204e718c9639c2896c52f0db944ae0d881b303ae40ea894cc970c9e329a893c18d03220342380c7570eb21c02892c5591af9448e2378bbaa243191c48c511f88de442288ec6850dd21af288dcd0b1862430466f51198d0a371288bc6911b8d44562ae8d5ea2271304875c3ed085a43ac2515111857206ca887c279014144362ac9080a2170cdc44e51098856151484051078c963682882c5890111440e19a889c910b0294063800f01e222127f5cfeb0949440621a841aa1ff1f4428450fd866a3652433c3c90c060f441b1886699cb156c67250fb854620ba87cc3391b29363e3228d8e91ab235414250f78532068a06bc16501ad43d62ae90f09edf1c8c7b750f3897612dc3d650f1866e364246cc2d511b13b2610f8ec8a1df0d8c04450ed8d0a43a2875c5450ca543a637486c2a19f05547485005a19e4012873c4bf1e25439611081b2a1c71a1437486d8a1c3193410050df8abe106a86ec4c9201d436e37481b30b231b0c2c886be884b20fc1b4856f0849373e3258dcea1b306c47fa82cca1af0a8c80750d58c9a3682802c6492009434e2d9845aa1a34014867c22120cd433622e842d2151432e2c2833aa19318746544fc58c3a3f12863c2a31959431610187f6a1870df416650c1866622723e0c6e70f82100285fc5f708a142ee15490b58992360a855c20f03e1047605986a70d4a1d6408e50a789922fc284bc7bf0f11421630c8d308f9f052c3c787cea10718646b350778c32358a82ac3c7045141461018ea0a0831614214503382720312818c2a11acd)) (q (ReplayFast.packedGroup 6 0x66c0ca8197105a017c4144851832a065c01d805b0072223a418c8310072226a418c19b032e214401e8830a0431a4481050698bf606540cb860314d522f68f8861d033606540cb83d107b63e6c7b981310a8a08b4027842d083622f4119820303e22a0245ed1f1117a076430e883b20b73e6c47050218d1e1a348104a6b8b0e04c24d5c9ab01e22842515c1d9038922f645e800714d623843228a2b20b62682515c3d707920bdc1e883db1fa228ac3594a6ba0f629741018195032e29ac8348f7294d71914535507b944241ec7b98645220a29ae34a8a6aa20b28ec53d90c1151d41ee53d8203032a065c834cec7025d416e3498a6a917b29ec4f682031db6299244dc195032e22f402c889a9ee717ec1e8860307923dca810c5fb07a2180c1e483610b0e02224d0c5fb07a2180c1e489a09fa306540cb83d10792365c7e84f7386ca16340444a6ba3e20f441ed8617045a188c83d48e18bf606540cb83d10c060f241b088e1011126be2fd8195032e180c098812f06ba161a4d0c35f22091c5638a8203085a26844d2c19b03320fa41fd8f73006526861f1860d0c0629ac8108a508e2b29ac1f1860d0c0640841e883db0e2a08c2442c4b51d6e031238ac9af110a107c53583e30c1a180c810842d006a080c2fd8195032e1c54004905b03ee04bc83489a123d226940d28299233d41a68f58a648e2b454c38a820320d11c5610191eb022a080c4d091e9134a37842fd919f03ee1c528f4c1a505320a7c8fa5153840647a408a90698c9e29448348e6b07da069414c9152a3d329941258714a3430a6448147158c9e17ec0ca83d10792179c33c871523420d8c8c991a50cea003431591ec935f0f8c306860308a122160ca819714d6022409881f907c618343019021040622144d091e9135e069414c82a923eb240c4ce4885832a065c098808923d647a444251ed87a20f2441d8362910b02241e883c9110a0d8c3488a6514a20bbc6f08292910b02241eb83d106b20b2c48188848e2f1a3438b48858c12180c1f184fb07ae0f441658a6514a22aec506800b1d3613244428a20a3d73bd452851e987a20f2478688e706c526e64e089c3137226ec1998d9095070b1c4814827802e209a535c6a907a20f6c1164a01825e162a354d1f10d520f8c83d91eb040610b43048195032e0f4430183c9140229ac541808923d2365c1af91ad1b4213ea8f4c0890c1217ec0ca83d10c1a0f248f44a8387c641ec10183d1079216042bf836515061a5c2fc81a90c2d2a0e1f1907b0afe16042a28a83150a29d45198a89066e229c8138a8695072a0c4938e1914952a0e51a8e7d153129ae216820323e20f8c83d91eb0d5228040cb81991ba2240c05f91ed035212a430b4a0187c647dc8fa8a83140229ac76d89f294033ac41eb83d107b60f244ef8edb14012a0e1eb83d107b60f245418eb1140d47de1f1907b03360654237807d046607c453d51f58c12065c3018199120602fc16384f08d5347c41f1907b23d647d400286090c1a104c0ec861d0362185c30483d7032e0f4430181990df21aa42788691017e0b328fad1f107c641ec8f591f38c3a417a8f5c6090bf606541e8860d0792108432591eaa3e30f441ed8228a3df151418e8088a3db18242fd819507a218341e480890eca0d7a8f5c08923d31d941b251e78206139c05f51e589ca13ac1b451e3821203028f0c3a906c9477e2d684f4a3b7075c15591db0361477630d8640a3ab18748ea51db8c260a4a8ecc43507d9466e34b83a72335475e8e6810ea3ab38947ed81b292eb0bbc4ba88c6a3a71cf43a085690b5e46b226cc73d205a136439f51d187060d928e7c315232d473629a853b095d338e29d8ce2a39709e40514e498c3a39228e4c52f0b5e0da26f9c5c90eae09ac6f951c7868a3f0288ad1c718ea44546ac51c7a38a35942af8c76a38b156c2ac8c7ca387105c2cb91c18fba1f642b251bf84e219da8dec4170ac946460009190a377188c0d740478716011c8dd85ff02bd46ee0238abea373000c0c445b78b6e1d028c8c49b232146de11081faa36b086c8d9c1df035d3d861398f60a3630a248d680bb02692f0e1c3900089b313640e140e3861e038a446c30b111925b61858bc312da36f25c3c61113122e1a8d7c2e3055a0a4a8a5c61909c243b26f6c0bd018216c40af4d538d160a52071c53501c5354614c91869a9b186c202863e99cb16942e9836883b7091c0ed81c499c702e40874c738c9a1c82635c24f2295310e6218c6b0ab615746a84c6b9aa6157c6a64c4398e631b42ac8c6a987732c46218c3d0ab230ea658cded0abe15746584c53925646b2626cc4d19d6313c2af8ce2989b314c2ae85591899314e6728c52a35b1a5c2585183917e460a8d5c5a7083e16328d4c64f03f9469e15582e3232d46967da851505e2141c00190b101d946868d08520a3471a4417786e09dcf1a544a98fc099ab3b9c0974be997d2334466a84c317c12fa68d18be917c9468e26484c119d1467e2fc8fc1233e46862c585a72151467e2fc8fc10a414676097919b875a0a5a8ccc21f056207fc30881b2a31f07548c7519586da46528cbc697052505762d8815ca31f086c8c78611035d465617f89ee8f4b1e9440e51938d2237128c8c27d013d463e10d824103f91dde34582b905261ddc14a518d8d1212bc30f8eca8387) (q (ReplayFast.packedGroup 6 0x40d487548859196065c0cc88850945232e8408a0c9107081c3d189af152e193c14282991106240c509488385460a7c568902714ad21f63d188cb153621f4219906513b121d60cc819b104a065443a80590496220a465c7a31536230621a887d9346106a3d1c7a3151d21ae1e883db1cfd1e8e1e483d106c6081c2fd86030112163485483c907a20d8c2fd8603011216342f38a3b108208cc22e8ebd0f460cdc83789f88f47210444e906f04962792103c60907ae065c1e8860307b60f241b0887d151e1e8c16684fb20e623c44e18207151228cc5038a87066e276a103c197033241c41038a49142e04ec465886b01562302103d071040e25544fd4207832e081c50c89db8276132446549c3832e2a8453b8a3714160a8c838813b118123c64788973a0ca2712478d07310fa182430187a309f60f441eb82cd151e0f241b0897320ca23c44ed49738336065c4fd89b51432281483a805491e327744b989c08f470f441e48361032a065c0978a8f10820f441e48361011215141eb83db11e241c4394d1a10509081e4208089113a15143818e7d1b221d6439482070e0a21040c581f51c020e7c16b87a292e70cd44aac4c9054625ca43ec3d107920d840ca8197025e0f441e483610336065c43e89551386013c4e049c3a0e2066c0cb89c3009e27724e1c0890a8a0a1438182990e4641824aaca8b126e270a43ec3d107920d84044854510fa2a6453a8a35067236245048e7d15060834527487d8112151442083d707a20f6c1e4887d11e32a2451983371b2222744f3800914bd21f6838887d146e00d41e883db045a23c4523487da0e22554551887d20eb080c73e4955a0e202242a2803507a20f6c11688f1124e083452c8d89131e2852478c43f0426255243ec841032a066454f8213050e23c4064887ca0e30ccc19a8a4aa0b7092c8064eef8c3e2462773c20d03e124de49b90649b733b7c0984a218c42444250fc197033240d24f5c4c31e6d22ce01d88b29347151481049378e2a419a45dc195032e04ba423c5812041210e1fd8e72908303ac51048379e6e04c2415c3590c9a239c773482181d628dc4f58d91143d108e34a8359052d0de61ac8e4481eb002453280f5151e03ac510864d20523a0c52888ad157503d61ac90a081d703d40758fd3147606540cc82f1234a1a440768297155a13f41ac8f83158508f625a8fcc8233192477140f581ea22ec45e9067139503d600389370846022418e80f513c62b544f340f5800624dc45d88bd0846031c1eb819b032a062c0cb83d107b60f240cc800b04ae07a46dc899714be268c52681cb0102211c4158821106e210c420859b06f204642e0825b047a41640b880f51ddd36e649b842301120c745288ad5841a07ca49bc8bb084602240ca819707a20f24098835f1ee6238630e8dc09177108c0448195032e0f441e488bb02620d9434a864b11c210a248ec623045a06ba470cf5120ea41c245dc423011206540cb83d1079204c41af4423800e03ac47080eb00162b54283800313da1a44304860d0846104c42dc6471dc5108e1ed83c904ae216c34884230c3622ec1fa442390b61a4448e84230c2e18241eb83d10c063a0c30e84f11f9e0b4a48ec3d107b6272c45d822d105922ee210907090b7065c3068e9120ce47c421081a91b3d20b60cd8195032e20b442d891d126e00dc45d491d80b2017448e4ad581d617ec0ca81970c062b542c48e3f0b0d2b5607588e1832a4692354c6a9152a270c2a2910081d703ac54746a9a0ce1aa483242b99d2622f483340eb857206540cc80eb0a2a03b2075cdb90572183456a86090006104c0758fb50d1e238447e8e830dd205ac32f86d891c31a3c13f83d707a2138448182cb0c3a185c323827f1b8a23826dcc2b904fe0f5c0cb83d103321a4c82d80bf09c2240c165861d1b71416e15c8fb515aa18243018f0d09f53f4645e805495ab0ae430d8ad520b612a46e284a91dc609fc2fd8fd1230a191c7b1505b857209fc1e883c90112416c7e8835ea0b7022413f83d10572186c1e490211ca20d8a810c195032e04c256acfb50571286e0cb819909be02fa4d0c31d114d248615088fe9093212470590391341230e25285451e0e022215cc8c3155a06540cb81990572286c07684fd15aa24840984ad584fe44d44244a1b8572286c50688c305aa1a64141829f1f8a448215ccaad154e2b5416a82b895ab06540cb819901da13f46d784a51476151409842b994362834461869905060a7c5288fc522320ae250dc8c31506294448182990016000c53289a711ff072c0d148c3955a06540cb8199118602fc48184b50532128427e8f2501d9230e50688c311fe27260ca8197025e258e18e8284918728ec55688c311ff0a8c55d48c384fe0f441eb82cd0c06182427a88c309862aea461c195032e230c47f81170509219e3048603143521262fd8866802f005c05942b9917a06bc82d8f9b032a17ec30181971ee604c42c3812f0c1a22f40cd804d213615141e8873f2042374430481b305720a2442484a707f22b544e488bd15022b3456789d1153a084c392843f12c527261eb83d107b60f2484c89b513b63ccc4e44ad59596285456a89d9153e226e21a8fa890a31b6c32f863a909323f436e863907e920c65668a111f522a72416c19b032a20c4428882d007a20e402f8848905b) (ReplayFast.packedGroup 6 0x3d610380c92082210432990a901ea15142bf845d032627cc4f08321105627a20c9c841023e0f241e883d707b6291484089fb226a219a075c207019241044208937137603ac32990a901ea151422e811f136503ae478904101d60f5c1e883db07923edc2a2857f032626e44ea908110e9064e4dd89c1108205944c9841501d60f5c1e883db079215142bf8265137204846c889d50d2a0c741928fc1052e0a6416a8edd0346069406b80d1060a07b427f8501101601840c983ec84cb26ec4e0884102ca03ac2a289b91b221a5418e8fc1052e0a6416a81a3034a03440f6801100c1047e6c88ebd063a43ca064c11f0192220c103816704ca03241eb819b032a065c1e883db079222f402a89b506be275482b883686bf065c10381951b2d0996064820702ce22f4445819b032e015410383d7032a0f441ed83c91b2e04bc433831d131e26fc85189d884333c747ad40c98192232c10c40c9919603220b3c195032e365c4d740c9823e081c420819b032a059c07a88bd04ca00dc0788169019603241af8a331482106422e8a47073601f21afc0f5032a065c6cb8e3f06be230c354813086bf00044d6416982d220e201bc197033200dc436426581ea06540cb89fb14222814098812f0a8a0c744474167823e081c0b3835f13f6099450888bd0c1628121afc207023e059c1af84c5117a131c5408acb042607c479880591071131e45e84c7150a182e20c841b08ba151441680890466182618e81f4898f3cb475984b51eb62ab2262c8bd1466290420c845d148e20b41cdc2131d410d7e103811f1f5219341328e83149109960ca819720f1059e0ca819713c241e44f8816713cd00de0cd819910fe00dc4124167883615144fa808904263b1a08fc2070736059c07a87a3023e10d4132835f13be3ea486a89f686bf10d44208195032e059444c813b142a246c50986931e4d047e4208a1113e204ec0b2811f23de0482132c26513c6277c4f88d7b13e909964208195032e05940b488991d3e04ec4ce89a513fd086650f83ec831729840194169833606540cb8169113200dc41e4169833606540cb803d007620a20b3c39b032a065c45e860902ce263c0b48a81150a293421a82171446106a0b4c98f032a065c0b48435220215142ad8a231d32083452b4169832e06645658a551e2641247af4167917a065c0b3816914222b2c09d843f042622c20b4c115032a065c1e883c9086a44042a28a2301120834109835f144229620b3c8bd108206540c581970332265c5408a05150a10d409d8f1311622264020886d098a131c20c8265043205a40b3847d0c15182645e839b0c12180c3d184fb1042182430184fb0336065c5088acd106204ec26488b31065208608a83d1079210d488085450ab602241af91ad14263ea456847a39f9e0e6c25a8f1307da10d4565439ba0ca272a194c31d21c1081e3d1886b065221f41038821111624dc420819b032a27744e8855f1b2226cc431845d073523c681b89b2840f21f4435820711e23f4c83289c091e321f444183289117066c0cb8fd11381220e49b89ba90fb17ec30188211106163419482071116290452584350836156443e8a42911720844418207065206542fd86030b1a21040cc88cb11e221f486f8ad30ab6222a478c2070652208444185fb0c0616344658acf11e22b248d684b51e262b2a478c841032a06642ae888b894a247c065888a919710d421f8aca9183157c6c84883840e21ac41090691fa62a04194843510fa15144358821040e3f4c5409101065121f678e91ac904321ac10388211fa629ea410d037104217ec301886b1466194c441858a904321ac3d1884107a20f24410836513ce450c044482190821e8c32985451b2227b2194c86b0f46081c53b8fd320ca271419486530a8a3f4c43e4329946e2a8c2fd819b032a180c54e858d0abe0224410841d0836048c22e803d00fa07dc194487da0de2082435c86b10fa25ca447c19b032a07d4119841d08ba01f241cc19b032a065c479888f007220e202fc05f03e921f643587a303e6084c54f486b90d621f455381eb11823dca442caad1107211c51d487d840e1e8c435864703e60834109917314b121d64da8dd1137921ae3d182070336065c43588751eae015243ac6910c8e07cc4ec820f1ea226f2435c1eb0336065c45e8f7300aa27444d1841b086627623d1c207063a1ca472282ef032a065c18e812f0bf6180c044858d0f46191c21347a3908206540cb831d040e1ca409787a310d621d46e8887d0bf2180c2fd80890b1a419414c854508ba11bc4418a331382279c0b28121034a00dc0314883910626ec8b889e091070ce47af89dc90fb293452d8339145921ae1038dd10bf6180c0448195032e1ca4097858d0bf20a647ee8203034a29423d1c5fb0c060c740448195032e081c394812f0b1a17e43d18fdd07ae066c0cb83d1232606a4169804f10d521d652e8a2f067229c23d1d065063a02240ca8197025e17ec301858d15860c74044854510820f5c1e883db0792191c213846f14760ce450389c113ce04ec090c16502411ca604485fb032a065c3018a00840f06540cb87a320da2a6c10387a310fa220c4238a950e52210454a889d14d200244f8906515962744002843f135621d2441c2070f462a6c81085451106221446590811411232e4d781970332))))) (q (q (q (ReplayFast.packedGroup 6 0x2234684821716b1223e6558b450426325a446c20f041a2de207dc0cb01f5222e3478511096522161be83a502cd1a7e14284a30d3e1c0a441c4d102d10cc67388e8f0b0a0d74198487f884e065c214487d8c8e21de224836690eb134429f91cd0c260fda3b1c4dd0ec51b1625386c490e32ffc6028bc517f20c845e5486f90220fda436c4d5095d21ae246816890d32f6c1098b1e90cf24b40a3486385522c8a42cd0a719fa130c5f548579d9e340242acc0f053e34e2429cd27086a34da426c3c10f1a051a3c1c783042e083462c47839676083c59b47818b7a11dc8e1477f863a04d21dec31d0e3d0b261e783d505910c06050830100e201cc476430191ea01bc49c416d84c2412a07ec519032203f405380a91292251449f894b0b7614e43ae87df129a1d9c184844081fb1464302878101fa003c0b6896710ae1d7405080a3006a36142e385c311ee01c44b2416d801e146430281910b760c046ba85f1006a1e3c0518a7302da2132180c0ef0eba25644b4811b0a72031409a89fc81fb14640c8877f0b7603f42f8875d077a256408d8e7881fb1e3c3c18a7301fa0c0449e477f8a3217d40c88957129225744b383010eba39e407e8115022e1dfc3c18a0f0ed21e740c3896500ae01c442a884f84d6023a3c0c51903221d6c184884f01fa1e043be88050fbe16ec220895c909f1d6c37184fd0a3217d4302800f109e00d46c28d750b8e170c47b885712ca01c4050484f8322003c0518853109e215c2cd85bb10b21d6c3ee8dad10c6029c49f80131095218e3b080c70196051c08a8185141d21664b0801310b1215e4ae801310a9213e42b895f090e213a42bc0130906215a429c95b0026214a424c3cf07aa0b32423c3150215210626f8776907f469428a80c9025a3a9a41ec559220120e62ea85db1d4d20de1ab829690670d1c66a433b8d1a191419d4831880a0fd2416c5d707ea122440f4829895e28a425942b98c360fd422682b8904b0f341898dec90473bcc05f4777904612ba2b6c8b70ada05a201bc0370eed208e01b8eca904300dc635481f806e3fe2408c03723c9202e01b91c88f4f00dc8c147a3806e24323b1c03723191d7e01b896c8e6300dc6724729806e45ea393c03711191c5601b917c8dab00dc8ea46a9806e44aa212c0370849183e01b86d48c1b00dc41f4311806e0c42271c03709c5155e01b85568c1700dc7ec4603806e40ea121c037048517ee01b8fe88aeb00dc8154501806e3f1a263c0371fc5131601b900887c300dc7ed43db806e401a1ebc03720250f4601b901886d300dc80a4367806e404203cc03700f10ae601b881084cb00dc2ba41ed806e1d8a0cdc0370ebd066601b860e832f00dc1f04195806e38da0b4c03706d1059e01b8366819b00dc347842b213e12cc23688ea81930bc46cc40ab80924292044c09f157e3ee201dc68f1b8900de0448195032e04c42a280890192066c0ca8197019a2a3c7e98a7b006e3a4c4e5812f063a07cc1098ab4806f131455388410076140427f80ab1332022408a819b032e066413288bd083a10b402a8477139600dc3d38039104500ee26280ab09fa022408a80c90336065c0cc8aad110a286c5538a0d083610b40668a8f1fa63f3445e84b500aa02c401d89ca819b032426282b902d2283427e81ed1f662ab42618abb0c3e033405580890bf6065c301819907a20a64056829f10de29442c381b302ce22f21e8c9c901110ae62628169141a02ac27e80c91bf6128c55d8731155907b60b48a0d0156032425a8dfb09462aec26e8aac82d303240cb819914362ab477b80be819b022408a81970332221425184b5017e12d4262884101120454442827f015603241eb819507a2066450684c31576187c0668283019e21c443b82c91232108473a40cd8112045444284c315761a14064861f096a02ac0cb8199053202b414f86c510de29442c281b30c6239d2055c4c5011204544208197033203340b48fd3151e07b444282830532128c25a80ab0e4d07b6262884102d202247e98a8f019a2a9c0f68a0d1da22aec6d980c90c3e0fe478c84b509462ab20b4c0c90336065c15c84c514f6210406583d107b6272c0b4822d0112211c0ca8ab5042607cc47b831d0b0a1ca20b4c841098a032c45e8aa71b6605a2262c089022a13142528884898b13140448195032e12946cb8aac80bf017c20e44c58bf6066c0cb860d098a2a9c239841b085a131c45e8055139610dc55a44c7958602244208fd311762a3c18e8705113a1d0c3568a64898b13140648a1b098e210450680f10002269a263c08911760c744208aa70012299444780d505b629ec7e98a8e898b17ec301858720420222103c2991bd102260448645040e03241e4c6911dc50d7e4558ee91f2902261af820707a20f24262808923260d92262c20706be17ec30181930b190d7e30d80c8840f032430d8206864b1a3c4b7426588362a9a103c5fb07a2180c1e488490d1e09946e38e0b040d0996424868f0c2e191c7cd8f72840f163487741ed8192286c4d741938c8e367a064c0c915361c54306860320ce116a07ac69709c20aec362403d841a3a7a01dc039007a208a01bc19b032e066401b88690076207a064c0c9153503ae21b8e9e819321041e883db01d600d407a81930192059411681688193081c06490411475064e064903713d9) (ReplayFast.packedGroup 6 0x251c1c788af02ea14642fa818f070624f41b583c300ae00bc01c8085010e250403d814714e6045408b894911de061406387610b8617144a189510e1646aa03dc7890f1a36b43be83c10fba1fb41ca85c311de24d403d8942805f14fc43d8011125e05d40a5878b0ed229fc31b894a805b0e3c1c68389115e063c1c1893d06d60f3c1e1802d10f6074c2fa85190a7a14c40ba894d128e1d6c184802f001e028c050803502961e243c6877d0fda23bc0378935072a05b41e0894b04ba18dc497402f86121d6c73c8e59022a045c01a810b11de028c0378185005e24d4063892f072a09741d0431b822e046c47785d51291074e1e781d30146000455843078fae158a0e9c025006205a42dc8389071a00b443d838f115e0e0c49e83cd06d60f3c1e180a1000e002403480531c1223bc537893b022e0e5c05381d2830f0e5c0b9402d879a0f3c0168dcd000e0282018c38f071a0e244578383127a0f341b583cf0bfa16cc39c85af0b5225044a4811b01f61e243c58dad0efa1da40188187005a0c1a0c3c8af128a21ec0c380530145061e007802f0fde24ba018c8af1282061c49e8949023625140c78055109600e42408031018a21ec58e8b31136e149c3ee854f0aa62cac59486471d1100c601883078186044a018c00f00620244133892e830f029405381130bca003c016892f109600e42408267012103ee0a4814700720294053884b005a044a056c06d071a0e2407980cf12860e0c49e8397071e22bc08b818f06d61e4c3cc8dad103605240a388cb01f624fc0ba81690b6616bc4a08945007202b442541758a6e14fc05340fb86d601b41c68383071224f41c788af022e1e4c6d68149006a1db407980cf12861d6c0c783cf0a5217c4242847f1096250404f85b308de115a036c38d071203cc0678943070624f41cb838f115e045c1e785930bd6167c2cd8945129217443948169128e14ec29b887b127e032c18481710f2a1df407d800f0026212c03680a081e70e341c18389127a0e5c1c788af022e03cc2d08941092a124c244884b1296250c02d81730d761e5a079c475071a0e0c1c4893d071e22bc08b875b031e0f341b58723028a03cc3c987911b5a1ed40a385290a3e14b4052893f128e21ec2488a93030e2502079c4750bfe24f41cb81170eb6063c0b980f31b5a1f74294851f127e251c0cc84991286016c42540f3927a0e5c08b817108ea051425a875b06d6051c052808310f614b40798191100a1a9c3724145927a045c3ad818f06d6251429287dd0be236b43b68147014a020c05340cf871a0e0c1c4893d072e0e3c45781170eb6063c1b583cf028a251c06781750f0a36b46f7879102e6015c02d884b0142003c18389450a4a20043ee887b08f200b449f4307871a0e0c1c4893d072e1ca4405818d9292176418d8950819f0e241c68145128e0e3c457859f019e14bc4a2417587120e340a28947070624f41cb838f115e045c3ad818f079a0dac0a380a5031a251405385251526020c06380ad02ea212a0c6c389071a05144a38383127a0e5c1c788af022e1d6c1e6836b0b5e1ca4297880b129217644a8818d0a5a21ec54980c70a260c1a0c6c38d07060e2449e86ff072e0e3c457811706d60f3c4408748828b0e341c18389127a0e5c1c788af022e1d6c0c783cd06d60f3c28f81450f261e443b68dad0a1205243ce87b5006a24fc23e847710962504051818d0b661e6a284c3cf06d60f341c4838d071e22bc1c1893d022e0e5c0a287950fa6147c2cf8945019e14ec43d80cb0a11033e1c68389071e22bc2cd89490b26033c0b441458a3e1d6c0c7817302e2015c02d80c70196212c43d809f014200d4007802d127e11e420087bd0d8e36b43f081450b3e02947a089449103063c40a881b1b5a1e643b5814902e611f401a80571101033e1c68383071224f41cb838f115e045c1b583cf0b9e174c4a389510e96205440d8dad0f3205cc0b8805700b6031c06780cb109624ec43d809f120e00d40528144919716e42ee88138ba225444a4831b8dfe1d22183c1710f2636b43c8875b031e41640a480a509e60c1c3da85290a5a24fc43d83ef02262504016803910950c1e23c8477127e0fbc4a04187818e0e341c18389127a0e5c0b887931b5a1db43c8860508ea17fc1c788af031e0dac2d090590292029401c884b09361264247894b127e250c3ae879d0f6a251c294894d0d5e145427a410b822e046c47789490baa061a056c36b0f2636b40a480350eda1e441c68389015a12d405380a5079a0f3c0858113005a24fc29183070be21d748c8894a860f0e341c4847508fe25040c6c5b31df2116a085c6050a8214fc29a80a3129a24fc4a3802b0eb624bc3ce8307128627bc812825d1269020e49e8397022e0f341b583cf02e205cc0638057021e042c18d8a930c0a146429f894d128e24fc067893b0106212c015809f125e00d418381490f121d9c37340838eb624f41cb8117031a0dac02c8485126a1f746d6814901061eb41838813125d230e23f87dd1b5a052401a80391103027c42540a7814e21ec0548944814f02b40538880917b016412f808e82eb063423e805b0b9605d245dc3a7031100a60148dcc916703641d948b18b5a12440b440ab892a02aa44cc5c308c906460c8852d0ed5213e39485a5094e124c2138586890f121c427488f911e)) (q (ReplayFast.packedGroup 6 0x24fc018894b090600bc02d80710b5205a404f887b010e00ac4a88945101614e44a3894d0b8a1e7a015c389071a00b4017805b006201c42d48169013e21ec28c802b127e252c241838f115e063c1c1893d06d60f3c1e1808712a20e6407e86f50a661cec4a386f70b8a1d1a07ec951073224fc4a58483031e253431d83090c2236ac339826b109601cc050807b001e200204fc519071a0e2449f894b09060e3c457818f070624f429a8947010e2544047c3990b8a38aa038c02b071a0e244a4808f071a0e24016893f0062252c241802f00b60e3c4578383127a0f341b583cf02d216cc2d78941128a0f94291807112a219bc49a83b70ff21e343e18a7308060294053800f0225023e1c68383071224f41c788af1292046c015845d005a24fc018894b0906016c0c7836b079e0f0c2fe8519011e251404f85410a6a18ec4a38619093e16ec39d87b50dee0c1a04fc9450a3224f44578949023624fc4a58483031e21ec05380fd14e6251c3c58dad0a661fd43ee894d208a0edc2e088011096003c180408f871a0e24016893f0062252c241802f071e22bc1c1836b079e0f0c405809e80570e341c4802d127e00c44a58483005e016c1c788af070624f41b583cf0786250c0478949005616bc4058169013f251c29d80fd10f5023e2d481690b52021c33886110c8a18ec37a873a810f16a4385816b0e7500ae4a285230906063c08d85bd0ed617c43fc878f14a641145398149125e212c05380350056472a018c05b071a0e24016893f071e22bc0c78383127a0f34018894d0a52021c4a8865f0cce199449a894308f2027c0478947019625242de81450be223bc3c78a73014a029c067c0dd1525032e2d4870b1d061cea047c4790b861f7c3da87bf0f92100444c800f00ae017404740ad9a960cd467c409f871a0e24016893f010e25440178031129a016c2d7880b02d2251c29d887b061216bc1c7838d071222bc0c78383127a0dac32f86670cca3ae449a89430e760e543ce8707139a185c12e862b125d023e3f2884a80e311fc0c7811b0dfe1e042df88c3128617c402b878f0eda061c0a488ef007201c44254087871a0e24016893f00622534294802f071e22bc0c78383127a023c0b485b30b5e16a4043408f8e8600c40178389011e1864876868510161b62047c5fd071a0e0c1c4893d07321d0c4a6873b0dee380c3a28535102e3e4c43d40318c4e0e341c4803112a2023c30b86610c8a250c2e4838d07060e2449e8399005e0e3c45786ef0dd21d2c0b488e3102a16cc4a487d91282046c37f91bc811f0e341c4802f00622544016893f071e22bc0c78383127a1bbc3658169128e16cc2d785a90a3a021e4a08945129211fc3d0405b87120e343ae87570eb6252c4a8894d0063197c36486270c2d00be1c4838d070624f41c788af063617d42dc85f3005a24fc0c7802f109600c4477839700b62074043808f0be211e40a5408f87120e341c1893d071e22bc18d875712a2174c0998a3c810f16e41c68383071224f428e89470b9e063202dc36b079e1e3c3b68149030e00d402b809e806316e40c785d50bc2177c2ed894912a2250c4a386ff0eae0e6423c80ce805f0e241c68383127a0e3c457831b0b7200b449f818f079a0dac242802f006221ec295805b11de17844a887571da5016e2fa85b90be60e5c043805b128606542eb8951128e1d5c0658f7e810f05cc3cb87910ed21ed41df808e80630dac1c7838d071222bc1c1893d063600b449f8031028e02941e6802f090a16e40c7810b11de020c0438797015a1da44a68487011e252c1338635125d042e2dc85d50bc2176c4a48951128e1bfc3ab8399019f14743a34087890a17d42dc85f3031e016c04189430f2206542eb8951128e1d5c28e87b48063121449e88af0bea16e42f9818f0f0a1e3c0858def010e23bc02d8943032a175c4a889470eae14742f8402f927a22bc18d85f50b72003c009887b1b96044c06380a5028e1e146f78791010e23bc1cb8170805b0e3c1c68389115e0e0c49e83cd06d600c4016884b005e05a418d816d028e0524052803500722504067800f02261e6c05340cf86d60e241c68383127a0e3c4578031005a212c0178169063605b40a48039128205d42dc80cf12a217840ca88ef12860e5c0b9847d0f2e1da424388bd1296199c49a40cf86d60e241c68383127a0e3c4578031005a212c0178169063605b40a48039128205d42dc81d30baa1744477894320a6033c3cb894d0ed2121c319894a83a70dac1c4838d070624f41c788af006200b4425802f02d20c6c0b681490072250401a85b912921bfc0e98565082a3a8a0e9c38d07060e2449e839903a505d601a81690b720dcc47785d50bc2176c4a48951128e0e640ba437382d216e41cb805b128606640ca85d1128e25444a481758dfe05d40e9c7db10361d220bac5630aca127c20a8453128905b649e81690b721e146f7810b010e23bc1cb805b0297250c0ca8812810f16e4043410b8f0a1e446f7893d115e0c6c2dc818711de021e2ea85e1129202161b98950805f0e241c6802d109600c41c788af070624f41b583c30bea146429e85310a7e05d44a6894710f60c24042802f1cb200d401c89410812116a042c07b028e1e243be80f90fda031c0c488ee80f70454085402f87120e3429f887b0a7a2534184875b0a62) (q (ReplayFast.packedGroup 6 0x125c49f406d8c0a11d40c78d850be200e43c78941028e124403d893f00ae01b41dd4031915e25142cf8475031e003c041894b0eba1f842f887690f1e121c0188146810701fc4a288af092e124c49f83f3128201541f280391649016e03f83c306d60f3449e88af00e225142cf860508ea063c05280a7021e044c00780831296125c2468493127e0fcc4a1894100aa0f940438039138e016c2f84083814e0f3430280a50226003c08780c707860dac49e8071128a167c23a818f0eba021401c89410922122449f8943010e1ed43f087910fa21b1c04188ef01ba251c1ff84c10a09021e2e185cb128e0374477408584d61d744a2859f0bee11d42ff818f00b602442f887711b5a052408a8117023601ec477894901ba251c70785c308d2250a038c9450b3e181429185270a3624fc43d89470922126424b89411096252c03880fb1d3a045c05280cf11dd01c635d878a805f00ac1c7838d071222bc0c78383127a0f341b5802f1296125c24d8493127e212c4a080710bde14a428e852b129a251c43d86af0da618d43d8893b125e02941c9826705f2376a038c38f071a0e24457802b005e252c24989410b4212344a1849b1096125c49f85f708ea063c1b58071014a3a743c5878f0ed202142f8879d0b9216f44a3895112921c2c32f884e810b0e3c1c68389115e00ac017894b0926250424d884b0072125c49f84750eb60efc4a680910c6a00544974071871e0e341c488af005600bc4a584931282168424d884b0072125c49f860508ea0e0c49e83cd06d60f0c036805b00e21f141f183fe80e30f0c1b58389071a0e0c49e838f115e00ac23a802f1296126c4258493128200e42d083cd0c0a125c49f806d00b612344a185ff031e242427986af129a1d6c2f8879d0b7a251c253894880b71e3c3bc8149011600c602b807a805f00ac3028475071e0e341c488af031e0e0c49e83cd0eba00bc4a4859b006212542488489109624fc4a185bd00b6251c3ce851d0f1e1f7c53987bf014a1004036c00f0026044c43d405b871a0e240178949005600c424489430b7a124449f849510960e3c457859b0eba11d40c7805b129a14a43b587f92089016e1c68383071224f41c788af005e252402d8a73014a00ac0188489128616f424a884b0b361d7430284750bfe063c1e6836b0d5e1b3c27a86cb12a214541cc91d71be638ac07b887a80b70e341c4802f129200ac0188489128616f4248893f071e22bc2cd875d08ea063c1c1893d0f0a36b46f787dd0a522534367808480630e341c18389127a0e3c457802f1292046c2cd802b08ea0dac1e18941006216ec2de85c1128e250c477848f0916212c49f803904d605243c3878b00ae1da46b98091002621ea018c38d071225041c1893d071e22bc01789490236166c3ae802b0c0a11d40c783cd06d6016c4a680f311de01b4018884b007201c40a48dff128d00c61e68389071a0e0c49e838f115e00ac23a86050eba00bc4a480f311de01b401889510236166c2ff818f0932123c49f89430a52105c3b587b50ff21f5c7f78561126a12743368eb909e901c63ae818f007205243c38dad00ae1f7484e852d10f501b62cd818f014a29cc6d687dd0a5214b449f8e5b10f5016e1c68389128200c44a88383127a0e3c457802f1292166c3ae802b0c0a11d42ff818f0d5e1b3c364894700b602945398dad0fba147449f8405096613c202dc6050bfe12cc27a4031871a0e0c1c4893d071e22bc01789490236166c01586050bfe0e6437f85bf006225343578749102a36b43ec8a730ac6029424e84f4806316fc1c68383071224f437f8399071e22bc2cd875d005611d40c783cd06d603cc4778031014a1d2440d876b0322147c43d80cf128d00c62df86ff073201c2017c75d005618142ff838f071a0e244578383127a00bc4a680310dee1cdc3858951073201b44a085a100b6251c25384f109ea029404385c91286122c30d83f4810f0e341c18389127a0e64015838f115e0dac038c7490b4211d40c78815103636b43b58e9d0a52212c24c893e80db11d424a84891096250c13585c902dd00c601585ff0e760e340158031092a17dc2ff838f00da161c26e804d08a901b601884211d7100c61c68389005e00ac2fb85ff071e22bc4a085a100621aac35b806d094e44842c3406d871a0e244a6875d005618142fb84750bfe0e3c457818f070624f41b589470a3e016c4a886dd1232191c335866d0b1a250c49a81150b860e5413080f30be20b74477878f10f6023437d405b8a3e1d740158475071e0e341c488af031e0e0c047893c806300ac2ff873a805f00ac2ff86af0e7600ac30286af0bfe0e341c48383127a1bdc385870f0e1a37944a88ee30c5a0e64278893f093a129c4a3851d0b8a1d2440b87d30a0500b6244894280570e241c6838f115e0e0c49e802b0bc617b42cf859b128a25240168951073200bc4a686af0062252c6d888190fea19f413488e3125e1c3c3178de48063189c7cd88e2805f0e341c18389005a25441c788af0056166c4a4859f128a178c2c9806d11de17540b485370a7621ec184893f127a0e64220876f0ff500b61c68389071e22bc015859b1292167c4a287310a7214ec4a6887b005a252c32f80ca805b0e341c4838f115e166c4a4870b0b3e25142f6860704c224d43368eb911c500ae1c68389005a) (ReplayFast.packedGroup 6 0x5aa372c4df0d2e1dda36bc57702d11b4e2068ef9227a079c05c80328d971a5c37046c98e9a4782363c64906160a244c4882104010de61bc875f116903761ab8f6701ba07fa362c56b09b612b235dc14f068604ba35cc2f305ca059a0a2c145095d0ad615782b502cd1ade2c18f5b1c3a0d6c3228f488d5f2ce45b18b7916b23e745a246ab84fe17b415182a1163d19f67268ef9081a392489e81e7009219b6019866b862a338a0efc1670c06077c0d54667886a408a332c69106ae0bf2330c44f02d21cbc29c802c82df0f34111816e8cab0534026462d83fe1c6c2d98ea884b70d74747813700ea096a315c04507da04e484a40eb842e03aa12dc3af1fc102461cf825b0121189e2fa85fd1ed117162e287571c55181e1d681668023004441388608023005400888888bf7216442b8d188be32fec5fe84bf17ed17be5ec8c1305422fea2f6cb4b165e2d9a2f5cb81041e2d1a2f4c5b30e7d173e2fd85cf089a207a2f2c5f70c0a145a2f1c61d1b1d17860cc83f48b97110c0b443998c963e1c8bb8d8d09160e622e4cf53056e0eec711427b8dd218440b5864104f607a22e0c61b108116fe15991c68b43053405e459b89ae05a22c9c623056e0eec149458b809e3eec02845898d121c443624565878a0f34156836088d311a421345638bb622ea2b0c611084d154e30984ae8a9f160417d45418aee222a29ec113084d14d62d6816880e7123c0394533856e3812292c2b70a0d147e19c88a68a3329840e24513921e0b2a284c2d51455121e6eb84868a0b37740d744cb87460eb4097449b910a0ebc09744878d520b0c0b34483856e462a240c1d705ca071223ec22108b111ee8d3860288eb15646c5446582ce180c231c1e1035d11566828d0718ae342c5e08cf885bf0b7c8ed44538c0a37d2220c08100c50e4e34a839288070b84156828e87ff0df439343c18ba212240b443b184360ec40b343bf8dd21a1487685af0d7d0eee1d181b303620c341f043b78a7244b21d0c64b11ad0e6632584e307de15e4214425787860f3c12b4397887e084c32e439386b20bf614a82fd052d0dce31181b3035e0a640e391871c7a12d4421436b8d1e12c425785670a1605a2180c4df1b521854309842906020fda18dc4d50a190c1e2ed85df21210c061f784b1095a185438a407380e6240217ec30b0bce3f7480e807885d70bac1a6828e85bb3b240d881b304e6059a135c2e505e6180a134cfff10424032133c081086e3cc2130c0810031097e1fa83f70912204211fc131117604d20e9c14d1b0e00140a2419181ce04da0b7c1ff03fa0d4c1a3816e831b0f3c1ea82ca830f10b482041758b0a402a0b9cca90542358a08dc6130b02046c2594171812a013a0b7c24102cd05b62268f8e82b715ac78d414b89c23d6a0a3c15b017d05164bf80be8237184c30885810f4e12c208bc535017d044e0a69188821715fc25840fd8c26184414486b881f7174456383f307f2122c3098473095e159c0cc40f79d4e1e9c8d640f38c8e0336214868f1d5a0332074c83f01d2469206ec295211a01e2067c6951c821d7c27c40cb81b60622054c0a90b3e1dec0a340c586fa0e8c73b40a789320094050409f81ca3aea048cdb10f4a08fa047c31903d102360038922811711ec7f787f108c9021e39e838d202d020e26b808307f1021664188a318b5020e26b807b8c2612c2038c3a307c101b68228e8d090d016e85c8e8f045500c634484e1095d00be13e91be805b10246f5402b80060eca009c38d07120e0c1c783cd06d624f4457818f005611d4302802f128a167c03880131096126c24c848f092a252c49f894312821d741f2802d014a029c0878113010e003c3f086c7080500b61c683890056004c4258499127e00bc4a2849512820f9424d894b0eba123c1b583cd070624f41c788af00e2167c2fb84750bfe063c01685f10fbe1e3c3e6814714e6132c08a8949093a16242c5870f084d00b61c683890056004c425848f1286126449f849b12960e3c457802f128a167c23a818f070624f41b583c30b92170c2e58951128e23bc36786d7129a24ec17e8393088236ac3fe82611b5a24d40a3806f00f5004e017802b07120e341c788af070624f41e6836b0786016c00985e9005a24fc248848b092e25044a1894b00723a742e485c304d61e2c4a889470ed21b3c53f86d7129a015c49d82fd00f60e4c6bb402d87860dac1c78389071a0e0c49e802b005e016c45789450b3e11d4016807b028e1e2c3fa8031129609ac33e403186d60e3c1c68389115e00bc4a2859f070600ac02d83c3127a00b403d81470f121f341e6801300e212342498943128217242de83e512a22524267870b0d32238a016c3c306d60f341c78389071a0e0c49e802b005e016c00985e90bee11d42ff88af031e015c01689430b92170c2de8951128e252438586cf0dae253449d82fd072600c44a584930cce250481b89350072163412f81151aed00c61358daa805b12242468941129600e432a8e9c802722bc03889450b3e17dc23a85ff031e004c062803112961d746c287b50be200e43e4878f1282051c5398115022e01ec4a488ef00ae061406e8e0f082a118c016403180fe22bc4a2859f08ea125c249893f128201541f280391b0a0fcc4e34013915e01c44a2859f0c0a00c4089887b00da1d744cf894b0026)))) (q (q (ReplayFast.packedGroup 6 0x3c348118c408b6f14542db48ef853238123afc8ef18ed108e3af842291df3c3461c8c7911de31a463a843318f60de463082a10fe20f4c60b48ef8dee28f451c8c7b04ba315a476c20f0f8b10cc78e87c491d7083c77a465f8a2a197a387c6191bca138474c870f223916f60e58f7c8117196c2de808a91972e540008aee903f10cc40f475f86b21d7c14a481f87da106c25a85452359179636e85d90016179428b881e91870b1c277873a917f1a44299c5930a6522f634286e91d0609ec8ee830d0d851c4e1078eda85d73b8c38986e911690b7615b82eb05b922d637882d291630f346e948af853223fa1f9c73b07e64182335d13d1df219ac0f38e4d081a19f47518827092a00ca44cc2b7077516de7538fcd05e2469435985b6911300140ec8763092d220e3478118910328ac296845890f71a040b347138db61c4c32491e090d3242c7b143bba32e0eec2fc48678c424342431c2bd1ff9102e269836a880f102c20348618852427c8694535891214d22e2c4a7172111de14f8892873f0cd42ac8f6503ea106c382839f08ee171242cc5d30dc10bd617a816690af0f1c1e7836090a30df41b0410da39a04322f0c081007d16de41c8f6280e701cc854436b8d1e0dac2b984b08b1f423c744455388ce16da1f9c3830b1d06662a984df03320fca2b0c4d70bc2137c42886310b161264247856107e9214626884d71d4e1e8c8458199108d17862c0811b1d4e17848454195891606522a9c4df0aa60fe2298c5370a623f3227ac5f30bea13d2427c2a31125020e2b38082909742a40cb86529093191c213842908ce1da2423c61107e9210e3118f80904f16b4441481d8b4e16b4256481b9d4e3f342bb8882830b01f4003919b0309206634b82fc902f1254480463189a21da21c4c6310e7e0e246f44815980e302c3928c089027204c6778fe518ad204e4098801067234ca409cc61066a31f2404c8490f770e1411645038a061eea402cde91ffe430a400c337066634322cdc2770c8514be297859a8ffb06648bb43e18d2e0f8417e47fb82d222fc1b543e18c520d041a683e109891fe60b4861b0ff101ee26b807b0ff3135c761468382ce208434186748feb25e40614407880e05a21ccc61f0731172e22385ca821f241c8e7810e8fe33c747da47ef8d1e21023f6c6911d5510ae2b7842a8fc30adc6cd47dd867245d23edc1af1fea075a3ecc29706fa0a4a3ebc6130c811f4e30e81928ed315cc3b447d18fca19d2354c29f1ebd075e710822d04ee19d2036c06d0cb507560ea81d70c421aa43e6c2c502cd1f2610787c28f8b378439d47c3886619723dfcc31097e30b23dec2bb1aa51ee61fb91df07e91ed60d782031c311ec632388e681fb184434a8e4501fa275a2cac6131fe1035e30980d70b2a3642391c7231e8d08f627e823c8e6302ec800465f8d1e12bc25986191d06438c37484d30cbe1cc4207863a8ecf1a54322871e8eb7474c1c491c6868b0cec38b834523a51cce8c9824b0c261844177883b1b360a5c189834d098d1b9e15990b6877346b472285f9026a46c45e143778236064a12bc2571c410c0e3ac842f20861f743b3880906ee1b9c1dc83030e661a9a1bbc6a50d420ddc39947598eb21d6c35047a58c2607d418e8d9303451e861068ef481bb184c308898b01b91e7e3098f268f3b0c4c442479b84463fb23ccc0491e691e5e1c690b88f2b0c5403c479380420c3c6e54629861a0c4c8cb41bf861a06fa04ec4950139077630a86110016077437886dd0bb2190428bc5310a2d12060ee86110de218f430a84810c521be23c8c2fb206e11bc85082511f7a40343c7c0ab00f91e36309830f062a0a4a3c5cdb3009d1e2630e8caa8f0f0d348d78166824f01f40038fa7024e013a3c2c5e71b861e0618e91428efb184c3088f2a8957134c28584aa8027004c39e477b889240da2dbc46d02d10e3e1c785b68a071f4428147798986461a120c24113091dc62a2833a8edf0554228476d8c4642c442382bd1b9a0fda3b5c3d5079a08c444b4145828a030a3b4c56702d105ae2198f2d07d212d41fd816a8ec31a0431e475d8bae11ca0dfc26f037e07a23abc26d04e22b5a3a5c2950776366a37fc61d00e30adc299822f1b3601c40d944978dd218640a18641092e104a24dc3c7093516a62d487408d87184442845a389ce1b0a2bcc6990dfd096e2c1825a8a4f1a3c36e40a98a4e02a21d8c21f07610c4639b831087971a441e5437b86f6168a2b6c5790ad91d2615e91e28e8f0d3c8ce46278c4e0f021d6c5810601032e1d680ca877f18641df410b8d26042a3a2c34123311cee30c90ec80e30c3403843c18b4e0f0239cc53711611cde32487b88e5b00247ef47298dd21a1430c86bd071243b20e0c1c10389176636e85d90db50cf60b3860303c246ea12ec20f034206940f981f105fe097415082a7072a0cf2393c5e50e511c6e0ab89848e2b193c7c34711842e3bd2386c4371ef51c2e0008ac6822f14bc08b4707887e3cc237fc5f10986132469246ab8df634c474d8c9e8bdb11bc73843098d5617b44318b4081f30c2407c45c390d208341078b2c88f3170c23c45a38e5a168c43346fb8df60a7c1508c088df7431c5eb426584ca3c4223cc51d08f21bd687f87b48a5b0e9403c43b584e2059a07cc3b50a5a399407c465784263a7a0b5d11d0cae) (q (ReplayFast.packedGroup 6 0x151c61c4551800e1e422a3c5510bda151a4aac5851ce20d6c8b34861984206b467745518a8e1fd42a887f50a8e255c62b45518002264a0f7c5850c96218438b40e58b0a39c432580e503dd151e2a885468f2f3c345dc47219dea2b822eec64b0bba1e5c62b45dd827a45722a3c54712b625522a3c7f518d2151c4ad87f5035a305a2a3c95b12aa151a0f7c69506b625942ee872080cf08e40338163225207ba4b2ce4106b63aec09b4955a08239c4244858512aa08fc2da845a92ab12242f9845a8a8f1fd44aa854718c125563fa895492b71fd44b28c6906622dac8208cf9041a10b45d78e9f12b51e5e3cb82a112f125964b2800312e62b744468ef492e7083477a864b048a3c3458640678472019a4b2c965132e0cc4001827f0c962be44b98f0d1a15265e3fa89890006264e59c87a115dd262662b897f9cd625e67868c7a92cb000c3fa896512f2039457f87a116c525e659c8aef039621e463c49658fea25540728cef06633a3c19887f681cb1614720835b01ca04da4aacc57072631823cbcf5f1671151e59c854717290cc63cb8330929732841908c1a8feb46142878ca10a1e192c1228fc51f35127e25a849f0fe923be34a907c919313043f5413d854204f46c047bf834a0a64315456d847242ac84145518c3640e22a3c20d0472069447781ee8a1f252c2a3855112ae0e4c3258eff0f7e065c1228d231c160a8446483d30ada143c61347bf8726192c77f849d1a621a347058ee31a9223243f583210ada143c3df45518c963bfc4a5868d1dc6154400086af12ca25544b9c8ff05420914691495592aa2bfa4b2c94b0c963bfc3468ee312ca15462a889679ace342c1078966832f11247c384290c36065c1fa496d9a5e33bc107895e92cb0004357896508de1f5467c8961841e351a357cd671a1623ac5864551848a33e46a3820f0aa1151e3258eff1296151c1c9868d1dc625843578e6b0542351c4b4cf5d16d51abe69186af1a5d258624e8b7b1a62359c6a482171e260c8477a87bf12bb000c58649578c9639a2357d0e712b9151e3258eff12961a34771888f0a8e25944b089571a45151e4478ef5022a259c2a885470d5e3aac5ac49679a163b6c5dc49658c963bfc7768ef512c2000458249619dea09144ac495f99de3b6c5d5455199f23b6c5d74547897e38cc25183ed1f221d642a88547087610fc28e8ab31da525767358b7a92b7000c582495980022c321c1c38303dd255e6a38f9d19f125565858f9d15f1254616d8c26929b0a847ae494b8c1e192c4a58bb5129a39a4683494d92962ed46b0820f00023bd4584494b8c963bfc6b1893f1a0e0e4c69682a107a6252647f8c2d00062c2249fc7131ac11fa64528d2e8f670944806475f841a12de0f981a507070c7414c8fc081eb03d474c87bd070640b210ac20d1d55021604284b70ebe186c49f8949223230e40da8a3d147231ec60b82a1050606940d187e918f20b5c16c8263042a1eca4a4c75f010a1ccc63049478d2e04624a1c68d0c9a3b8a4a0cfcb1b0117963468ee2810b12dc3af8c391282315c4a18085093a31f419a861b1b02380463d82d50d0a1ba42f24085928e0cd40428d8118fe0a142f4829f1799021619a827f0ec63604042494799021a3c2e08bd31c6232124a1cc57187231843488942928b071c41d49439dca31e24a0d185096d0bae177869105d524fe005875e8f070aa48c344b798d21e0c3af8c75036a28f451c8c790866002420c8f2d172a117c23084b7120f12ec3efc7e30fbd1e0e63b878318d1240e17788c712ea391414c8365074a236e41d81c703451e0e3c1875f0e6631d43478c391e4e371432488da8f071e0c49f8907120631d249fcc750d1e3c9c61f47838f061d7c823893f186e31bc62a820f18be3c347758c708f071d7c61c8783127f382c32680090e9a092c35686730b2a19fc23948db98ca420c15088da8f0731d4823868f1e4e1a3c6328f0d190619143a682a11b023a5c0d2831d05aa001400482030f061c640ed838f130915a62b48f1a927b1a24793493b8d123a02486c5591c7212d46d98e2c91e31cdc0b3475f8ebe312a403c31d100d12ae34785fd0bea1634255475f8ebe31d4478893b230a30e48e28c61127a31ec15088ff121924f630d9119120d24ee3af861b23261d7c4788c75230a30e462b91c518f2083c77a890d95de23de6d98e4c8bd3393c27787290bd24472478c75f18ee186c34787ef0ec630e408c8bcb18f631e44068c56810b319c0428c8685d7186c3f791971c8a1f64175475f98d2243463a875f217a23da3afc90d0ebe23c4483893a91e324ec63a88f1217a24fc2ac86911b8a24f42198f2d204613045e891af0e1a24d459e493d8d2237146c5908291e331d447b893d0ab223c249fcc8511ea321a478c69111e224fc755820f21022f3a49fcc591d662f2249ecc5d11da321249dc49d18ea30ec6be8c3e921b31a44868c7692730a840d282030c9224de0ff831d1b0124d639b8b871316059a497c691125b18646e2491f8e4a1f2248cc68f1e4d24363478c751e4e31e2483cc7d18f2315c4518c609207207c63c4901854223ca477c31d11dd23c63de82bb1b3a418417691d08ebf31a43af88f118ea240489b88f791ee31e2480cc7918ae083c3e288f798f623d6219902291e7068c0dc828291e330dc63a8c3f0866) (ReplayFast.packedGroup 6 0xa841bd471980ce03f404285c3086a0fb425a87190396020447f801900820a6407790328e33019c07e8085086a0fb425a8f5b0e322bec32284bf1dfe2bf238cc06701fa021421a83ed096a3d6c12d87bf042e345c1f684b507d20fec25f871905b63abc45c47198e32068c14c80c101fe308238cc1c70006413c61145c392a61fdc6a182030f7e10fc6ad44f38e3213cc59085c31db513ce12d806701fa02143fb820304fe3bd40d28ad905320c240d08619038e413c39d83bf1ca210442794719a2e2019c07e80850e32019c07e808517da2ffc1ae877122011c6638c8bee8f2f38543cb915a8f970d747478e1522b615f41d791b88f2f15f44824767a2b615f475d475b8c8a1d346fe833a84b7019c07e808504b61c663fb835d0c8a1a3474086b78c8a1a343a6901b0e3117962f28cec84b7096c4b6430388620c0a12dc6950c8a019c07e808506b61f2c70e41918322096a25bc5830d6e0d6c3ad876685eb0fec45e40fd85ea019c07e8797096d25265c48f27171d24fe14f88fe8f2f2ecc3cb8693127e25223cbc1cb1efa1e5a4a4cb8b0b822eba25bc0fd15c2252425b45899d3200c430c87bd057616224a4c2f501fa019c34985c1175e2ecc49fcf27176d12de17a8f17096e03f45d58b8b053e0f4c0018b92896f03f417a893f0d262ec41bc84b6927f24fc07e82f5103e2eda49fc0fd0e3f019c5d940fd927e03f44b282f50d26019c2e08967132e1c7c34989490c9a394477f88ff054225e24a4c9491a11265e03389670e1e23fc1508d5c92cf1a4c2e08b070d26264a07ec96505ea019c07e89670d2619147868ee30df623fc4c9cb051e4e2c2a4b3cc03160e072c7be8f0d1ab9257e29c86d881fb0bd478b806705ea25944b380fd00ce0bd44b2895f12cf300c5838d2b039637047be8fd492cb0bd449f896512ce1a4c00189931e4e1a4c2e08c27115a1c3c6a449938d2617044c986931ca2420c456897293271c7c684496792ca24fc4b382f493130a7c1e9496792ce193434980031d0637947718973115a25e66a48f27210525ce6138f27185d259e0018973115a3c344b3497398422f147188c2e92cb24fc17a8067000630ac4568fd51b1d254e682917116e9047e2a2811e927f0bd478b82f500ce24fc4a9895f8d260de44adcd2312af3c9c6974953927e03f64b686931292342411c81f5063a363c3a680fd0bf12526793871319f124fe49f83791a5515a63498568927f34143f9c2392156356a391c40d0e56358a38cc74d0d1a19142d4c33b0b521c62211c21d02cd0bd621182f51769108e03382f50e461fcc49f864d1ac234b409e8d630d0e05ac211493f8c9a34d477f813d1ad91fce683871f1a591c8e41587228f973c344a947239ac21c4c68344239dc6351217ac2f500ce108c5d944b79dca2e92211cbb7084619344158bab096e04f45dc44b78d0e246c7718bae88472edc5d3820f06b245144af4359841e12da17ac35900ce0bd430d835f1ab61c4c89942f585ea156c21187230c9a1f2c25284fd1c5204f46b3891b1a911f2e6918791923634ba391c96d0aaa1c7e1998d9488471a5438f84230aa91c7e2ad82390e2607d46a3831d17820a548408d670576301a2aacd09123633e217acd431ab61c4c682864d069220ac695813d0642357461586870e6e1d3437486db05ce0bd22a4c61b1b810d668c2806706b235145b58d430a8f351c291c55b2131143e0018b12899b085c7898f3f034a12d43f944019ade185a1acc50f00ce13341ac8b77220235621c1c8ff08010d661ac8b7512362de21acd10117660e0c6958359022a16fc85684a3096a12fc6ae82bb0185133603380a50a8e2ddc5da8d59086a15542a483ed07d2148c38f8d2d099a358c0b988ad129113365558aaf0d3213346b087cb1e42381a38fcb7710561d7c68345478a8a156c5d98b7506b234ac1c1c3211856356c3888003160d0d661ac8d05041a3d7c11c838286b31a543268359052a1ef438f82990e463572287c0670a1e1e442a3855b10c313045ba8f131ab51e46601855b180917b614f88f28bbb10d4758450f8a1e42042a3cb771ab235ec6b0450f9806301448d8c0680cf183c03345018c3610248bb41ef80021542033c0671952151c2f6860f00ce2ed4033850f03de31dc49f81751a0d07be03385dd1ce241042c28501176a019c0f785dd0b0a39c482085010c961e445b78de48f23019c0f785dd066245c42c28e71208214047a58f9a8bbb019c28781ef0bba192c3078c631dda31b20f7c54707c607ba2a3c0670a1e183c63b406780ce151c3c89041089232843c887d58c963e6c30c824519591e462a385ed00ce151c82084490b0a03943c887d510c2348c61382db050e3a94781486182ea03944b681ad17261c4c61747d580ce151c0ba9041089233e43c8854701ca019c0ba88608f23019c3c885468a870fa41f683fb096a150a3c8c1752082112421685850f221f543facbaf0e26351a3eac64b1dfe408c4b3479199f23ac45f6814d0262036478e8a2682eb41040ba804b0fed151e2a387f51871151e03385470ef615b632581968a8f1fd463485470fea192c23787d512f1151e3fa854718d22e5432582450ada40e22a3c98918d1019e2a387f500ce17b461c40678f2239c422e858512ae07ac2a38b99111e019a4abc5470f220cc464b47918fea))) (q (ReplayFast.packedGroup 6 0x2ca0a4c921186102ce12d814900ce03f40cf80e3096e08647ad84b51e9e0004059838317fe0a7c613918716090e0e06385c28167067c7ad84b5022a143c14f91d90165096e071819f096e348c07e819f00ce12dc10c8f5b096a3cb4697421980020e0c6954149a30a067c07181491eb612d467c83ed086634220a4c0671a09038e8c2819f04b6086421884550292351467c87a112422dac6a4868d0e9a053407141498292341c77a820f1ac105260cf8149111e3bd2071c6e921c61b6c27e80e3104511565828b0915f2128447982a102923c3456f443184b611540cf8b050862348a22ac21904b6067c22a8b09086234b222ac52b033e11542188ef50a93083c697452b8a56067c57c85490d5e12fc58088ed1605152670e82bb161a23d4585452b80ce2c1a10cc25b043214ac2a4893f039609fc0d18f0d0bdd15262f68ae88a57086412d819f1612341c0e581a31dea0a641078e1d1a75086612d82190a56152449f8bfe8a9303f4571829f07a6001c575452b84b608640cf8b05039614ac2188f7d1e1a34a2295cbeb17ee1a547728c008433096c10c852b0a9217b428745498a92067a357cf2d160115262a486af0e333acc69746af8982045470e875f053202ca2a4cae508622fe2295c52b0bda2fb2295c25b033e2be422accef086322bc70e421984b6019c10c8383960e24fc6014219833e019c6958e1d053223fc583414991e60a6438c40b58afa05fc09840b3834a0fb41058431085e0fac05980b50a56052484b8382833f08644a182190c36363c0338085033e08642a48d071a5a3e746b043459dca2dc2118c6810461086612d8067010a115407e8219068a20ac32682511e1a07f41018ef515fe3bac5864345868a33e43578d23114a3c346a446af8d2615521a2cd8f1e1a0d143d2879f0fd21aba3d2c79f1a110d167868d8f0c8a22f440f8b0b03961d341a28545083a22443d248bd8d261f267938d088433096c22a819f01fa351458487c90c9a08623e4c19f00ce021468388bd1a5a1a54322874d1ac21f247b790a2917b341c4528d6310ab23b46b04771886a3c7c880445590aa019c22a882b1a5511560338d050ee234aa0cfd185033e019c04284551e1a22e67ce833310f736046b3445590f6067c033808501fa191422a825103fa080c78688b91dd6352245cc64504a207f41018bc112363bd40008b1488ab3c3424e845490f7067c42ac067010a446c03380fd000219146828b07043309447cf8ef4833f46140338219033e34ac69187978f2e1f1e2198d2e8f2f408c69885bf91da34ba200c24902cd067e10c8067010a067c3cb84010d2a156c2df841d08ba46bc477887b1b691e5e03380850ee21a547728bc1210637023b8c6950b2f3b946ad419f8432067c34a86451dc615567728d4688031a5477286451dc6353a0cfc21900ce0214200825b033e143a200c69500ce096c2aa8ee50d2a2c440e58f7d0c8a10022aacae71dea083c606450f95ca3bd41078c0684b7000407e421980ce021407e850f04b608642cb891b19e9096e287825b105615522f2c2bb0e7515561f185548a1f143c69545978c8a179212dc82b04b5143e4158d0484b7152467c42198c9a3bf41288f4c833f156c84041919ac2170460340fda30a067c5d7819100ce03f4042825b033e2ecc10c85ed0a1e2e3434989488433064403380fd010a067c5d98b1904322ed20c8c19100ce03f4042825b033e165c13f88f305321c6478688d28b2f23cc15084a11e1a2c6a250cee7036e42ca0c8c4a1033e2ebc03380fd010a165c3b881910a1f158c5da4191974e19340c88bbf08663bfc28747718ee206445da4771962e2ea410cc4350431165e03380fd0b2e021238fc35d0f2e3a3a2cbcba70fee080c5db843320461f145dc450f8f8e0fb2250c71f033f1dc403380fd010a067c12d850f0b2e06446a287f71d1e0d7432684a10bd742245ff459799f2143e0cf825b00ce03f404285970bd6019c07e80850fee080c0c8819f1d1e0d74326825b027a069477a8299053e21542878c130f8a3042287cd871c2a456c25a857d1e5a143c4824855834a0a64140829f0df61f1460345eb90aa23cc15085eb1a0e052c685485591e60a642f58719829a0a046c3831d096a0a1c1f681b9085a3a1c0d045eb9e1a2fca2b1c14d0b063d3c6cb8e1501ce158a2cbc06701fa02140cf825b1a0a19341ae8e8f0fee0d24518904d0532165c70a915b0b4215f41d789050202059a2cbc2a104fe44dc42a44a19c2a456c1408545075e128c3ca847f896a289a140cd871e7238520cfc25b033e096c140829f00ce03f4042847f0e322d6223fc06701fa0214140825b053e11fc2508cf909e7193484444a1886a06941f68203042e12d426087f71eb6345a23fc25b05020a7c03380fd010a11fc8b885eb034911fe27986f716b22db44e989cf03222dfc260908109420fb41f585bb0b2e147423f91c08e3341343fb44f3853e069410182170fee3442140c4f30e320a023b8c25b033f08e476d81f5033e23ca140cedb041e2de20cfc19f050206f238cd17109e5170e28a8c2689e7096c03380fd010a13cc5ac8b7516d61fdc101864d027a2dec3e28b7883230d742c181911e9d13ce279825b00ce03f404286f70b860dec38c87f70406351c21a87be8e331c6467f437b886e085c32e81a5008a) (q (ReplayFast.packedGroup 6 0x68c16c82d706de098c3d7861b0f560d7c19f411f862203f4229800b0882047c5da8b1917721c7c30f8399172a0d7c5d9411f82420cc408f814116f5047e1cc8715089231ec618845d023e194a090c64d07c602940cf83290a461c7c0428f951b5e156c28d8785024236442cf8371099d148e7778b7a833f19340cf44418c9a04f2188c311006a2e9c0028af91a12223c07581a510d60a847e143118c9a03f40028311027a11040a08bb88883193409e800b06520cc40a08c7b161a30c46b381651f5e433422043299dde3572188c0fd08a60c4432680a50dee04f41948523176d0ca600584150a8e19343c2855b065236423c2c8d718610c465da800516120c446ac8d61042e3a7c0d2842d02e6187c3c3431181d635820cfc8d71ac503f6229819f062233e46838b59001630841908c57029a03f468286b38b0a39c409885df047d03f6346889f01fa342a188c64d0f0a25fc5b5800b0e3e31a409e8d49062244d46a143119b5e13f435982f3062125fe4f983210a8e0cc44bf49f393e639ac0059135186127ce0058c2b166a1c7c60b891b185d1e16326813d226e358a0cfc19f08a633e45d38d07000a2be43c28d050c9644d41228d0a8f0b03ac684419f88a6067c3c2401b896a030c060813901de01041f2801a8f0b28444f98baf1a860cc40028c69160a0594040844100c21174119878493e700144f98bb517660c841988b9493e719344f98331027a15a4190913518f527ce6ac8b07064202040428e8f0fee0d74119820300c227cc01f4a118c9a28446a1813d226a3522508ca11176a2ecc7358a13a26a2ee2508c00520b6080c0058aed1d3e10fc6174569a26a358a0cfc453033d151e7f38084833f029437b8569033e35142a3837b1a8d067e20a8435033e0c845da81650e9a1ab422e8441000a2c222b4cefb0016193461686671dfe30c2229c4530ad2183c326813d1aba3f546f1486ba07244ca2cacd5b042e10fc74f914c8ad3183c68244538d26170420a856914221934728874d04961ab433984530b2a21aa508c6930f931f2467c4a0f8e121fe2291c52306f528360498ad68f9f3e7412e44cf8f9e133a505c3650702374a504c33515a9281e0bf8586940b0d841be88b081a303c40684a018982348a4ffc4c1207d27f667c89fb9a96228c6a349f99a5a35944fbcd0711463582215c42b1f1127d60ae91ac93e704e475a49f18016252a4f7d0410892223a4f6c4c31bf527a630f8ec3223a1ca439f49d38ca6370c216844908ba2d1474f89d300c908f634b8357106e13e48d8915b0aee027a06ac0f101aa08f48c3475f86ae13e4846875e8a27137c2898d7e93cf151406649e580d61952234c44508d1278e2a0816893c3193c4ed49df8d1e1ddc26882b91b4e15dc4eec7f91063113441842b98a2214bc15c49db8b0203324dac4df01060c0407d85730e2a26d2173c2e702cd2766216861b0f0d18b6316868718e5236630a828711b21c124eac5fd0bea161a4e9c233040646a2198c175066114368548dc30af6172a269c68909a614324e8c3390e09273e3d384b2939b16040a6907f02620c1c073860d0b1d272e70e8f091b4527262fa823e8a5f101429749c78a2a369a4e2c65500d2456a289ca27062a144a4e1c5590d3d27067aa85d8937f0cd47b649b7866e26da4dec4c321ad211e224814d02263a4c7488f870932211a132c4d104c926ee34b91cd09aa0ab406049b9800e03a24dbc55d1b112676171899c936b42a40a388750b95102e32388b7019a102c3b449b38ed221fe26a836a8b1321fc1fa40f58b1203d2157c2e3055e465a227c44f219d26be71c8559096a3cbc20d403d885a00f24d6c13d19d126ae2268810934f374c1ea9162934b18948ca4943858e250a4d1c1510185267e2af9098933b0abc1494999841e39f24cbc2031af125e610183728e631cc449f496d97de0a8c6894967857a059a4b2c58101ed2556756816892a70e9433b48998c3a2262434cea710d23f322c5c48f0b15252626491869287030c49fc1b11ec206ca477c68f147d234e15e8e248f8713846c3469d8e4a1f0a0b0c3570c161a743a28160917b1a5c3b848af9c0e10dc7cc805d1e6122461c1892a909b188c6c74207866a07cc1428203040d212e19a8e42904b331c402cf2719991a0e32486828f83188c40245298a521f023d2c6850f49038e1f180e281eb186407a478790960fd2172c3410f0d077617281dc8eaf0f3c3ab474b8d221d2a24dc3c509351b0e18c88248b67185436143898b660e222e2c5a50b8916de41f85b68b1f16042c74083888e020a411c64f01ed1e4e06f87928e4f129c393475d89161d723f4c53f1cb503964aa80e48e630e1c398479d84de1e723dfc691235d02ce0ce80b28c5b1934316418f831e21323d2c61d21b5198622686608ebf0b4c1c28fec8d5f19242f8c0dd0c2d17be7938cc28b871b1c14b45798d2e3b92295c05f0249143e31289ee88ab0ce446044318bee244a1c1c5f302aa15ac11f425b858200a210cc0f10031067e3df90c5010905261ae808481fb05ac68440b381fa067c7b580b281c717c42bc84c11a7902ce0cf80fd01c602cc10c80070296000412d838322c205221c1cb0d05420f4c0038aec84b72be44908d0a8433038c0cf84b70166052c08a86f719de34c45468a9104ba34ba059c0e31e2e) (ReplayFast.packedGroup 6 0x98c22f846120c638e4057833506460cbc25c84bd14fa1eb207ec29f1aca2c3c07e8d6b05060b5473781c7038116566af84771a0914060d281a30406071c280865486df1924125905b06de080207ec4c3053e461c07e458f8c8e24ea0e1c5810d12273c0e1407ba27e01ea280c7e502850b5e19a81f303ea083c105820504761c047008ab3185e0b5c287449f97da228c60344538982097632387ea848335a46868e311815061e229865281fb002c619407b807a061c07e82410a02097403d849f0b2a27f42c0858f060f27340a68131060e08fa2c7cd81066a3424291d06b17d901ee29184490b02046c2c7807b0ffa422a280c0050a01165644a8c568ad32e5c3f54501807a061c07e82410a02097424f8523007a15a40a6800b0ada458c2c5c229130622c22b6c3d5031a374a2b4c2a113fa27e416784f7097e360418e83351a122fb43928bbd12ee15142cc81348a03001412e8523108e140430d87b91b1a10142278e1a8a47315c4518c78893f359c4518d0a848303f401e880110f63e746c08d0a81fb00f40c3825d01fa0904198894118f50cc6327849e8483193c09e83370c9e002c618812b93ce364207ec03d030e03ec12e80fd000a00f407d864f010e09046b18c7702e63584392812b1a8a358c60282cf09ee13244bb4241807a03ec327808704820a847358c691a8e1c94198812b829a41340954331859e13dc4d48bfe8483193c63d8d49119230240a6812b209a0a642d08d870a762332095c241235103f619b864f099e04f41988d630fd60a6407e86fa81f7193c2248715025610a474480fb136a162c318412b8c9e112438a80050a4610a48c4812b228d148e32784490e2a0014214837ba312174481e425d9ad6148c1bd8d0d158a2b0412e8d688a8f3b746b4452386f620046c0449f9d121604396905b08a7012c098437b85420cc20c3c005030d010e10b843f0085061e0c3837b1412225489f8b7a86f70dec5ac864f1d06193c0a044418c9e160484f8e8908b61cb42da813086f70dec57c844119f23ec468444418882342c684888f1f5e0694216829f1c9e2fb21bdc24b20b6179c1b7c203063a0a1c47d81a0830f001401e8b7d161e061c686820d1d3e10b47af86a90542302c6b58e4f1a9610fc6b441878c9e2c3c5be813d1ad624ec6b280810662422414c8c0b06de061c6a5436f9c9e10b47d78d68866323540d2418780361faa08fd03f01fb127c7c1403d807a327c01e91851a46047c69580fd066234b207ec0fd007a4614691811f0f2e34aa08fc11f226a34c43258244823f183c696403d9e1a047c0c38ca90d2600f46538cab1e2e0c7e7938ca0830f047c01e8187187232b48c28ca11b16151438b833b063a0d2c142874105321bec2d789a2830f32b46538bc1230a328208fc03d01fa047c0c38bb3176e083c4768baf034a0a6414f873b09de2e2a0c3c11f17720a8407e81a5041e2eda08fcf0d023e00f407e831f1172021437b800b1f36186c0c385631e9e22447ad431f9e1a001408f80fd007a114c1b7918506f6073e0da8d6716162adc55982a11b0206940d1832b063e1f8c10281cf1cd90dbe07e803d08a60214199855b1b220dba267cd811a91114e6ae82a1034a083c6ad436f9b020dba1bdc20f034a0a6415086fb1b0e35241b8c4b51e59061e5578aab1ac61f3c6b0411f81fa00f408f8371030e2dd45b588ed16f1061e10681a5053e1bdc0c38115099e114c74f837b09e710d46a344cf8b2a350a229c005041a069414f837b16150dc60f5837116f61106150819e86e308341b881a50542352421a8e9f22610dc67758d5c823f3c1408f4187924e021208fc03d01fa223408f8eeb16f5047e44681a5000a0a8408f8d5d086e359a01ec0fd007a2e64509864b05b22c643078bb5030e09145d7418788922edc8208f9d172900f607e803d226a192c656860f1952061c19fc2451941061e2b681870c1e32a20c3c1870faa32820c3cb4503d60014578833f030e30e219fcb4506663db46554187a08227bc1b8403da26a00f407e860f02e63b746b0403da26a001407e864b030e0cfc01e8441054209144b081a48883192c6a48c7b0fd6161425a8b971b0e0634708403d8c9600f41508f5f073309145b5403d961a31ec5bd803d20810dc62168e9e867f3e74452833e86df002c61841878c96065c446836f1dd631ec0c3811e86df3e747758d66867f420c81c42d985423d7a07ec0fd19de461469182d91a5a183c69583318d26255a16ccd23066234ac3c882d88663348c3269135048a34c2194c00515fd0b667f38c60823f2dec5868faf1acd03f607e8c97230a328408f8ca7065232a434982d91b1d0ca68c28ca1023e329c1258e8f1872246c65542d99e4e1e2208fc60f066232a44f88c3881fb03f408f82d917da341414f918519f2002c0028c2115f2461c260868d062334247938d0685b3047c07e864b17da0b6467c860f1192341a16cc11f01fa2fb414f864b032e067e44781a4828304f45bd411f823e03f432688d70d564502090c4c31b91047e32680fd023e17ac307864d0242232409e85688243183c1988120823f03f432685eb01fa13cc601811f0a8e0454090c00b10e1047e3498f27180d03f608f831101fa114c6838b5902423c14685412180163084090856d1a0904861508a7d14f21bdc1418d81034a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa5c3ec888502ce20ec1d491a30db618e431a882d0ced098e32383c8846b366c14b8299039f0c740e742198baa06220e9c0170d221ccc0e9855519f1074e00b869105de3b8c0ed81dd1b360a5c14c888511b5073e0fa81a3046625120e1c5d50b0d03ce3a6869301e612c2090c2a30241061e1d9915a82df33cc25f8cf682c71ae448b8166827312d471c41338c3e4462095c1390efd049637486890d7a1ca426c40fd823625ba07dc2790ca903ce38b85af0ef903ae30d89de81a715ec19640bd9366033203fc233063a1d6a030c64720b9017e3238e8080bb191c841905e80b31a3c2e0403d8c2218544204017800a005c64f800b1836018401e8caf00be325c19a8b9915e207d40f982330406380414282d5053207140e380bd00b205344d3405997ae1bec07882190d0a01fc02e805900a2034c21684fd08321b8436e8ca70ea21bac30640bd992e0cd444781f280c3005c01e805f192e2e6461c800b1836327c657833508aa43d46c88ca719521514079405f802e017c6548c9f17322bc403080eb0c92092c82d820104060c741a98287050a0b5414c81c5098e0c642d080bd168a04e42f040eb8c92092c100831d050a24ec37d405f802e00f402f8ca7030e32ba030c017007a32bc02f8ca7193e2e6461c83370abe002c6c88c1a80bf005c02f8ca913c2005c02f8ca90c9e2e6401e8caf193e30e40058c1b066e04aa02fc64f002e2bc464f803d00be30e40058061194209147418cac80c3193c5cc8caf13a603ec2a2857b1dde32b434f831d03fe179c85c89051065017e5cc8caf001643d460d403f8a8a02040328061082e058c02081390265005e01e805f1a6600fc0928d2b02de005c0758005029a002c0e78d2303a634c42b6916304061a7469740eb80be049469580eb175600f46998c610abe03f200bc05f024a34ac01f8bf9000a2bfc0e18d2303a634c43558fd70992005c7be41d38d12255a0e1c05f007e2fe40758cef0ec634c42a48e3a82df017c0758cef16c608340928d2b1756001457f8e9f086e34ba092c05f01d600fc01e81c302de002c32381250b020534760846d047d073663085491cf9070e02f80eb19de00fc01e8d3317f2191c2a48e7d1c7631840e18d3082df017c01e80eb19de00fc5d58b63041a191c0b78e89085a3a7c194416f99de2d8c4098ad481d700fc02f8bab039a34ac11a81d3000a03ac5b181cf1a5e348c7938f2d0c2a1a2425a816f0477289c8ab8d8681d7001457f80eb1a5d074e02f81cd1a5600f40e9423580be00fc5fc864920b6080c71d823483a734cc630855f083a1174324824b11be1ab47258200839b00fc02f803d000a2bfc0e981cd066211020e6cd23000a2bfc3278a8d1a6624ec6988d2f0e4a092c82d88df0bce080c1b181a50cba068432c839105fe0a9c21c81cd1b5508d649d8d30831f10b44cb403f807a017c6968d33007e34ac2ac8e39083612d42168e2d0f8e348a07eccef18c2204c295403f84c603f402f803d000a2eac67780a51a5a2a446998aff0502348c16b8115007e2d8c32387eb096a361c69782991db900fe040820d1dce2b547af90b31d3e00fc11a823b064e0bfc21e818e85af33bc6998c611026157481f8e7d15aa048c38184bf041e1cd2140cbab19de082c5b1820d1d3e191c216861b0b11098e02f803d04c634ac69681871a65098e02f8d2d000a00f402f8aff03a6348c327825b848a3a0c69841d3975603ec6978b6313b23eba07ec03d00be34b46998bf901fa074c69585591c7242045de841b096a348c6988241885a37da0e9ccef1a5a074c2298d2283a72eac10581d316c5082e323819683a72a3454881b51dce2b547af90b3046a08ec4d240fd80be00f46968d3301fa34ac0c3c559083a1174324824b0d5a201c10040fd800a017c57f8bf91a5a03f42a2864f21022ef46918eef1a6103f602f80fd1756194c21681d316c61cb40c3905a83a73ebc69740fd80be2fe401e80fd024b33bc409854903e503f66308d2d1a6603f46958521000a15745d58efd08ba1cb4125871d1d7e1f9442e40fd9a5a3184194864f1a6615745d5903f0982348c07d8b63010204ec6c49087007d017e01e805f17760dbc45440af89de1cac6c3825b144d01ee685876319f1017e002805f007a03f41b78241015e01ec19a81f3050a0a64107887b0f86223203dc0fd06de00f403d820b015e049402f8d0901d62d6400581cf19f210cc796841b096a15140e984ac824b00f407e836f048206d457c800b05ad017e01e807b01fa0dbc120820b102602142af88c1024a017c0058c20848302bc6868d69041e069414c82a1229635aa057c241093e06d414f81a503460a0c13182f920c602bc19a8323065e29f428741458d1213840a241cf829a1d8c28940fd800a03f41b789f701fa00f403d836f0416156420e84a51c72106c28d859d039e0cd41cf83dd1565073e71c855908361674252851b083a118422f81b514f229f43ef40fd807a06d403d836f01fa35946868c0b001630cc25c84bd1a960c84042814d039e0a641408dd3078a28120e7c1a50a02083c0e744bd8bd235ac150854689732b145608b7d1ebe2b5477390b30c4a0cac11a9194841706d46af8aa51552341419a81f303ea0814105823b050a0a6c28740fd8b2a03f425c84771a0d12e614f8559050606940d1841d05f2) (ReplayFast.packedGroup 6 0x19cc24684731d46173431b8eb7036103e60e1838909fe02742b080570a02188c0da80a51a0a342c57c887d0c8e1c945ac808101f2080c12b8e9f0cb210b433d85cd07f219d4339840909d6065207cc1b3035e0a640e383d30d4603e400c45618ac222fc2898d2a8ac322fc677409d89fe0e2402b850108c2070c31184150a1e341c6b18b091d921c94802873d16ee10dc04085490a424454432809d13211526410864904d208042a3c21b0a570d4c0b3450f917e06d428786231d92118432488210a36086c0b387530cf211747f9451b8c4609a2287c559082a14041c484610c46342c392870d16b2143c30182270e7a146c290881305a2263228dc00d02f226848ad450f83661374161852110260b4439e898c89ff070c27f850e8a2711843118ec9104219241b483d106520ec423686788a1f015c2808d5f1a1a2c3c1b483d1085a1124101850d9d3e2df227fc0570a0211840e186231a1a2c3c7648649200a20845be843709fd14067268e490f321b4a27fcf9f1d3d0e26277872b22aa393c163863907121b020e1c8bf038613fc87e82391a5621f47cc8b6289ff070c6af887d16fa084c76d41c3917e08e40e184ff1eea34b227fcd65038722fc27f843921fa07ac57f8d95063a070c40944ff8472188c02b81b51a66131c63e84ff18660b6c8b28f4289ff188c0018057161e099c5be84dd040607c226ec1af03c2458a263c6231cc5070e20a8057001e099c5b181c3089f17fc22744bd88921582172c69105c912e623086d484171dec10544ad8d0a267224fc453192111860f288d288bf1dd400a4453801200521c0c017086234341c08d0708722be21c0c6910f7e003c77a88ff042e0a6414a82930a0e374c1d1838106ca05345ac44318e26005a1c8d0f70a0d052641188190a8a268200bcb99002e0524654436f8866437a19fc5f30861090630d835e82930054647833f029209040338ca717ae32ac3228eb31dde3282120d0bd195e0904653864711ce0e4464f424197ae15648408e390836328425a824082930cfc1b78453192e3c146508067194e32ac21981490835114e19f836f00ce329c11c864503ea0c7419d8eef0a8a32846be8caa86df0dbc64f90bd07210dbe657868b0f7a0aec18e836f192e1abc08f8c3886df3b843de433f88a60cfc0338ca7195a0dbc65084bf0292128a229cc97067e32b4322823903ea0c743468ee3067632842a28d8a883b0d6c72087671e110dbe8c2833f867e32bc2ac8cad177a2f5c1b7841d168910e62ac88f6883b1c34655436f995a32bc19f8559083a325c32482d708720dbc64f441d802a365418e83350672327c61c86910f7e032420e800c888332945ee8eb319710b5e16b919288730cc41968ef70475070e70a81c322b50cfe19f8cad194e0c9c650441d8dce05343a38167012e45a432a44179dc2032219fc33f07d3329c1318c9e873f186c8c9433f867e0e4664b90fd195d0cfe1c88ca70c9e0cfc65643918722329c64b8caf066a082c6558f6d16890e466538cad195e186c65589bd17ae0e443c38c1b065217d42368dbf0a1a15148788c388723186c001878715e20ca44e985450af60dbe61c83370d3d0cc61a3879a829315142ad814906750cbe2fa846d0a190cb634885f08653110c223802d902200b40b44017802e3c5c6578329192e005c00a8c8f195608e41ec8c391f3203ac5a243298d1e046400b42eb88da370a0b1c4dd13d1005e00a8163191e328464b801705d6278461c8067195e0cdc13f868f0c9e033444e8c1b1f6a12d46558f13168a22dc205876906360c7e355828485d7005c0b18c9713c230e464f80e9104620643c08c1a802f1a3c00b8ca685af1efc49a41dd89aa051a0cfcf27194d058e00a8cab191e058c0338ca70d1e0c7a0b1c015191e32bc0b190fd193d058e6578015191e08e43478017194e0ddc1ec8c38802f0c7c6554015802a005c0ee8015002e0bbc17581631c8903f641187811031005600a8ca1002e067c00a8ca90e6603f465381db8d22073e7938caa833f005400b8b99033e1ccc82382ef0d22366c14b87d9063a32bc64b87dd187207d41a7823310760c4c153419f8016306a0b1c34f0ec60bbc4ba88c70d2e3b8c2e0861b03b60b4c0b186290de2198c31e4015802e00540e7819e81fb0bbc722904712ea1a5c07e896f06ca1b2412986db0c5e20ea0cfc19f002e005416b87331a12005440f8016833f005400b81cf208e1ccc67c88c70532240c075819e85af0ca437b82d70d2e03f439989028653411c3998d0c85030a0472242f99c2a0be48ad432381d230ca17cc5771d75073e46382ef0532073c722423581d2309a0e9c0970ca9005600a80170d220bbc39982351a0d005600b8323002a005c3998ba6802b005c191801503a6005c17c800b0e66308217cd047036a1ccc53c8a7d1a1a3fcc7b28e3908be118427f8906802b005c1918015002e0b5e3998d04802b005c17c80150e660c8c5d44015802e0c8c00a40639dca358200ac01703a60be43238d070496002c16b905b0bce00146168c7704060c7458481651b2215146df8429034211742168063002a0fa217cc2f90646005a193c64704890be60e98647002e1ccc17c819286471a44177823485f309147e142d7849619247b342a783b6059a140c31d2145077634882ef0c363b8c0ee81db1b36)) (q (ReplayFast.packedGroup 6 0x506513876d1b0d032631187ee818b186c372409d8ba619e202cc0590282032404e86231d9211840cb81670486001c32490a104d20ec41d186790ce611c412f851706cd027606481410c463b24230819702ce02748ac86490a9220843a986730cf219fc2398ea30bae173431b863303621b7c0628200832f086c231417386d2110c3118ec9065e15242e588110e910276064814107a2080c1b48449085a067404e850116f22edc74f8b0a828305040b9861f09de363412782571df210c20b9c141019207bc12781410192095c3278197086203240a0824f0872000c696817307a630b2127c141019207bc0648141049e3be419484b508da0dd2127c0c90282193c27f837b08521dac0da83290be61d442368dc3130e19c433c8545049e3bdc6f586330dbe0bdc06f814688530cbc194c61b06521e1a1bdc64f08921c54214884706f513fe0a080c90873193c1e4440986a616840828166828317a40a080c904ae102421c8723185a0e7c4568d2c8873050412b8439161234b40b988fe88730e7c06444098282032430d82570006358c5849193124234b20a0c0c904ae05041cf8d2b1aba10244568c2a881334ac6ae800312422c1a0a0c0c904ae0e7c0a084090872095c6998d6b115a30ca204c39f0c920e0412890a103fa0c741018ef515fe36045864381836a00320a0c25701920e7c1c08003000e19240a08aff027a2c320a0c61b0c92072c1af8085081213fc0a0870d1242359a27fcd2f0e222d8a204c7371ee2458a1c0c0031a6635ac4908b0e86cf18cc36f40c98192067404e836681930e0468483810812095c0648cef0bd2082c685894d16b1102613180c88703032412b83811ad2186c105819316f22824697438184ae0324131840904c60e0223fc001176d032623f80c91df212d46868d071c723412064c0c908fe095c2f484fe8a1b2e9c0038c2089ff342c57c892119dd11fe064825708fe10246b48d5b08723582204c0010e26102223fc0c904ae0e046978d690bd20cd443d438191d60e02204cbab0723228c5dd438195fe228c58740c984ae03241c083911c9a3be475184eb005a124c6a68d0916b2071c43c43919a122d643888af8870303241c880011a1234141c08ba68723032412b861b1a0e341457c87bf03960e441af8085029a43dc6e940c98c360324204840d1c9a3be475184eb005a124c31f81c70002095c23f8bb7091b45c45bc447f84ae1c4c43c8b188813032412b888f081210c65bb8b090e223582204c4310812111e2508b7888632c1c3d08b7488133bd4587870d15b90fa63928e1e8193095c064800108620fa46b484391ab50fa6000847f000242ac11c84391775032630d8257019210246b08d65041e0fa2204c61b088e356c1af84090109111e10784471dea2c1a1f4c1f3063a0ce41f444478c36428c1af831d07d30fa404244319ac210c45da40c9836a111c5db8239001a1824064447f8e262eca223c257041e10c43904409829a0fa418e81f304063e3c32a842d00d236e21f4ce1522b6385c50343898d9e19da1b3cd091ad222fc1038d2e84af32ac04ec09d04ae0e241f4851307120fa4204838908c2001c0008367091a11fc2238461000e00041b3847f0712188c39284ff18420b6c17d877b0c8e40dc23788e30fb6110c19481e1014615ec2ea807d05a2204c34d897a89ff001c19a91031eda1dec59a447f99de0bec3bd903708fe2d8a246cd0d05f61dec81b8b7d08ff0ca47b6857b1025111e68583351eda1dec5bd43678c460adc6e9893f08920d9c30a8593052910261c483e9117e2eec5d38bab066a21f47b68b1887d30fa4204847f000e111c696848d185911fe5da83e988fe188c2048ec90e7a11841f484ff0a1a090c28d8521222a16546ae87250b1116562c48725200a1c345bd4589836a25c40dd897d05ee0e8c850451b88c2188c287cec90a91143627f81b50a02003227fc3e9081207ac003850f17650fa623f840907d230cc5dd8d33091b0b6c78390a088ff1024223c6231d920adc0d9821b0c16389c87286c302ce0d3414783ab052a18541004409891a10242238d651a0e081c696444788c2188c15b916f0366374c101893f029a35946838e7d18ed102624688bf0a1a10245d38d0b19de341461087250ab20b6c22388130e05111e27f84468813123445f850d081211fc88a88130a36131c2b0c8a718f5146e4538d3088ff1184000847f1a5630ac19a82db1eda13fc5ba447f840e1c345b1814d1ba61db423f8e3888131404204450d891a22fc230862318662eec6868d3305b6131c63e800109fe0f4c14c893f1ba513fe0008461029a3c2c6e9448d891a001c5da448d80060fa445f80070811111e3868b588813188c0da8bb3174e2eac2ac84c709461c345ca84b50f6a2c640a684dd14da030a1f4c0071775095e00b825703de005c0038caf082a325c60d910307d1095e2f48ca9194e005c12b8caf0ab232b44d090a084af17a412b8caf1952329c2ac8c9f192e32b419a869e84af329c65787bf04ae021461d8c970a3e32b212bc017000e32a42ac870d168a128c25a8deb0052289a0e1c50d161d06560ca85cd07f213ac2034195888e110c203886e81f33a7c1018268813b015c00b81c309fe02742b080f900ae005c3118ec908c2192480288210a26152463a83370a36086c0b387530cf2) (q (ReplayFast.packedGroup 6 0x175a1c1c1e70b1200041c18593081e15dc347867f02d2142c43645bb9a0a3434685869d1a11168e2dd85a28bd7193c82f45d79eae39222d1c07122da006c0f38e491fea080c2d185d7081e204c0f983808baf09dc116440f8c7e103c208868f02b6278a2d1c01b0b2b191c8f944c5800601c2073c62101cd0e2e222892881cf039c2ca41598876031a05dc22103c6118c7648f8121ca43442628023071618546d2805102b202ec22888dd0961077608385fd03b9165627082c722aa1a242d181110181146e45b80bc80e3006c8b6805900e2146c6918d4b23e6192467c80072206309a28dc01b0a361a3c8f98d2f0c8e3c9c695451b8a3616522ddc03b0035165630e801b00e245b42a480070b7616546af9103185516ee68489191a09165648c8c2f220635a21c0c3811a091526192801a80e31874038851b91de006a27fc0ed0206212440e816886eb124c33b4071a2da01640388cf9175e352c87e8d2280e345b4038837509fe204c6ca8baa86eb01c48b6881306ea398c6ca8b9486eb006c34791f30c8e075e6848f271a0901c600d81b500e20dd4006817922b60ea41d1868f0a2a1b82038c01b036a01c40eb84ff17562d8c11c8f991a5d075e00d916d03ae0e0428d85488aa710f45dd454985ba2cd48818b7c8a37146c21a87f08a371fc42198b7887032d6416ec68f0ee1075e6828b0717662dd404087071ab5039e27082c70062038406040718b02003483f8dbf1092154c36285b501ce04c200dc07122de006a038c01b00e21874137401b8c3a0b741c0807100363b248b680591a8a352c0eb8d4708c21544128851b1886001c2908d430e7a16521c0c07100360e0469690a1000e0c7444e8c2c8037006c16ec86305ba01c4764916d1aca34b42a48c770006442c616401b85ba01646a282dd00e23b248b68bb51aca2c24696915908c22ddc2a4808118ee0cdc14282991ac2006c78945af887e18aa16ec38103ae45b402c8d231a96047c63441d783ae01c2137c2b70a8e182c764850f05ba145a0fdc21b035e09bc0fd45478c3a439208fc3371d6e047a28bc5171bd9143e15e86c3036110ee10f83471fd90e2e1a9814d093646da1c0c61d071644f4038843b10c63b2414c82c7104201c48b683808877218c287438b80e23b240eb838b21ca06c40d98ded04e61b0c0b3864910421d4c10083a31f56372c33986351ccd0e2e03881d71d9245b414c82c7057a20841c0c64904020c741428c611a6244e469941d79d9211842a440c7904208042a381fc815b0adc70287e10f7e0bb45054071815a01c48b78647056e031c2928380818f0004003861d08c206cc6e9838b206e11bc02581d6815b02b40388d2d1a0e45b40ce90c91aca448419a8d63018e0bec6b08545114d031e8b6843a815b01c4063916d00b2348c0568d4b0c3a44846a48d470e4a16bc5d78f8b05f516be02c8d23015a365467c40c780e2031c00085af19de2eac8b48e488b5f00040d685bb22da000c2d745bb80063082063d16d0a36031a221c6212241031e038916d00b2110c2dd8d31097e191c8b5861d0b12191c699903f18c2031c29e814d0b260dd424d86270ea619e22ddcd3116c612fc7898d2e8b53191c8b5444380e245b42d484428b3f43f42cf45af972643f461945a98c3a390c19a859f864e35aa221c07122da110c68584bf1a1a1874323903f0b12200c62b81130c4e164a221c0590885166637e8d328a370b1c3d2407180e20b1c8b687a480e3187403841df856e184c14982950746053437385a101be1e340ef8dd2818f361c2d0853b09e216942d68593044e3e3a038c0710b3e34b4063851b0b32167c2d4858922da398c63b85930a8a35f46b045a99ab2167e2cf85990a3616a423a843d224a34fa2d4cd5d1a56146c25f85990b3e031c2c4916d066a40fc63a85930a8a1a7a2cfc59f22da35922cfc0c70a3645b46b5858922da362c2a28593222a362a2ccc0711a0e166428d8d050ab2362c6be8d1c8b33031c2c4851b22da346c68a8d211b162f042a28c5d0b2705348c08e148b130b0c709451b80e2146c2c480590b260a644498d228b2701640d982031c32348a063c61d00e245b42c980c70b32350469e8d39107a2d9a2ccc0c70b2634b48b684bf0b32199c71c8b688b3301645b283ed1e26214a0b7ccf102de47645ab40c78b2645b42cc80c70b3e10f46b8459f9aba2dec8b684351ef635aa063c5930b32031c8b6859d9aca10f619a8e01037607d221dcd6521fa2ed2063d16d097e031c3338e3916f9031e5ba84bf07da031c21d843d1cc638cc2518f910eb216ec28e859d05b6380489391c08b3b289437a40c7818e12fc1f6843b087a38cc2518f910eb216ec28e8aa50de916668b685991a0e45b4682866708ea2d7a2cccd211a32344c41e8b5c8b27016469180591a92162402c8d450a360cd44e180591a85162602c8cf88a3701648b68d4a8a2f43a46e945138e9e16a227fc6ff19dd13760b381ed097305f48ad446d8c0606ba231cec9236a218c0b344439a16342467c90e716b110c63a6868d0c8a275c35b81b28853118430e83a509721e7429681ae87630a6489e437b8c0639221bac4610c3a180c26e4059a30a01621b3c64b10ed0ca6003814d016a097c00088110281097e226817084af089430181ed049f05e48ad41958c4606520cbc8210cf1) (ReplayFast.packedGroup 6 0x188c02a801b0d1e1ddc31183ab17f20fa64258c0a8757188c1d583e91a62212c6b543e9896a1214371847b05aa3b446958d3307d234ba242c6a50d420a8c69987251a5d11ee3478ee30b661b742ec852e8757188c5b1884b16f90d4634a835080ab238402a435186a21914289410b8c3a445a02ac0550c9245ca06ec2210e8a0eac30880dd131607f42a3875702150eae3a2822121a23fec7c08615049a2b5c13c8167069a46dc1d58296882f0d5c41b908d0c0d104e1ab81348803382414743f987ea386c1fc40558fa600dc02a42678e1a355202ac05504ce10042098d5d1abe18743a582991c5e356a209c26700aa350c200c01b0802104c60484751815104e8868eb31ad1100600d8bff1a92130c1fece391a95015602a82671ab2015400d8c0500aa358c02a8d4509923cb46b042ab91362dda133c03704ce3414155826700362fb468684c51a150aae13380551a0d099e01b82670556001c20b8bb284cf0aac00182ab04ce006c1fe8007082e2e2a1fec3fd06bf0dec5878b7d1ad62ef48e28007177608e4770803e8557099c1af84011aba006c6018055055644545de440180360ff46058c09180e1564155851f17950ff61bd8d6b177a0aac8e2437b8c4626ba1afc2670c46006c1af8c031aba30ac26183d7160e35443a5435f87ae099c311805500360ff406a837b0712104c4d7840106be31f2209cb2718161c3460344018c4626bc2008c3287fb2c3458784c515c9099e01b805504ce001c20b8bb484cf099c33e8055036f006c0db8c0484cf01546ac83fd00060154584800700aa35845bb826717690ff600d805508260f5c1fe44139656305460983e918210ff602a81b7961230b4068c3e301e20dcc10181f1036e06ec00f80191db2034428e84850b8e140c1fe4401826a0c741d8c97903e50aae31186910e960ec4155863906790f5e00180010b450356311893f070e03521c4ce170b0d0dee27a8ea307f10356800900307f1015634b80d50d5e03541bb80370712035402a801b06f50e2606a80550c461a5c1d883bb055619640b3877709ae078434091bb0ec23534710881b07ae0e221d8c2b1216d0dee30e83bb05560ac434b865902ce078434081af0ec218fc71086ef11fa1b3c33b875d0916000420940d581aa188c6e080d5128e015406a81b50d2e216c20085b7001a1a5c42d862307760aac158877706f63914176816703c2092434087611a9a1b441d8867688cb000c2d14401800619aa1bdc62306ca47841d283c706f624721d8c6230eee135c1eb882886f7134426b837b07ea3a8c413853506e90dee20286370c6205a2085c2ab02cd035606a8697147d03560858c570036015408580d5006e2d645f68cf91a160ec485a410b8d2e042c1bd88a118e90dee634803718f6006c5e584c900aa476459c410b81aa00dc02a837b1a922dec2008d6b08ca357408584b51e26359a232c03700aa22f45bd4401867200046ca8bb886f7238406a801b06f6302c00090f917150dee06a837b00aa1004264819d1e2642d414c8789077510065be83390002365458c437b86f623846a5437b867200046ca8bae81ab2384331803700aa035400d861d07760a6431240d596d631a46a18d47133e352a017c249005e01f202ac0d500aa188c1dd82ab05620cf4418862f141d093606e83570e8a3fec41b91b703f60eac0b3405581aa12dc1bd80d5107e00dc0da80d5001a006c8d386590c0611ec2e285810ad6114404a804d02a6100402a40d58036119431183bb05620aac2d580d50442210c6d2802304f2059c4c2834d049a46da06ac0d50006119433e80d588ca12f42db84650c460eec14c86970eee12d406a801b17da2be48c38c2088cb165401b869700361194339854704420ac41bc8ad70b5621a404c80530a1614444aa467381aa00dc00d8cf91a0a2fb4336cd0b1e663422232c5b701aa00dc34b861d07760a64158846505da0a5c1a6801b18422fb46858cf912922be2331c697114112f634b8623097a1dda1bdd1a706f6196634b863985da16ea232c61d07760aac23245ab8b5627d22e2c05300a2054c049816689f717144af84fa88f700dc34b91ad0c6a3ab42d8847b00a518d66298ea680ab0554028805508a246b42448633825201f20aec603141a059a02ac90900aa01343b7805080ab1a5c434815d12563ab402a463184aa11c43aa86768c5f466c1a78577026d18a633f8d4c8573059c30191b281ab18741dd82b10556035434b8777067a0ae417687530d95035630e86970c2e191c06a45bb869e0a5a06ac61d1b1e006c01b861d07760a642dd86970c2e18946a58d47160a2ffc6a487250b6e1a8c61386e301aa03c416a81b9003e0fec2d946258d2e18245858c071ace16dc2649187185d18267938d5f180643746ae45d789921a9a2ddc01b006e000472482031db62ebc5c58bb308fe3ccc5dc459b89923c4a0f3c1e71c9244f42068ef910121eec35a859a8b47079c724913d081a393477c87990cd915260f38e490dd23fd43b0822c898b15645de440f9a6634b4697870d1a550e0e6868d070e1a341203fcd4716d6350c7b6807f1f3102ee6a182071abd01c621f8eb08037006c44c801b22da016403880bb1a46352c30e8e490d1e37141018e1919f102ee30e807122da006c07380590b4602ec2a484c51c92080c2dd83831026)))) (q (q (ReplayFast.packedGroup 6 0x10d4175832b1d621672195c48b0982341a175c03f0d121dc415fc3ab16b10aae05d826916d6352c6a382ab0e1a3512155c0bb11de10f467c426980aa2d8c6918d2f04d23acc6964269807e0976344877083cf192431086850876031c13482bf0dda164205dc1e7017600fc31080551a1234bc7cd843d1ad102ee05d81e7807e188488c40bb80aa006c0f3825d01f20aac1f1803f0c420bac197832b1f3602ea197cf0d07050cae6dd843d07022c3a175c03f0c423e6c242425d81f20972155c0f9007e0aac782859d1a0d0aae07c80551a5903e63b1803f8c3a03e4802803e83cb193c7f540f98c3a03e400d8c0703ca006c07c805517f20aac175832b17fe06b40018bc486570f5c175c0f90036079459382ab05d62ffc5cb8f1285d7006c07c8ae5007e0da41e8842d04063a7c2a88b8a855718740f2801b01f2300c59382ab097a2ffa155c01b1f3626bc60541e5803603e4602803b007d03e601f80f90c9e3fac15580f9007e07945bd8d67205235ac175826700e23522175c0551a6226dc63d41e585560154261832b065e0a8c1cc82eb00aa03e401f864f0556130c195832f0546187421d80c703ca1bc431e867f085619a44b185e6873303e401f864f05560cac1cc432f96c634bc7898d22865700fc07c82ab0c3a0da41e8842d04060cac1978d7907fa31e47cd89bd18f90ff601f826701f10cbe814826716fa43ec59c432b807e03e4155861d098601547cd82671a6640fc63042eb9b0631a47898c78855703e401f80550556358c6969029054635846b2872505d6175c6a242eb9aca358c6b0872506d20f4421682030cb90aae01f80f90c9e47ca133c3d1043e0da432780c7065e0794378872f0b95070e8208e710b0a0d74747866f0c5906ee2b982ea81f303e46ae80f9007e06ec02a8d2b2052357c4de8d5a837706ec6ac80f9807e456407c803f0386130413391d9205238e45c2426781f2070c26091d922da03e40e18f3308ea2e0a0e1c0f903760aac6b140f981f2456401f40f9837603e46b181c316e618747cd82671aad070e01f86231c162dec6b3870d1ad503e601f9029065603e426183fd038613146b441c38c460a8c261803f1c722df421b83d3115630cc63e8007000610ec5dd82690406070a195c1bb04bb45b420740f98376015469682a322da358402a8d2d1a8a188c01f8b771aca10dc1e990df185a31dc003800308762ed407c8b08842310bc29441bb91de00fa0dbc62321ca3fec19882cc81a3185430990d0807f034400d8bed01a2187402a8cef1a1600fc1928d070c8e379468689bd1a11034630e801b007e06dc0dd864701a2082660482451809034601f80d1036e06ec81c82090c8e43f44278d63223e2ee2104c6471aca44242cf912283771874068803f003606ec5ff8c0710fa40e459389bf181506ee068803f0376191c43e8d491bca0a8c4498d4a837703447cd81bb16f6359c4df8d6a83770a8c0dd88931ad106ee151889303762df20dbc595007d034601f80d100aa1874192801b036e038c02a861d064a097469641b780aa21f469140d180aa00fc30e832500362fe402a803f16c634b46988d2f04262ef476d854505f62eaa01fc0d11a0a034400d8bed007e03443368cf8807f0344682801b01a22fb4068803f0c46342c6838f9b09e500fe31180d1007e015400d8cef17da342c0758d8f0546204c14240d1836e0344218411d885a3ac2068c0d10c46015400d850281a3034425b862300aa006c08e8bf917163e6c87e8c0a823b36ec311850d0aa608e42ce852f09860a8c71c8d691db607d410882090656047225bc62301a200fc02a84b7109a20c4507868f01d614443a888130c021b8225bc055175645b411c80eb102607d2068c0d1036f006c02a8d2b1aba300c30e81b681a30344218c5a30a26006c2188c09180e301447a8bfe886318742cd84b70861168e289801b0b46178c30e83e88b4718746c7859b8a6a10f46b48f331ad514d64258d4a8a27015400d8d3117f2348c7998d2e81a3188c02a801b01a2140e6958d5d180606de7cd82a31126357a068c03f0a06034400085030c46006c0db8f9b040e302a0dbc5030c4606dc29782a3000e144a297c9af1f3635aa289c8931f3635ac5878779186506de00381b681a3001c000801b01a2178c5e280eb18160b6c89d8bca81a31274311843d1f362c3c0688c328a07140c286c62300aa3e6c69689af1a65140e02a801b093a001c5fc8c250cfa034457f44f580460132279c4c51a1912f65cb91d883773e640dd8282807f45b401f44b7863a390a1c0c4370426022e7cc8e070cae022c20d435f96f22ddc3468f151d662daa0b7c43709e500fe01f805500360d7c1c085fb02de122c4b68d151a26343c6888e2f19f5122e24584a30ab22fd468f8eb31a05122e67e91d916b505be0b78cec8703006c245840e86bf00fc1af838119f10d7e00d835f09170eac2458c0b137e301a245c43d1ad635a42cd8d4a875710f45be435f8d1e01546958b630ee2348a01fc0550036079c1d5849d07c600fc20780bb003610f46b58c0b05460d7c1e98c32890b2df44d78b74881f01542078b628757015400d83ab03ce00fe02a801b1a1a342457c8d0b19de34145ac8bed086e0a8c86f83d3050a0a0c62b850d063a06ec01f841a875701541d58d651ac22ddc4df8d2c8757) (ReplayFast.packedGroup 6 0x17634b80b303d6003c47f8299052a465c1d1850705c6017404581f11ba50176283826900b9076e2508b770d2e076a045c697032200044e6808a8247007c0b581e102461a2c2cb41e1803e05ac0f08237024602cc0f582bf1b3a0aec3de83a304f612d434580b31dca0a9215fc1230d1602cc7728c0709820a9671c8d6884f7361c0f880c2846f048c223868b1dc9078600f816b0246078442a881f0d163aac101868b0d32420c30b82af0d32420c059801b036a049425a83ed07d610b41fd827b209e008c02841e1803e05ac10884a116ed048e11b81231ab235740f08d5b0d2212fc0598d5f041e3b6c81f8bb318ea38ec60187bf029a1b9c3a3816701261f9c0274237816608dc1318d6b1ef610cc6b342639c663e4425f851d1c72128c1f68f2d15821534181423782461a4403141e18d22048c05984a103c22dec5be847516e9084645e881f16f1048e0918d5d103e359a091c5b70245081623f8b0a82471a5c2cb881f04c608440598123003630bc6b48bb71b2a115418e808505f23912091c6971d56081440f82630422029401a801b0002022c04280b31ad22c2c19c855f07b223fc3818123046e0a943ff42118422300c4068d5a8423207c134800f180e07267be82a909923ea47eb81c904221a92134cc2f180e2eb458542638d2e08540edcee516f105ae00d801f193e076c654816b04c61ec46564263803605ac00b8239897e16a20fac647223d05ae00d8239006a329c0fa8cad02d61d3487184fd094a36bc0df85451872272c5eb42398036329c0b58b45086a006c88088ab0a8a30e41ad833a83eb006c25f8f2d195505ae00d8caf08ea32b40b58caa83e3055c1b241db8036327c00f81f100ce076c65341f1803632bc00d801f193e076c00d8ca70d2e005c32382fb00be25942a28cad1956147c61c41db8036076a0f0c21516ed06fe7598caa837b006c0e741918b020c1a0a2c14d0002001c0a2408b829a1b9c3a3808b055a3764149408b9ba6059c14c904d1e1d01560a68f8f009e025c07c402f80d2025436b8130803f00bc697801b003e005c389802f003e2eaa017c01b003e005c3fa8263003e00bc00d87f5002d00be00d801f002e00bc02a87f30036005c02a805901161c4c603408b8036005c02a8edb041e006c00b80b31ac235a44d784c52105015600d801701662ecc5dd890d176900be01780550036005c34b8ee50036005c0598d6900361d8c11c80591db607d4101831d067239142fc808505aa0c2c0de82d3038e054c0298135025e17543304055805e006c00b86971dca1232017c0590036005c5c58763101e2ee200fc02f003e01546918d2d0116000457f87a10ef62d8a045cd2b0166243469940558036327c00fc01f0116015207cc2291306379a045c6910aa901fe3c6816680ab01fc00fc69110b600bc02a808b000e000400f80b30c3e1a4477280f91ab5007e02c8691003606d47728b13186a30440e580f105ea007a07cc9af1ad1022e30f801b1f3632a465389af195d0156017800100aa1a4402c8ee51616359c2de8c0680ab1a4478a8059003632a46568bd7194e1314657402f80aa163c0174055800200bc02a80a3011502ee3df868f0b021964373814d1d4e385444581670262142c049807500ee183409340a38c8e146a045c02f00c2348c02a802f00c2006c033868f05f60ddc45b85450ace0dac27d87431a9627446344055805e018400d8055193a12845b0405580fe1a3c00d8b050f420152017c01b005e02cc78b8ca0805f00bc000807f1a8e083c77a8b04805f1d8c017808b0036028c07580851a5e2664699408b81160004003868f093a186c3bb84b51dca30bc5858d670f060642045c02f003603ac0428caf0036186c41882bf1d4e151405d808b194d02ee00d8caa81170ce41ee90de805f00bc04587631a45022e69180590002022c25080a38036327a045c01b16820c2447f8ada80ab0d145a1402f805e015203fc01b1941015600d868f194208545b5402f8d1e006c02c87630c361c243bb84d700aa000403f816910721d44238802f014601f4119801b03d6223c0f8407f8c3619fc202846b0c5218ec0df86d10ced015634791970fb222d423d403f8c9e219a00dc01b088600fa00dc07f0036300c0458055017600fa045c07f0036301c07c807f007e188400d8bff0866446400d8b27007e18845f685490426022c57240f980fe006c603807f003603e4602801b164e00fc782870d1815015602a801b00fe2fe205dc0bb03c21a1437487a50ea60a6479286da80ff00fc342826900fe18840f086e90ea61b6c16a832b1f36357a195c07f007e01541348d2b0c4240147008d04857f144450741e19e7a1884301846d036607843e64269817601fc01f8621200a0cbc134803f0c420cac34487c9057e0bac29a432f80fe09a401f862110621a1437489e90f4a2704271432b8656352c6b48eb31ac90cae15f8d091a0e3acc67c42eb9e4e35a215fc03f05571884425426980aa34cc01f862104d234b44d78a011c7109a601f80551a5e1d8c0b58d2281773c3401f407f817601fc6a1826910c23562134c03f0c42363c6af8d5b11de2dd402a8d2b137e341203fc269007e435405d82ab04d200fc1af816f00fe3ac40b58d6080ff01fc67c42ab84d200fc3108d8e84d302ec01f862105564464134801b057e)) (q (ReplayFast.packedGroup 6 0xadc2a343ab97d23c4a1ccc2c70c550e2e30e884a87071c944c6428f8d2218e20efc14d056e077c0d885a103660c64301834f09960a3a10cc135043204ba1c0c2851a45017613f805c85df005416f82ef0d22366c440829686ef05346c385a10a7613c42f985ff0ade1d9406c823e86cb1a1483083bf216e387439f435f8c321ef415d8dcf07e50c261078927003d099634b8265177224b41af4265976e0c245ce827f003e1a5c1328119174d099634c8309173a006c00b827f003e09945dd8ba7175e1c948c9829102c62c62184c3090029010e10b804286bf0d6c5ce827f003e2e9a1adc03700290d16132801b173a1a24444805f09550cbe21e801e8657094c51543118b12164a126c62301a23fec8728841049a0b32184c2df05de231c4408e4484cb09942f1801484cb0c1c349832b06223c5c5cd826506122e7a132c57f04ca1c5a079c64501e6417a188c3070d260c442e08b9a86230c1c188860f173d0c46183831086570cac183869917463e6a195c307226a2e7c188c69306133c9c5d04307803602cc00b4303866645e217ccd8f1abd0bd61028cbe85e3336c8118cde85c70c5418c81b080230044422893283ab188476a81d508d9092e1a082b30bf1043e229905b049615d4100408988a6416c12585750bcd01b607b857307c2022430288490336125401980e900da043a044c0f701120b943b440bd81ee1da405e86f305c6149a0cbc167203e065a172c69707c214c48e6803285a72c1402c8ae4857f259415f8c7c82a33b042c08e8908ce08fc0a8845a857f20643c080f6855f46a42ab8fdc854b337410b8b5084f7333410b8b4c80cf006c0334269935a332a132c69304ca242425842658d2612c4788890b1015098e3498265095d0946326801b0166005c37b82511956461410884330e9a3e5c33c423784fe007a118cea91e5237a20c7c3d1031e0da2108c01b194202cc6a542058036325c0598d0c83e33e6c31080f283c3138430c870f024907361b5887f09b605a43b4888a82df083c66e416b8d221abc059801b010a357c08c8d4302d635640b78b7505ae27fc601416f8d2204646a191931ab6439c7ea416b8d2204646a180b31abe192482f8d5b1faa1c940b18b7505ae41ac6014163887e085c32e40bd8a161fea036c69103260bf41a0898b0c921efc05e84670d050176036805d0d22007c682885b0326191c67c8fc302c609146834163816634340c98fc31a121a4442d8cf902c6028c29141639a12006c5ac888f087e3d7471d82990c562fb2036c05d01661a4400d841500da1abc042839f02d605bc39b81cd04c622ac7ca84330982359c0b18c06839b19247ca84b5039a130c0edce831a91073639b8691039a2ffa0b7c6910d5e105400d8085073e076c2ad88ab1f2a12d40b791010982179459341db8d221abc20a801b010a156c455816f178207268808b7a82df05bc5b5416b882a006c348806d0d5e021402e81db03c207240b5864920be0abc49a41c983c2105400d86910d5e02140b5841500361a4435780850c9202cc2db905f0f3e0b5c49a908305c609a414b800f00020c740e48291178a230460541e1873e105400d86910d5e021432480b31a8a352c82f855f127624d46a48d4705c61c948bf829683b70174036839f082a006c34886af010a02cc0ed8415042244548808b7683b7352c5b5855f02de106a0e6c2e50b860f2a0b5c0b31aca437c2198d6082c70b943de406d80ba02cc00f806d02c633e46868d090ab210cc7968d8b1d6212d468585e517d9058e0368691003e0c4467c406d80ba007c02c806d17da02cc686855902c62ef46858ef713d1058e0598b591a1a1c34684406d8d22186c02c805d0166007c0368d071a1a2fb468481630eee342c25a807b8552403a036c01f00b20f8c02e801b1a0e2fb444781a5055201ea02ec691003e006c00b805d02d6325c35786490f660944850837f1b7a0c740368737069a059c17186f10db61d0c0f7849d196630ec382406d8036005c036846f194d05ae02e849d0036005c348801f082a05ac0e686af0e6e1ecc12881192142021417282231b7a0c741a68cb102ce0b8c37886db0e861c14220416b882a127400d80170d22073435786490f660944850808506fe36f46588df900db08c433a405d803e017400d8017192e00042a88ca680bb006c00b869100ba01b464d86af04a2046461e8dbd194632d41b78cb680db1a4400d8415039a192408c837905ae464c49d893505c6465c14c8ca10c1232aa02ec691003601b402e8b4880db05ac00d869100d9073600d8c9682d7006c5a2406d8ee2325c08c8ca080bb105400b8c9b0d5e094408c8c3d1b7a328c6589100803f007c02e806d02d6191c12d416b80da05ac059805d1a6634b4192811b0399048e6c58d3080db0174695816b003e16fc02e8d2b02d602cc699801f1a62247c697405d82d6007c091806d00b9022e5c9800315c101b63d8806d1db6083c32382452106064a036c06d00361a44323808b0c2e12fc77290828117191c4b7880308de0a42036c4a103262de430c820f16f63b6c11c8b18808710fc036804280bb048c0b5805d003d018e23782490ce901760ed87b100ba064c309806280bb1a5c7558ee5040601741028d95063a17e472280a30616006c169838705e2022c1c580531d2a0daa045c2691619) (q (ReplayFast.packedGroup 6 0x3206dc78b0fca123c33b40d39eb601546c383850b2615ac2bb8a27029a00040018021020e013c0b48ac7092602ec24d80cb22b60ea433b40cb916619da05dc3610431015613f840500aa032c11e80bb019f336400f8d04817702ec065c14d01960d5c20980cf22b6175484985e7043a088c03a8905075e100c0b340cb880a032c06d83c3079a0acc35d83431eee036420040cb80aa10140ef827f0196336400f8c991a2233ec68780b3085e107468a40cb81961a2c06982ba8197032c6c385a104e60ddc29d85f30bfe112c00081130849032e072814d055a0acc065828d00d205f4026804f02ce09dc17d842100c5032e0658e1522b6175404f8d9881970acc156827f0196007c1a78167086210b46858d07204633e2065c0e504f210140ef814d0196456c35d8131063a0d3c2bd830f002e037c15d837719be0a641568167086210b4144842319a6408c6734423841e229c66242bb829a0aec6c3843d09ce1834027430f829a04c42b780e50002001c14685a11ba609cc1878d9c851b456c1a7814d02621aec156816708623c3c04986270a5a01f2139cd8709d21682065c14d04e6361c2d0853b01960ddc27880690896013a065c14d0d161ef421e812d01960132139c2ad05660aec1468a2704e619547c78069089613c42fa85390a6e027c211816722c616ec01187d6884709cc32a828d144e0aec7c7844b09e214dc29c845a84e70a3451382bb0566077c11480cb086209cc13b856f0baa10ac278428d83be0acc156814d01b21fa413e822901960f1c13982771f7a0864000808d0c8509f606c814d0caa0fac03489851b960f1c7d14279829a151470a813106860d3c06d828d0caa3e3c211844b00d2037c21e82ad0576059c04b827904fa11c451380d91392372a238c4f10a7214dc321443d9b0e1684149853b0f2510ae39c85390c85108e14686551f1e12542a28e150686036c1a7814d026211442f985fd0b5a289c21e843a851b151470a834301b605340988f0900aa101413f828d19b2108c00f842b1a22345467d8d0f083b0a6415d8e2f1a250a362a2805d01970bec70a83430406036c18e814d02623c2420280df01960a6415d8cdf051307cc6608cc5198638bc65e40cb8b420a4c06980ca81bf1a2c146837681b7015420281df029a016466c844908f501563488054813708a40264055813601542d0814d0dce1d1c149830f02cd026e3488055052610c421683d51b0e168429d814d0f26037c0268dd304da09dc3c584190a8a11740988001005619da02ac415029a0ab4159809b01b61d1c0b380550861036e34a828d082d01561e3809b00aa02e420a814d01b617f430285f5020614fc14481891e1e1e5413b845107ee01dc3088674851317d42fe8e3f14d5036e02a80b9029a3c8c09880db000205dc73040db855a015405c84151e46053409880db01b205340988e151cc208fc72f90be81b71fa46f5409b80aa02e415982ad029a1a5c8d687470a8a059c6d9843080ab0acc156814d00aa1a5c3a381670862289c26d84df096a101406d8299082a077c228809b009a080c0d28c8d1e5a324a02aca2705660ab420a81df029a033c23f82890002000c20e8417051a0d3c02a816708e2025c1f7804d04e600ca23fc0cf0566077c2d684751f1d0a265138415051211c415982ad029a139412f8169016a05fc20b8131069e17440b380931e1e09b403e447185760acc156814d084613c43a3860502ce0abe2288430851310540678a2705760acc0ef814d055e13c4238828908f7014c23ac43104510a26513814d07e211340b4817b22b604c414485cf01d911c6202800c88df38e466242af882a289c0a6860509ca244a06dc415029a016415784230dce1d1c21782ad0576059c21880db144e16b427884698c0a114222dc27904fa190a223c5fd0bea11062c3823e81b70abc20a80db085d10f60a680d90261036e05c805908461b9c0a68747055a059c21880db1c8211042f985fd0b4e10f2220c14d00b2108c3a384510bee18142c3843d8262036421dc43b0311036e05c814d051238548ad85a70baa036c2288ebb0c0a10ee0008e6088630534218442f829a016421187470dce0a4c2d0830f02ce10bc218c04f04ea3e3a217c14d00b2033c211842b026238746c385a5217e161a215c2930b420c3c6c3853b052a077c06d8dcb0002397c02a90bf0195108e0a686950d16105c146834f1b0e168429d84f10be617fc2d285ad0eca3bc40274417829a38548ad85d50b0e17f42d285a7144e013c06c80211cc1033e0a680cf06ae104c8ad85d50b0e16942d38a271b0e3e3c18a82b3043a105c0b3861509363d9a157c05904fe007c11e8cf9103e0aba207c9b900190abe11e827f003e342211ec697029a1d1c157823c880b077c22940bb817606421fecf2d19b105166c38a27062a051411d8ddf06fa2712188c61d06210fce1228cde87d7008432a41ff899a33720d5c649201a07fc1a3882082af055c1e683c30c060b0c27a81aa81ff08ec0a68d87144e0f0c1be890f01fe08621f0ce3119b90bde0a684cb05ee0c3c18585a087bb36ec66743cb99ba38c4647420d841a1fb2157c6e709f20d5c15684231389092e12588230c9e11a43b489bb02ce087415742e38d2a3d420fdc2e31b950586311835702c207ec20b43bf9d3e07bc5ce40dd81ba) (ReplayFast.packedGroup 6 0x16240188029082e0d841e39163029a164c1c485f71d2210b42a2801b09de01bc005808c80df106c66c403180520534017803100de01d4275809f22b604c41ae83530b0e17dc0658031013e0534098854500b200bc2298cd91b66053404f8131005e00c403a84eb0052456c1ae85870ba617442fb806f00a63a44001808e813f00c403a84ef00de01540a6809f0006002c06c817b0b4220440b6844d044208745368ddf009e029c18b8994813f01bc018802f0052053438f841706a622ec2fb809f01973694311884308c6443a04fc06f005e00a4018871f082e22ec2ef85db068e0ecc03a84ef00aa114c17b808f013e0b2c13e85a0813f01bc014802f082e0d1c0a683d5130a3834204408f80de00a4017871f082e07e40654075806201545138d87062a01d406c87e904fa02bc7398223047501d65138d87062a456c1a3835311e101be018802f00520534000800700de023c098807513aa13ac730408f805e00a4018806f082e0d1c00380af029a097c02a817f00d220446d2823a80eb01d4014806f005e105c0a681310b0e17442e987b303f219e203ac02f005201bc20b81f713c901be747835d00ea456a018c02f00520534018808f144e168404f871f1d1e0d241ae82431c2a456c160857100de13c4234804e813f023c2d08a27005e01540a6809f01c2056c1a38353021217f42d685a509da3e3c218813114c2059c18b8156821300bc0848f8f01a61142084c02f011e289c070815b06a60d1c2d08029029a08740b382c109e218144ea845102620416034804e81c3027c0478a27006200bc014814d13620cfc220409f811e16845138031005e00a40a680010662105c1a9809d088e13c41608167043a074a04ec5f30b4a08fa047c02f0052023c00083eb020a1f2c19880e1082d023e018802f00520534047871f067e08fc2c389d513623982047c1110446087401780291ed6023c0848158811f3dac0968031013e044410e808f124600bc014814d1cc2056c0fc81f702ae04c42d285870ba202720abc031029a39840bf815682b700a470a915b0b4a281a0acc9d502ce0d4c70a415780d2013c07f8a6f02d2124c3214111806200bc0a68f8f01a60442096c031005e05341108f8f01a60fac088c45101ff17f42d68e60813f05342298009231e08841f589848063027c0188003005e00a40a68a270b4203fc10e822302ce0b0400389b1122a13c207fca27005e3e3c06985ad08a1027e0188101013e0d1c478409f81b2456a018c353049d00be014814d0c9e00bc0188e150262194c6e1909f074e0d1c224844b0bbe05a48dc818923ce09cc14c8737130a051410181a5002d00c601781750c9e15ec018809f025a3f741008a31205e088c48283af02ce005407f8003144e168429e873914da0c5c30687d7076d00c62bd856f005e193c0148055029a20cc01880030a7a211c30691e7022e040c13980ed061605641654031805e00c48d48221002a00348ad864f106600c48d4821d005e088400b82031bc2102204cc7990e7200ca018d15b06a60c7432788330af600bc02a814d03ee19547c78271085a1124306881702ce045c083840905320c5c2a18380805f05d43278029029a0004003853d005e189c018915b013201ac0fb804c81331e3c8d4403180ea3ef42f3402f805e04c2014c055029a00a430785810322273470a813100020e9c502802f80ee370a014c055029a00a426d84d509c200c40008007005e01340888e1506fe02642c981f1017102660a6802909b61354018802f009e02640bf8169092601d403b90ae8223053401484db09aa00c4017809902fa013400480070002138425484a71f7a428402a82f7029a02e430182bd0b42248c36e40b98ada162a04cc14d0052136c26a8031005e013c0268007000201548ad8d9702620f0403e81f7074a2812018c02909aa136c0a680310172013c04c89e2819707dc33c40b98222032c01880030ac600a426d84df0f32055c05c802b08a212241ba40df8786415205cc4e109aa01540a6915b02620dfc2bb819b01be087420480b90315055e02a815722b60dfc1d281f706c1055e85f8904822300a426a84db01a6278a06dc3170c81032e018802909b605340658f8f01a613d428240cb8062055c00185630052138426a84db00aa05341108311017615dc0b48099009e1c2c0cd849301b6456c48280cb0316168206dc3a912a500c601885630052135426d84df00aa0534006833f02d2034c088801b19b208941108227062215140a2915b06c20e941d480da828b03640bc89670b41044601484d509b6137c0a68031067e05a4069800d0ac6138402a80ff0b4206346ef831714c2239433f804f014e190a07fc055020203648ad837f01be038610e852a81bf0dfc82a83608063002c00280150ac600a427084d509b6137c02a814d067e05a406982210061034e32a84951f1d023600a847d00aa0534018c22701760f1426582530a32374a014c055011a051407f8a270062038434491cd0222361c18a8029209d02360468d87029a08846d2898f058603447c7824d02b623e2046cd87144e0c540a6808d0caa3e3c13e8495026215dc2b5816910ea1142046cd87144e0c5402a80d301be00240a28007011a29b40d480290c81037e6c38a27062a053406f8015034e180c26581138936071206fc0d31f6a))))) (q (q (q (ReplayFast.packedGroup 6 0x947c78023005201542fe85f5118a01dc4ea844900ea00848ad806f144e139c0c6802b2372458a037c02122b6009403788c4804301d40268025118a1954011803100aa15941be885105960f1c27391630042289a03ac8c500ea01de026803100aa38541be859280eb23140148055004a01347c786550062189c4ea8421138a01ac4cd8850809b00940698f8f009a169c2c2845100ea01342be802501a6008c02a800710222714057834b047501d60128f8f085a008c229804d0b0a0c1c76f8cd8809b053409880631c2a0d2c012804d00ea008c0128f8f00c6015427783f107de0b2c18980da80c700940698f8f0caa361c2d088c50b5a0fac0b4817f02f602841ea8dca809b05340988025009a018c03aca2700df0c5413e40639c2a0d541a5814d026200940698f8f004601542d680630596139c0b484510bbe39c2031c0251f1e16b401483d50582458c27885f5237101360a68131004a01a432a4025804600c406f802480930004723402b878a0f0c011802900aa0b2c1394025806201540a68025005608641bf83610d660134024842d004a008c2298055029a00ac10c837f00620d8418383e719b2106c2a28131047e177c04d827700dd01360128023029a00ac10c837f006211d2015c025000600ac026890f00e901360118031009a008c2298077005600c401283e700aa0534165816723ce10c413b817b0c1a000c0a6806302d226c406c8a2680c717fc244806f006200a402a806280ef00ac03ac0d90b41018e2c385928057456c1bf8031004600ac026c3d5045100ae012802308a601548ad837f00620d84183814d0262161466c854502ce09d43c54025800e00941c28001004600c402a814d0056456c50280b5009a097c0578811047501360a6802b026200c4000805522b628142b88029004a01340008605012a398402784f109120b0403c807c809b053401581310062000402a915b140a15c42c28063004900ae000814d005603fc082402b82fe00a4012814d0056013421d816904be0254278804f05821224249807900df191433a404d8056013400080250c0a018e011803100aa053405c8983015e0aba015c17f0052008c02a8025070a00c40a685930b0e01a40278421130609dc03140258002008c018814d000e374c1ea83cd0451008e018802900aa05340118001004a3854098817d02ee2814194802b044a180c70882bd0b4223146ea8e5709e201a42d6804e8057009470a814d004604c40be8031000201540bb8a0506960ca40148f8f1e1e263c07f8167057a09ca012c02b0046006c2a280251f1e10b4004806e804b00942ea915b063a15f42fa802b0046000400d8031005205341018009000e336473084b503e611bc6604025804600040a680250bfa16940038e60804b01dc7c7802300ea024c012802b0052161c0b488c5057a07b425c860280ef008c03a8093004a00ac00080290b4e377405585870b123ffc26e4075804a00ac0118001029a013c2d3808f08a100960118001005205342ff860504be025402780070912398401284f10b4237548aa402b8046053403a857b005611140b8402b80ea15bc01581690586231203ac023006201540a681310622013603b8e708057008c2b78169206e008c462858500520af43138421004a024c035806902ce266c8ad4025829a013401182bd0c0605f424d807c804700c40148055029a01d40118025009a013c11385930b4e0234228802b0af639543068273020e069c04c8a26811b169c2fb84450b0d00ae0a68025009e00c402a8023009a089c2c985a7044a01d4228857b0c1a045c0158103028a16848ad83ff01d900ae0a68025009a00c402a8023044e003405d83c50996374c0d38112804b00ac012802300aa00c418885a7092a01d4228402b804a1e644c78495004601d4018802900aa05341bb82c30056002c00280bb078e0282015c025006201540118799131e01d401483770586164c21086270056000c40b87d0805700943cc8e49001900960118031005201547c78431044e164c01280a10bfe17dc45b8586804b00c402a80231f1e089c2c980750052053400180051caa008405d82f7144e027427885390e4e1b7c1d4818680470534046802b009e008c012402b811a000c0a6802b0be6169c11f402b812e0894046814d1caa01d40148273057a180c0f6849b1c2a456c8a7870b00560dd42284025812e0234001814d1caa01d40148021004a289c2d0809d09e214e40d48640812f0234001814d0caa3e3c06983eb03c6008c04b8a27035e07b404e914f1bb9023603a814d011a027c2fe86051d22029c11f858508a1029e0a6809f0c0a3a442fe8103014e479c7fb82570caa443c0d78ddd0e82161438b409f811a053404f80a704ae3e3c06981690b5a169c513827d0261029e08082bd0b41027e03a8029029a398411f85a509e20b1c8aa85a10632374a046c075029a15f409885df1ce20cfa03ac14d0c46162403a808d089e023c2fa857d1c2a04c41aa817b03f6168415e860302ce03ec236408f829a023c4088169144e040c0a0408f889a013c24c85cc811b188c2c4886305720d5470a85710afa101c1fb89ab07e901d63118589006201542c98075108e15ec0ca40758a0201543118589006200a42c983890bee151400d814d1d2210b403a8141001601ba03ac0550c46) (ReplayFast.packedGroup 6 0x1a2402486970bce0d8c1d383c5203a06ec07d82cb09fe107c3d380c28093008c044800d0056012c11181bb1042183408084d5017d011618d87690f4612ca015c0210c1e193c0fe8ecd005624940288897088a208c34b876904960c6c006402b80d6205c0394023804602240248ccb0056193c01180890092332c47380230112029c668804516a6012466580dd093e2f94673882b19c2040e8358cde814f008c04480450209021e27b82cf010e37c2024c27f004602240228b530c9e0124868849f223209a2024c0230112193c30e849f0c3209a2022c023011201145f280490056332a024c0230092127c044804517ca339c327827f04d213340818cd08093008c044804919a2339c0228be5014e193c30e83db04063b5c31583fb034e196c33d863e818f17cc2fb857b1f0901260118089008a2f9431180c7001e09bc665804902e6313a063c02301122bd40008500814f008c0448ce7085a10fc1b48cd0808b031c01180a7011207bc5ce849f19ce313c09d818f19a210fc02240c780460224053849f014a339c0e1826703ce0eac66840a7804602246738217014e39ec66540a780460224673864f014e199462740a7842e35e47ae843f055233447778cde80470224053864f11ce337c73580230872333a011c023198e04cc66f8023199a031c08781ef0c361e1c7cd842d0892338413d813e818f042c053ccc90047193c084861d21a2031c5a88023014e0f4410183d7077e2bca011c64f0212031c66e80231d6209145f18cdf1b42009a063c64f021210b41b49113014f193c86581090c9e334c30e902907b6338410f80a7189226f4063846117c10426084810f83de005a084c64f027a432a082c20b16a5040e3278eee81ff440466c40838ec63c0466f403d81060c0401e84df075a15cc0a388750b96066421340fb8c92065a056c525015903be8af801e81cb0f0c1a840c78c92031a070c287003d037e860801e81b743f400f40d98c92043a069c01b19b1034600482ee8197015c00b40c58d16337a05dc13d1276337a05cc2031ffe06aa05ac453191d02c67bc8c96815f32a400d8cda8157005c0f78c9680ff01fc66940a7866e1574221869f19bd0286306884880ff083c7ce8cc71cfa0d6466b402799ba312c67081e5013e2d44101821b043e01fc66480a1004e188c2d78cce81430a6441740278362071c0f28ce1013e087c5a88ded0a1e009c0778af30a2e001c1308b9c80ff0adc6f6807f1ca609ba03fc98b00fd027e6258cdd013e33647ee84292351027e0508cdf014e0c7419b809e814f028466f898f04060b1c30e81f3197e43944cf8b508143157c453861d06720cdc65f8cc922de09ba04fc7bd1991016e6708cdd082a016c65f8213086a106422e865b0cf619141cd867480b7336421a80350836151402d8cdb11563dec6258ce10bba3a3c3fb835d17c609b409b8135075e053c0b384612171016e3478cd9086a00d466e805b1e4e336a02dc41b0a8a22ac7bd8c4b19c21fdc1ae87a9026a0e341c790d500b5027634b8001013a33747728551197d027666c80990ec61dec66f8cd90d32018c65f869701373b9466e406399be0374647809b173a1a5c0ce809d01420a64031809f183a000c39b86c7052e0d340b382ad0b56287204fc379173a02746708697033a0284625855f013d0286010875e813f2e746258d91063a1b1c722409d86f2338434b829509f20c74625809d1182307204ec697052a0d0414983a305c223c204dc00115e61a5c04d8be3013a333c0038c1d0f0612d430d8776813b026c5f184c91e5a337204dc0c50133333c40f8cdc80df337c0378c8f12723322037c0d10442026404d8ccf0c4637a48978ffb10823384166806f070e3e3204dccdd01a23c9a04cccdd01a200840db8f27199d025e3b18cdf0f06461c647829905460eec664408f896a130c64784c9199e39d4216862319b633741b982030cba1c946c78ce0811b006c10881bd194d01160228041040602047248af480f30c747ab87c0805f07ac010802f19c203942c2864b1992091466f8621131e45543438e4322920ef2017c02116a23374109802f05320b1c7178cde805f00842d78b508047008c03c8be30c163324017820316a210fc24e839905e101e6011807116a1008e011803f864e337a011c02317c6047401f8cbf006e3324310904100ef212c670402f9fba0c7466e80770c42337c25f828505462f8c0178f1316a101de32783da80eb2bfc1d88c2480df437c6254063870a0df47f640559a123d745ac404d81e202c2024c3d715ea188c0248b531cc6330402681b3053220bc675864d07b501363118e631982080c0268cd906d210b41df404d8c46398c6608ce7086e437c7058cea809301241018221124e3302024c62303660a644688cc1225e20bc67540318c42398a015c39319d60e7c668802b0f62337a015c6ff05ae127c6738b5300531c940b14025803e3322010c0550062009432a80d3009a008401485a100c60fac8ad8857014200ac1e28048805700a401285a107d619540a6806301a60154018804d22b6215c0508007140900a6010804d004a034c7c786550062015403b85a702d217548ad856510a20f1c01483eb00920282014c055009a00940108f8f00ee034c2d38169006217548ad80230aca0df41658a270af613bc2284021809a)) (q (ReplayFast.packedGroup 6 0x12e006801b0096329a035c02900c601bc01d806b00da07bc025406f84ca2eaa01dc613007501b6035806d0f66080c324893b0232352471d8bfe80db1ecc101806b00da192430b90831c76301a036c06b0c92185c3d9820300c6207c8428e3b17f101ae3248063001a006c00b8c9f03de0f246538cab103e3282031c00d0036018c3478119194232ac00b80010aa2067a031c03b0c2204f4006801b0052186c30c80630f66080c77a895880c72ee45d78bb70522253458c40298d1e018c014800d0036032c44186491b8a24ec03788f30f3e40c2031c68f023201ac031868f005210540068057060e006c6e286af010a01b46a38d69185e22f44608b79063a423449a406d801a006c01484150d1e1abc0428dc50196015c3cf82350422157c6c8831d1c0a423414c893512d101ae34780290076186c4ad40638052015c074803b0c36348c3cf8d2e805301ac327893b00da00340148057060e1a3c82f8ee300e6018c6188c2f02923092031c00d00ae0c1c014806d00e601ac7da80e9096a42146978d2307da10fc0318b6280e70c8c699406d80d6193c82e868f00d6193c49d800d0036032c036806f827a3522036c06b1b8e193c49d827f001a006c0658029027a23cc61890830d563ed405184b51e262dea035c029001a015c183801b019630ac6af868f01d23ed46e28d2b096a356c7ea872505421a9a014c00d00ae0c1c00d80cb00da00a46af910b009500a6036800d00ae0c1c00d80cb0bd6184c07e806f00e6020c699908500d634bc0148b628107003400d80cb0c9e015c183910b027a24ec6b5407380ae0c1c6a5910b1a4501be3278ee280db01b4006801b01960214324868f1b8a0cb47ea88ad1a5501b60068057060e193c037806d0d2e17c440c8823057e0c742a2893b0ac231e2037c64f001a0b6c82f800d0036032c309811b00be3a5c63d406d93c23182035c00d0036032c885804b01fa00ec84280638146003400d80cb17f241ac697404b801a05ac695404981662eec059820501de30ca022c88b0a222162006c0d9001900ae7e481830965009e3118840801b00ac0068133199d00360228be3004e336c006804919b101160068cd90096333c022800d19b2018c62580271156336a031c0630096333c0108b51001a336421a806b191e0a94315406b80c6012c667800d19b200845a884350056263c101862a80c700ac14c82c1058e323c82681aa809700ac006872b1c9e13bc248804b0042426c22b85b5026202fc06182c10fd1012e0138cdb0056393c216800d00c63362015c00d19b200ac5a8804b086e3372025c00d19b2009c66d804b00c722ac625404b804e336c66f802b16a2018c2618be3096a01ac3fb835d1d1e012c09780bf01860ebc3ca406b801a3364013806b19b5018e0068cd9004e336c031806b9ef63382031c02719b6003466c88ab189600ac5a887f706ba012c79b81348097080c79d402b99be009c66d800d19b200ac667803d189600845f180499d6201162198cdc807b2f0466c402b804e336c66f800d19b200ac664882b19c215645de8be300420904625402b99be00ac324813d191d00ae0138cdb001a33643118221225e338471c84c317c6008404f4027801a3364013876300562d44031806e805700d4013802b0d2e00f4311853307761ddc5f18299056212d40b08d83189500f60158697001a33640138cdd086e00f45f18edf1b5100f666e8c8f0106009a015ccc9004e1d8c66f802b0c2a184c34980bb191e00f45ce80010192001c5798be3183a023c04b403d804e015c2328af319c2003466c8cdd086e437c74f80b9189500ae08c8027801a3364667802716a200ac12e8cde804f33740228026805700ac5f18ccf099200f2022cccf001a33640228047917a2d42022c00d19b224bc0314033a202157c02d402b999e00ac5a8803d096a00cc2a28e5c807b00348ec8cd88067333c0158b51001a03fa015c02b004e3372015c00d19b203d40314027801a3364667893d00dd008e2e08bde801b008c0308089199e008c044800d0d2e009c02f8cde804f00ac013800c805707bc04480230066003440c831d0a8a183c6708b9d01d236440a48c1e801b008c00680890c1e3384327802b199a2f7c8f98e830206322a015c023011200ac01180330b020034044860f19c2193c01e8bc7066e47cc6c08bd4807b008c01985810112183c670803d0e4a43ec628403d8546175a015c58f19bd009e04480230c1e3384327896502923142006c02300661604044802b0aa22e74006803d0c1e009c5a88ccf191e33747d88af28067008c32780cc805702240068023000200cc327802b007a183c670806d10920734233909f0926151482f86710c3a19d43a180170ed620841ef80451fba080c3db80c3096a138466f81a505422d346668f13198d011618e87048067000c000803d0c9e031c0a8402b8006000401e85f502a20772006c0230b1e0114011860f001a0004010864f0056135405f80c1070e00cc0fe8ecd112e0b944dd83b4806700ac011804705ca29842088032805700ac011404580460034083802b83760282006c02100460224015821d0446011485491890092003434785151f6a02dc02580ed203a0b9a025c6530ae606043b94049a06e01162a88023011200ac025844b088a088c10e860f03ca0084327800d008a) (q (ReplayFast.packedGroup 6 0x1a3c003802b008e01fa04bc01500520282023c68f000e00ac0198015003e336400a80070066011a015c033002a00ac00f809d100a3362015c033005200aa03fc015005201fc34780150052017404b402b81c233b200ac00901860054015826b08b100ae00a81d90186005401581c504a6091c30e84868057002c061802b01a21a3c00a861d03b23d4424090d88187002400a800b006603440618d2f00de2d8c0778623064a22bc69540ef801600cc068800500522d8c6778aff1a5e01bc691843f0cad03b67ff82cc818700a406880c281cf160440940e1805233d47938cf081bf165466c40dd9cfa0212061c0c319dd0366344805f00d5033600380328187002c019c03308a6030c30e81d908b2417c240826b065611b2015c40b0055030e019845303b21874014845903623fd414c8e210a120a0a05bca2b20a21162047c61d0c363282019c0b70066023c16d80c3019a00a489f8e971a15033605b8033011e030c06f80ef019a128459c854f1631033607780df003609fc066802107a6163c35540cd919623fc150858f18f5030e00d8029192e005c17d858101be30e2047c029197e00cc3078ce1066a023c647816f03e5023e0148cbf0066183c1c58ce08067030c0478cd9019a323c06c803318962d4406e8ce1040e0b7466740dd96a200a47ad858319ba3db418e861d0e6204d2019cb51098e00cc66740d9811e033464780c319b2337406c8c4b0d1e3c9c2638cce81b3023c0668c8f018600845f180d919c20cd44258fa50c42337a06cc08f19b203346478cdd0d263c9c1ee40cd8186023c0668ce10056337c6c088a5063a312c2c1833a819b030c04783351b0200ac66f408f818602dc00d82db019a023c06f808500423804063c0b30bda302a047c01b0186329c05b82db1c02031c6578ed10d262f5c0de808e819b02dc16d801b018638040638ed1115a2f5c6538b45195e023c3498770818f006c06380b3005632b2063c02b1ad5030e0148cbf0052006c64b80b7005622b468540c18fde2f9a05fc01b0c3a212c05dc5e319c102e60ec861d0f6902de0148c21016e307400d8c1b01660cbc61940b788a618740148c21016e307400d8c1b016630cc4518c2e816f02dc0048b92816f00a461080571f3630bc61983351146005c00d8f5903b23072047cc8f00b23282046c61909a61a243b185150dd2125c0f086dd061a07a41e782c909b21afa035c02b00163c34310801b00921d8c0148ce100d6331c4258cbc80d7034c49e801b19b901262db802b80560124035808d011e00dc22982370d121a64793908319260a3c1b286e905320ad40d181c70ec1023e0468037011a01ac11b86890ec600a4229806d1dca334a046c08d0c42023c024808d00361a243b18825011a01ac310801b1e1a01da046c02b009201ac05b80171836327c0468caf066a227405c408d802e1a243b186f7011a02e60048c8e816f02dc059814b08a602ec66440b7816e1a2422980b9065e0baa05cccc9017202ee1f08be2817300840ff8b50816f1d8c69189fb0ec602cc2298cce813b007c663406b813a01ac014809f80ba32fa035c09d00d6027c0f08029014e32fc610898917d9029e0148cee813b114c035c621005601ac047801b19c2160c0f8406b803601243448763005201ac2f78cbc80d71bdc0ec862100d5023e6c781d900d722240928537209d012604e804900d6336400f8ca7185602cc16d8e011abd01ae2298049806e18846c78d5f055634aa015c049003601ac0158763199e1a24047402b801200aa035c02b0092006c0048cd880570124310801b0d1200a401580a719b231d45d98c2b1a0a0be46c78165067200141ad82d101ce2c1c086806b1805029e344802b0092188401480a71b1e0d6c4098345017602dc68688c118ad02de310800501ce02ec014881305a202dc7218c60816f1a2408680b9016d02ee344876312e502e6344876302ca21cc0788992816f2f1422a8c0a814f012400d8b9d18963074014801b197e115471a8ce08143025c65e406b81e221ca024c06b002a02140148049197e0bd4610910b01330174677404980d6005401480850ec60124012801f0132033a044c029010700946774049802a00a40248cbf05ea442c6104049802a1a243b18049010625446674083802a005c04482db061230ba024c333002a005c344876301060124044c08f19b101260148e010091020e0708cce80d70024042806b0106022434481cf194d027e0148c9681131a24014808903ad02760148d04812f00a42f78cd881131a240448cd9100a1a641998f9d2106417c7cd86e919c2157c46c408f9e4e3372044c30901be30ba041c06b010a1d8c0418c9d191a306416d876300523a2c64a40838ec601ac04280830112331c493820f19a502263b1830901be30a2041c02919f101ae04287630052114c035806d00e601fe02e8cbc80e709fc00f807e80db323411b8c9480d7114c3b1806b04fe01b4023c01f008d01b6014881f1a1101ae13f8029019d011e647809d008e333a031cbc500b2309a01dc95d186100a6006802900c601bc01d801b00d601640008551009601b464f8ca105ae1dc45a2406d80c60034014806f00d600042a8804b00b21ecc101803b003602cc03686af010a3bd45878b0505ae157c8808adc80db0034014806300de1ecc1018ef515fd) (ReplayFast.packedGroup 6 0x3416c8cbe807300cc0118059005600145a8800d041a32fa019c02b000a016464783d7005700ac229802323160b0c22c8059001a388451581d90016188c3dd82770c7a1b343688d4d04b20f1c004845f0eda0adc01c80a510b63e6c33b873d10a211cc2e885df0be63a8c09b815f006500e63118059001a13bc4a140338026204c88a898112222634498896b119e217c443839d060a00e43ff402b806600ac02c800d005232ea015c059006600ac64788bf004900ce0158059230a33840168207191d00b60068cbe8057008c02c8b510c360164006802b1f3617a466f802d19760a847ae8cc2805b016400680288057016430d8f9b19c228241068024804700ac011801708a6016430d8021001a3e6c1058ce1010a32fc4cc8cdc804700ac01080230ef60212011c02b08a60164011877b19b1008e02c802b08a600cc2168e2d096a186c0528f9b19c200b481f8013001a008c742849e8067186c015845300b23e6c86f8ce0805b00ac2298059001a029425a903f1cfa008a015c6230b12118419e802b05e60caa015c623005a17cc01080591186337c1188dbb19c222fc015402d906200b44088ec2805721f4009800d05a21484626802b040e31146618337070500ae0098c4d0a42003465d800d05a201144c68725199900a6068809e804f120c229402380262fc402c8cc0802b00dc66f40138056004c0118307004e00a400a806f07222e9a00ac015006602240238022806700a402880230056004c1838027033a09fc0198cf90ec6016468586ab1eba36045ac80eb102500ce0198051002a00a413f802300260c1c013819d00a6013c685405380663ed425a89c704fe00a4015801300460c1c0138f2d1b02039c68240518046009c389802b8026008c18380291ad2342406d8bb68047005466e80150d1e00ac66c8f270045013e32f808c804700540118cce8057014c0118027002a191c4ed860f19c200ac451804f189201cc663404f80a6009c00a860f19c2191c49d8cdf0056228c392820f13b60c940098b9d1c76014402780a106720a0407482d501ae0e5c599405180a6009c015820f002a183c670864713b6028c73e8bc680570054323893b19be183c67089db00262e74029802718a2229419c8ccd01ee03a42a28d91183d008e00a8029197e005430d8d8f19c2009c015805100ae228c347802280af186c00a80c080a30054015861b1b1e3384013805108ee3332028c015004e00ac30d8d8f19c2228c664402b802a33740138015005215e465f402780560054009801700362f8c0288ccf19ba015c66f84c907fa004c00b8027002a00ac00d8be300ae337c03086630049018600a801b004e213c05d40578026036400b4051802a004c00b805108ca103a028c013002e006c00a8cc9017e009a015c013002e03240154049989600845a84045866a0ce4623402b802a006c66e86ff002a006c0138029014200ac66c86470146183c4ed804f06063db45a8402b80360054667803306e23ed2013c01500360142009c0290056006c0228c97004e00a4015801b111e011410280b300ae08ac0248cf90ec601646858bed0e4a0aa4009805d059e253a024c045004e00a45ac802b00ae0124685894d01310126022802900c233bc2c7804880c30114013802916b2015c21f87f10065015e0148d09008b00ac066801e805701140298057019a028434b802b002a08546474057804e0334050869700a600540158ee5167d00ae066802a80a70054028c029197d013e00a8c4a805700040154045802a3372015c02b0c4600543b18cdf0d1e3e6c3f7877719c2001c25a8cc907760a645f1900f002a2bdc8c38c1e8057005406f8027002a00ac6668b55117a334a015c0150056331c0148015197a009c5a782131e8a1bfc5f08d791eda312418e8edf077100ae40f80a0804f009c06680a0804f1a3c01382fb0ace102c0518061116e0dac27d8753096a40dc21685810ae6191c01480bd0056017400a802907da01b465e8073189100ae029815c804f0054015801b000e00cc0278623199201f44ee80150056001c019801b009e3324311874b0562469c34780270a820114176815c809f00ac0038033002a034c00d868f104a0144027802b00d6469c301805302ce057412480931e1e17140aa8451091218cc31a4053856218743a5405180560054069800700361a3c37f809c809f00ac00a80d300d6001c00d868f000200a40278021013a0394056404f8056001c019801501a601ac00d868f009e12c4412875300a214441e1868f01ca0bb41478e450b56163418e8ead00a6080c0f98096809f00ac035875300a2144428580150036000412a8cdf000e1a3c25a84a7125624240798ead0b6233848c48053009e19e410180690c221d9402b874b05da0a6447486da80af00cc00a8029197639f462340518d1e12cc25785a509f500ae015868f00ae00540148763000e01fc66f80a700a217dc2dc85410a221d4444580851f9a098c36c85c10a8a12d467086e3012a322406e83d90122274204ac0150d421a9439282a917cd014603e80510ff101f628584d11f990146347802908d6025412f844d00a203e4124827700fa061409386770252152a053c763002a337c0198029191632ec666820f1c76008a050c015011102760198015104901fe019801f014e011e014805c8057)))) (q (q (ReplayFast.packedGroup 6 0xb45ff862310fa081c7218e6318160c740138bca805b004c00182090006008c22991070c420fa2011c023005a000c01980311806191c7418c090166302c01d8335027a2fb201dc02304fe000c00d80330062300c3238e83063d00e66858fc322423412019c033005900c6009802d000600c46028033853e00ca018c27f0006008c00d80310d5600ce01688f3004500c6018802d0006031c01140318c32008c018911900060cbc2ac8cf921022fb2018c023000600b419780b302662fb414f8055027227a2016c023003600b40478f9b195e00c488c832f192d00c6011801b000600b40478f9b195e005c13f86ab112602c4142402d8026008c00d800317ae005c057802d03ea329a016c0130046006c0018bd7037e02ba011c0130046000c5f18cdb199e13040168cdd1d6620d466c402d806633840188c8f00062f8c151802d19bd00ce670800d112632fa018c00d197e0cd4001906317c500b6310800d00ee32fa011c01319b600b466f800317c627ac016827f001a32fc0018cdf17c60a8c4688c4b079601e401180130c4604d40aa815307f219440768de8805b00c40168cdd040e228c64740319e0a3382015c45305060b5405b401988a6076430e81b11fea0b7c14580188053114c0ec814303821a0435c82c52315009e2c2802381aa04d2010d0b31ebe2b5477382ff06da0e540e8401d85d20062001c01d0006114c8c5846105320b0c792801988a60064515401d803a000c22980230906348a00ec013003a000c0da800d19de34b4229918b08b2187414c82c7040634c40f984bf1f36128c2cc86a6803b009c001401984a60a9a003d0df0109000e01180290056006c01880031942005c64f801903de329c1288007195e15648808b448033006c64b8019195a00741978cae803b1ba4342874d0d621b6c27e82d5094a1514783833a8033008c00d8ca1097e005c00c8b4523b208e465340198036005c003c0211872001c4a540038056000c01980b30032342c1978d6a803300a401580031202020a001c033000600ac05980310052008c00c8d231a6634c489c8c6100422d8c10b8d2e803300cc01580b3003224046b540198006080c3248033006200ac00e8019008500760598559003a24dc01c81c8803b008c4808d488033000c101803300463f7418e84cf0006080c8d48233007a00c43d98033005602cc0d68e6b097600ec5dc8ab9157a072c4798039053a0a6c5bd801d010201941f28479008200647c180a8808724046ae403d8066000c10180231fba0c7426790eb006100ce001802b217a008c34280330166006c01e8d0d00be3414684888f0866008486f8c56807b02cc107832f1ad100ce108832f19f1000e01580290046000c69182111dd6352430c8e19223233e2001c02b016600c40148003004a34cc67786490066096c69540338ab2048c3e28d2e800700c401580b3003600cc001803d00860c8404284a100420cbc5be4043805600c4019800300563b6c059832f1776001c619403d805600c401980031db606b477a86471d06022c11c803a806700c40158649006606b47358ef51d0600ea01cc0211ad6047c63d4033806200ac059801b034a0a6415081a103720a1c0198d5d1faa4462019c0331ad61f146b440339ef60cdc71c8435010a12d4010873b16f5000e0598d0d006634140018559004244045ac40338c8e3a0c7758d0a8007006c042832118423bd40018af88063004c01580291a5a02bc059803104063bac0d28d6320ee0a6434286e90b2100c60098d2d004600c45bb80b300263594696802118ee0cdc197889d1a0e30b432487370f66225c001871a8063004c6a28031042e3582018c0131ac2004c4a68d6320ee44843e28d58805700340148023197e00940158b510042312c0188c8f02de249a018c013001a32fc0108c4b0666336c667802f1c86184431083f2805f0084625800d197e00e40188cde8057004c66d8023199e00ac0218cd88057004c0158c8f001a32fc014802519b6008c667802f189633741998f6c8053004c0118033005233646678cdb007a2d44021c83d00b500f60098cdb19b20084625891b19b900e60098cd9199e336c3338b51004200f46254029806608dc01480391056004c13f8023046e00a434886af009644548808d4504221c346a34039846e00a434880430d3200e2021c033046e00a4009801b0046192416b832d16d62dd45bb8b7b1782021201fc61d006e172466f8ce10cce12fc81f804880671a44019800d197e1bfc04d8c8e8067004c0198237007e02bc5848d610e22011201fc05d0d2200fc11b8043064e00e616b803880871a446e3864f007e011c1228fc5048a420c3888042808f1a446e3864f003600fc065832721061c448a8403f846e006c01180a519f20b4c65082d70396351c43c8b6a8067004c01180a5000200cc11b8691007e351467c8211175e199417e800318d20c748ba8062807f004c019803f0002006c00b8047099a3582023c033007e000400d801706be13341938d66807f00cc11b8023008a00fc67c82d716d501160098d0705ae2dda01fc2370d220c9c01c82d706be342a01ccb59125a2dea019c013004600340198cc1197a0d7c01f4033800245bc00b8691013500ae01181ff199d008e02c800d004600ac0028033081a32fc5a8872b19be011401c8024808b) (q (ReplayFast.packedGroup 5 0xce0138d30805b003c00d802981a2337a007c013000600a45ff8d45001e352c325802705c6348a014c4150002006c3118029005a005c0048033004e2bfc6978bf91756003c699836716c6084c09d85e08067001c677812117d9005e00d8016805b006c3118029005a2f8c00780319b823382016c623003100a6009800719b6341c6028ec51a5a006600c896e801b06d400380270019008e0038021804e33ba00fc00317c5005e0138cc8801f15745de4001800a003c0008ccf19b2001c01380830f62337c0098005064e336a007c027000a001c006c083000e0172000c001000e001401680cf1f42119400b800d00b2007c6848b5917da3d741548038801b11940038fa1002e00140078cbf14c6299c0108b50800f19240038eef0046003400380590062006c35580331a6200a46958d2f1eba082c5b14029806600a4006800700b200c45fc80b3098a34ca019c031001a001c02c801b002e327c8508649063a3bbc18f4031873e001a014c013000e186c01391931a59001e00980311ac2004c0188029001a06d405780331ab2008c696869105fa0d041a680b31aca001c39b82d702ce3014256906b1ac500ce0098031001a06d405780b31aca00a40138d2d0c921a442f88c7706de004c6b080318052003400d80270062012c324803b010a156c3248033094500ee0138003065a1c645fc4031801a009c01480670c9e00cc018803b1a660cb463e403b8026000c327800d00ce009c00d803b1a5e3a0c69886ab010d00ee001800d003607ac055864f065a2f2c63c8e8300f631ea018c03300ce40fc018403380063a0c5cb40318006232460540078052001c018802316c620ac5be8003164e1a4426086490be240fc59c40318046003400d80030062012c21a8eb117ae02cc41e8c0a8063008c327825b11ce193c0018568800f004c01480231a5a2ddc00380131ab2199463b8013001a06d405780030326301485d9076800f004c00681b5015e02cc6b28b770052006c0118d2d082a10d4324832d000d00a6009800317fe00341088d45004e348c324832d18d215745de81da804700340da8022804f004c0118005001606d40068029004e00c457c8d071842342c07889ec8063008c229861d1f3600a401380b91ad60a8c015402d800a008a013c0030046009c0048b8a804f000c0138645006200b45ff40278026000c01181b5001a2fb40138c03180a114c6058559066a212c3818621102900c60118003004e300c6038013000606d40068bed180a114c7968fbf115e2e5c22e8b2714060752016c003004606d40068bed08a6188c1038de51815009e01181b5001a114c001864717da) (ReplayFast.packedGroup 4 0x6c0028027004a00dc66f80310036131400f4005800a07647138299001e002c0138011002d002e005800f03b2389c14c800900563092008caff230e130c698837b1e0a34ca007c61d03b23fd416f801d08d9002600d8007197e009c0688cee8003001c0088001006e0082000c027002200a401b8023003200045b1887d1a4636dc1fd81d9209d00060088029006e009c697800f18c2008c20a800115fe00640528007006a3db418e80711a46002406a800b043230941e183c7045a0dca014c027002200dc0124023804e000c008803717f1006600980188023004c00880198036336c01380191a59004600880230fa6003c20a8001000e009c00b8d3119de2bfc63084c30946002c2a28c2500ea04ac02640238fa6009c69883271a45005e001802880231f4c00b400f8026003c0088037004e34b2008c00f022a105400080070022005c0168023004e000c1d08bf91026002c03a402d802200b40138d22805b000c008800f004e441c5fc89ff1a6500a60138bf8802300dc007c01b002200a400980110036003c00c8cda801f003c008801b005a44e4670861d1b9d00b600880198c3a0062008c0130066003c1f184150002006c001802709ee038c6968cc915fe00b47c883fb03b2117c37c8fad002100b600d802700123322007c00f005a))) (q (ReplayFast.packedGroup 3 0x3c6ac8d2d086a07641178c051f5200dc6b1400f8012034400b800b001e13048ec800a801f0024013800101a234aa004c0130016009c00480010036336466d80250cce0052005c0130036002c6678623004e00240128cdb000233641bd803080170344005800f0022009c69180131a5a3acc00b40118002009c695400f804e004c00280011a5a34ac5b184371b763dec699400b804e34ba002c0130002006c002800b19b2336c6678cdd1d662f8c01f802f1991002e004845904d602da002c0130012006c0028cdb03b2003c713800b1a59001600480010036001466c81d9001e389c695800b853200aa002c61d0012) (q (ReplayFast.packedGroup 1 0x114c0038cbf016a33741078003004e2f8c01281a51d560aa40624001800a0004004802716c50026002801b000203445a8400180260004013800b0012) (ReplayFast.packedGroup 0 0xd0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35996 : (runProg 6 (evenMask 217) (s35996,get4 s35996 0) p35996).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 53] [63] 0 0 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h35 h50 h51 h57 h67 h99 h116 h118 h119 h123
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have u59 := (R u123 Z2999 123)
  have u129 := (R (R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17) u33 33)
  have u193 := (R u129 Z3317 129)
  have u194 := (R u193 Z3318 193)
  have u195 := (R u129 Z3319 129)
  have u196 := (R u195 Z3320 195)
  have u197 := (R u129 Z3321 129)
  have u198 := (R u197 Z3322 197)
  have u199 := (R u129 Z3323 129)
  have u200 := (R u199 Z3324 199)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u138 := (R Z3412 u194 194)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u182 := (R Z3810 u194 194)
  have u186 := (R Z3842 u194 194)
  have u189 := (R Z3869 u198 198)
  have good : Claims4 f s35996 := ⟨⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3861,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨(R (R Z1094 u69 69) u81 81),Z6182,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R (R Z1843 u35 35) u52 52),(R Z7252 u118 118),(R (R Z1843 u35 35) u52 52),(R (R Z1843 u35 35) u52 52)⟩,(R u112 Z2479 112)⟩,⟨⟨Z354,Z4959,Z354,Z354⟩,⟨Z1255,Z6462,Z1255,Z1255⟩,⟨(R u48 Z2045 48),Z7473,(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u119 (R u116 Z2873 116) 119)⟩,⟨⟨Z594,Z5242,Z594,Z594⟩,⟨(R u32 Z1425 32),(R Z6834 u118 118),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2202,Z7649,Z2202,Z2202⟩,(R (R (R Z3127 u53 53) u57 57) u189 189)⟩,⟨⟨Z771,Z5720,Z771,Z771⟩,⟨(R u96 Z1548 96),(R Z7011 u118 118),(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2339,Z3437⟩⟩,⟨⟨⟨(R u67 Z172 67),Z4735,(R u67 Z172 67),(R u67 Z172 67)⟩,⟨Z1127,(R (R Z6258 u35 35) u99 99),Z1127,Z1127⟩,⟨Z1905,(R (R Z7334 u35 35) u99 99),Z1905,Z1905⟩,(R u113 Z2557 113)⟩,⟨⟨Z404,Z5068,Z404,Z404⟩,⟨Z1316,Z6558,Z1316,Z1316⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R Z7522 u35 35) u99 99),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,(R (R (R Z2967 u50 50) u57 57) u186 186)⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z5287,(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨Z1472,Z6905,Z1472,Z1472⟩,⟨(R u48 Z2249 48),Z7686,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3157⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5974,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1582 32),(R Z7102 u118 118),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u48 Z2363 48),Z3514⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z4784,(R (R (R Z269 u2 2) u5 5) u134 134),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨Z1175,Z6318,Z1175,Z1175⟩,⟨Z1948,Z7408,Z1948,Z1948⟩,(R u116 (R Z2678 u115 115) 116)⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5116,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨Z1349,(R (R Z6597 u35 35) u99 99),Z1349,Z1349⟩,⟨Z2145,Z7571,Z2145,Z2145⟩,Z2995⟩,⟨⟨Z679,Z5434,Z679,Z679⟩,⟨Z1497,Z6948,Z1497,Z1497⟩,⟨(R u112 Z2287 112),Z7731,(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R Z3210 u118 118)⟩,⟨⟨(R u67 Z968 67),Z6054,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨(R u32 Z1642 32),Z7155,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u48 Z2405 48),Z3656⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z4861,(R (R (R Z321 u3 3) u5 5) u135 135),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨(R u32 Z1210 32),Z6408,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1992,(R (R Z7435 u35 35) u99 99),Z1992,Z1992⟩,(R u119 Z2816 119)⟩,⟨⟨(R u67 Z547 67),Z5183,(R u67 Z547 67),(R u67 Z547 67)⟩,⟨Z1389,(R (R Z6739 u35 35) u99 99),Z1389,Z1389⟩,⟨Z2172,(R (R Z7604 u35 35) u99 99),Z2172,Z2172⟩,(R u123 (R Z3051 u115 115) 123)⟩,⟨⟨Z723,Z5470,Z723,Z723⟩,⟨Z1514,Z6982,Z1514,Z1514⟩,⟨Z2317,(R (R (R Z7777 u35 35) u99 99) u118 118),Z2317,Z2317⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u116 Z1028 116),Z6110,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u96 Z1658 96),Z7217,(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u112 Z2437 112),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3874,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1099,Z6190,Z1099,Z1099⟩,⟨(R u116 Z1858 116),(R (R Z7262 u35 35) u99 99),(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u112 Z2483 112)⟩,⟨⟨Z372,Z5014,Z372,Z372⟩,⟨Z1281,Z6490,Z1281,Z1281⟩,⟨(R u112 Z2058 112),Z7489,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u113 Z2927 113)⟩,⟨⟨Z607,Z5259,Z607,Z607⟩,⟨(R u32 Z1432 32),(R (R Z6849 u35 35) u99 99),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R Z2214 u35 35) u59 59),(R (R (R Z7655 u35 35) u99 99) u118 118),(R (R Z2214 u35 35) u59 59),(R (R Z2214 u35 35) u59 59)⟩,Z3133⟩,⟨⟨Z775,Z5743,Z775,Z775⟩,⟨(R u96 Z1558 96),Z7043,(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2343,Z3454⟩⟩,⟨⟨⟨(R u67 Z176 67),Z4751,(R u67 Z176 67),(R u67 Z176 67)⟩,⟨(R Z1143 u118 118),Z6282,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z7357 u118 118),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,(R u116 Z2666 116)⟩,⟨⟨Z472,Z5072,Z472,Z472⟩,⟨Z1327,(R (R Z6571 u35 35) u99 99),Z1327,Z1327⟩,⟨Z2115,(R (R Z7532 u35 35) u99 99),Z2115,Z2115⟩,Z2976⟩,⟨⟨Z648,Z5304,Z648,Z648⟩,⟨Z1476,Z6909,Z1476,Z1476⟩,⟨(R u48 Z2259 48),Z7694,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3165⟩,⟨⟨Z927,(R (R Z5996 u35 35) u99 99),Z927,Z927⟩,⟨(R u96 Z1602 96),Z7111,(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u112 Z2377 112),Z3589⟩⟩,⟨⟨⟨Z289,Z4799,Z289,Z289⟩,⟨(R u119 Z1184 119),Z6338,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1957,Z7413,Z1957,Z1957⟩,(R u119 (R u113 Z2720 113) 119)⟩,⟨⟨Z518,Z5140,Z518,Z518⟩,⟨Z1354,Z6602,Z1354,Z1354⟩,⟨Z2156,(R (R Z7579 u35 35) u99 99),Z2156,Z2156⟩,(R u123 Z3026 123)⟩,⟨⟨Z695,Z5438,Z695,Z695⟩,⟨Z1501,Z6952,Z1501,Z1501⟩,⟨Z2304,(R (R Z7738 u35 35) u99 99),Z2304,Z2304⟩,(R Z3235 u55 55)⟩,⟨⟨Z991,Z6064,Z991,Z991⟩,⟨(R u96 Z1646 96),Z7190,(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u48 Z2409 48),Z3680⟩⟩,⟨⟨⟨(R u67 Z331 67),Z4906,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨(R u32 Z1219 32),Z6418,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2007,(R (R Z7444 u35 35) u99 99),Z2007,Z2007⟩,(R u119 Z2823 119)⟩,⟨⟨Z557,Z5197,Z557,Z557⟩,⟨Z1397,Z6757,Z1397,Z1397⟩,⟨Z2179,Z7615,Z2179,Z2179⟩,(R u123 (R u116 Z3080 116) 123)⟩,⟨⟨Z737,Z5503,Z737,Z737⟩,⟨Z1518,Z6991,Z1518,Z1518⟩,⟨Z2327,(R (R (R Z7790 u35 35) u99 99) u118 118),Z2327,Z2327⟩,Z3335⟩,⟨⟨Z1036,Z6126,Z1036,Z1036⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z7224,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,(R u48 Z2459 48),Z3764⟩⟩⟩,⟨⟨⟨⟨Z158,Z3880,Z158,Z158⟩,⟨Z1104,Z6202,Z1104,Z1104⟩,⟨(R u116 Z1864 116),(R Z7273 u118 118),(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R u113 Z2507 113)⟩,⟨⟨Z379,Z5059,Z379,Z379⟩,⟨(R Z1302 u81 81),(R (R Z6499 u35 35) u99 99),(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u112 Z2067 112),Z7494,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u123 (R u113 Z2934 113) 123)⟩,⟨⟨Z616,Z5263,Z616,Z616⟩,⟨(R u96 Z1446 96),(R Z6858 u118 118),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u123 Z2227 123),(R Z7662 u118 118),(R u123 Z2227 123),(R u123 Z2227 123)⟩,Z3141⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5809,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1572,Z7050,Z1572,Z1572⟩,Z2347,Z3460⟩⟩,⟨⟨⟨Z187,Z4760,Z187,Z187⟩,⟨(R Z1147 u118 118),Z6300,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1929,(R (R Z7367 u35 35) u99 99),Z1929,Z1929⟩,(R u116 Z2670 116)⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z5093,(R (R (R Z481 u2 2) u9 9) u138 138),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨Z1338,(R (R Z6576 u35 35) u99 99),Z1338,Z1338⟩,⟨(R (R Z2134 u73 73) u97 97),Z7539,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,Z2985⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5368,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1482,Z6916,Z1482,Z1482⟩,⟨(R u112 Z2273 112),(R (R Z7702 u35 35) u99 99),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3181⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z6026,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u96 Z1607 96),(R Z7132 u118 118),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u112 Z2387 112),Z3616⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4805,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u119 Z1190 119),(R (R Z6366 u35 35) u99 99),(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R Z1971 u118 118),(R Z7418 u118 118),(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z2748⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z5144,(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨Z1358,Z6642,Z1358,Z1358⟩,⟨Z2164,Z7590,Z2164,Z2164⟩,(R u123 Z3032 123)⟩,⟨⟨Z704,Z5442,Z704,Z704⟩,⟨Z1505,(R (R Z6962 u35 35) u99 99),Z1505,Z1505⟩,⟨Z2308,Z7747,Z2308,Z2308⟩,(R u123 (R u119 Z3254 119) 123)⟩,⟨⟨(R Z1014 u52 52),Z6070,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u96 Z1650 96),Z7199,(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u112 Z2429 112),Z3716⟩⟩,⟨⟨⟨Z335,Z4924,Z335,Z335⟩,⟨(R u96 Z1235 96),Z6446,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u119 Z2023 119),Z7450,(R u119 Z2023 119),(R u119 Z2023 119)⟩,(R u119 (R Z2834 u115 115) 119)⟩,⟨⟨Z567,Z5211,Z567,Z567⟩,⟨(R u123 Z1402 123),(R (R Z6797 u35 35) u99 99),(R u123 Z1402 123),(R u123 Z1402 123)⟩,⟨Z2183,Z7635,Z2183,Z2183⟩,(R u123 (R u116 Z3087 116) 123)⟩,⟨⟨Z747,Z5579,Z747,Z747⟩,⟨(R u32 Z1522 32),(R Z6996 u118 118),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2331,Z7831,Z2331,Z2331⟩,Z3393⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z6138,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1755,Z7231,Z1755,Z1755⟩,(R u48 Z2471 48),Z3826⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),Z3884,(R (R (R Z162 u2 2) u3 3) u132 132),(R (R (R Z162 u2 2) u3 3) u132 132)⟩,⟨Z1115,Z6230,Z1115,Z1115⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z7310,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,(R u116 (R u113 Z2550 113) 116)⟩,⟨⟨Z392,Z5064,Z392,Z392⟩,⟨Z1307,Z6530,Z1307,Z1307⟩,⟨(R u112 Z2074 112),Z7504,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z2946⟩,⟨⟨Z622,Z5267,Z622,Z622⟩,⟨(R u96 Z1456 96),(R (R Z6892 u35 35) u99 99),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2242,Z7670,Z2242,Z2242⟩,Z3153⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z5919 u35 35) u99 99),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1576 32),(R (R Z7086 u35 35) u99 99),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u48 Z2351 48),Z3465⟩⟩,⟨⟨⟨Z262,Z4769,Z262,Z262⟩,⟨Z1160,(R (R Z6313 u35 35) u99 99),Z1160,Z1160⟩,⟨Z1936,(R (R Z7402 u35 35) u99 99),Z1936,Z1936⟩,(R u116 Z2674 116)⟩,⟨⟨Z501,Z5104,Z501,Z501⟩,⟨Z1342,(R (R Z6589 u35 35) u99 99),Z1342,Z1342⟩,⟨Z2140,(R Z7560 u118 118),Z2140,Z2140⟩,Z2990⟩,⟨⟨Z671,Z5423,Z671,Z671⟩,⟨Z1486,(R (R Z6937 u35 35) u99 99),Z1486,Z1486⟩,⟨(R u112 Z2280 112),Z7709,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3194⟩,⟨⟨(R u51 Z945 51),Z6038,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R u32 Z1632 32),(R (R Z7142 u35 35) u99 99),(R u32 Z1632 32),(R u32 Z1632 32)⟩,Z2401,Z3620⟩⟩,⟨⟨⟨Z308,Z4810,Z308,Z308⟩,⟨Z1201,(R Z6382 u118 118),Z1201,Z1201⟩,⟨(R Z1975 u118 118),(R Z7429 u118 118),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R (R (R Z2756 u50 50) u53 53) u182 182)⟩,⟨⟨(R u67 Z543 67),Z5152,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨Z1372,Z6714,Z1372,Z1372⟩,⟨Z2168,(R (R Z7597 u35 35) u99 99),Z2168,Z2168⟩,(R u123 (R Z3046 u115 115) 123)⟩,⟨⟨Z715,Z5460,Z715,Z715⟩,⟨Z1510,(R (R Z6973 u35 35) u99 99),Z1510,Z1510⟩,⟨Z2312,(R (R Z7769 u35 35) u99 99),Z2312,Z2312⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u116 Z1019 116),(R Z6082 u118 118),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u96 Z1654 96),Z7208,(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u112 Z2433 112),Z3735⟩⟩,⟨⟨⟨(R u67 Z345 67),Z4945,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨(R u96 Z1244 96),(R (R Z6457 u35 35) u99 99),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2035 48),(R (R (R Z7456 u35 35) u99 99) u118 118),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u119 (R Z2839 u115 115) 119)⟩,⟨⟨Z588,Z5224,Z588,Z588⟩,⟨(R u32 Z1418 32),(R (R Z6820 u35 35) u99 99),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2187,(R (R Z7643 u35 35) u99 99),Z2187,Z2187⟩,Z3108⟩,⟨⟨Z762,Z5658,Z762,Z762⟩,⟨(R u32 Z1533 32),(R (R (R Z7004 u35 35) u99 99) u118 118),(R u32 Z1533 32),(R u32 Z1533 32)⟩,Z2335,Z3399⟩,⟨⟨Z1077,Z6166,Z1077,Z1077⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R Z7239 u35 35) u99 99),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,(R u112 Z2475 112),Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3862,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨Z1095,Z6184,Z1095,Z1095⟩,⟨(R Z1844 u52 52),(R (R Z7257 u35 35) u99 99),(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u112 Z2480 112)⟩,⟨⟨Z356,Z4970,Z356,Z356⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z6466,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2047 48),(R Z7480 u118 118),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u119 Z2876 119)⟩,⟨⟨Z595,Z5247,Z595,Z595⟩,⟨(R u32 Z1426 32),Z6836,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R (R Z2210 u35 35) u59 59),Z7651,(R (R Z2210 u35 35) u59 59),(R (R Z2210 u35 35) u59 59)⟩,(R (R (R Z3130 u53 53) u57 57) u189 189)⟩,⟨⟨Z772,Z5727,Z772,Z772⟩,⟨(R u96 Z1549 96),(R Z7030 u118 118),(R u96 Z1549 96),(R u96 Z1549 96)⟩,Z2340,Z3439⟩⟩,⟨⟨⟨(R u67 Z173 67),Z4736,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨Z1129,(R (R Z6260 u35 35) u99 99),Z1129,Z1129⟩,⟨Z1911,Z7340,Z1911,Z1911⟩,(R u113 Z2558 113)⟩,⟨⟨Z405,Z5069,Z405,Z405⟩,⟨Z1317,Z6566,Z1317,Z1317⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z7524,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,(R (R (R Z2968 u50 50) u57 57) u186 186)⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5293,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨Z1473,Z6906,Z1473,Z1473⟩,⟨(R u48 Z2253 48),(R (R Z7688 u35 35) u99 99),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3158⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5982,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1599 96),Z7104,(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u48 Z2364 48),Z3540⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z4785,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨Z1177,Z6322,Z1177,Z1177⟩,⟨Z1951,Z7410,Z1951,Z1951⟩,(R u116 (R Z2679 u115 115) 116)⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z5120,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨Z1350,(R (R Z6598 u35 35) u99 99),Z1350,Z1350⟩,⟨Z2146,(R Z7573 u118 118),Z2146,Z2146⟩,Z2996⟩,⟨⟨Z680,Z5435,Z680,Z680⟩,⟨Z1498,Z6949,Z1498,Z1498⟩,⟨Z2292,(R (R Z7733 u35 35) u99 99),Z2292,Z2292⟩,Z3211⟩,⟨⟨(R u67 Z979 67),Z6058,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R u96 Z1643 96),(R Z7164 u118 118),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u48 Z2406 48),Z3658⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),Z4868,(R (R (R Z322 u3 3) u5 5) u135 135),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨(R u32 Z1212 32),(R (R Z6413 u35 35) u99 99),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z1999 u35 35),Z7437,(R Z1999 u35 35),(R Z1999 u35 35)⟩,(R u119 Z2817 119)⟩,⟨⟨Z548,Z5184,Z548,Z548⟩,⟨(R u123 Z1390 123),Z6754,(R u123 Z1390 123),(R u123 Z1390 123)⟩,⟨Z2176,Z7605,Z2176,Z2176⟩,Z3052⟩,⟨⟨Z724,Z5479,Z724,Z724⟩,⟨Z1515,(R (R Z6983 u35 35) u99 99),Z1515,Z1515⟩,⟨Z2318,(R (R Z7779 u35 35) u99 99),Z2318,Z2318⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z1029,Z6114,Z1029,Z1029⟩,⟨Z1712,(R (R Z7218 u35 35) u99 99),Z1712,Z1712⟩,(R u48 Z2456 48),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3875,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨Z1100,Z6194,Z1100,Z1100⟩,⟨Z1859,(R (R Z7264 u35 35) u99 99),Z1859,Z1859⟩,(R u112 Z2484 112)⟩,⟨⟨Z375,Z5024,Z375,Z375⟩,⟨Z1284,Z6494,Z1284,Z1284⟩,⟨(R u112 Z2061 112),Z7490,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u113 Z2928 113)⟩,⟨⟨Z612,Z5260,Z612,Z612⟩,⟨(R u96 Z1440 96),(R (R (R Z6851 u35 35) u99 99) u118 118),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u123 Z2218 123),(R (R Z7657 u35 35) u99 99),(R u123 Z2218 123),(R u123 Z2218 123)⟩,Z3134⟩,⟨⟨Z777,Z5744,Z777,Z777⟩,⟨(R u96 Z1559 96),(R (R Z7044 u35 35) u99 99),(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2344,Z3455⟩⟩,⟨⟨⟨Z184,Z4752,Z184,Z184⟩,⟨(R Z1144 u118 118),Z6290,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z7362 u35 35) u99 99),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,(R u116 Z2667 116)⟩,⟨⟨Z475,Z5077,Z475,Z475⟩,⟨Z1335,(R (R Z6573 u35 35) u99 99),Z1335,Z1335⟩,⟨(R Z2130 u97 97),(R (R (R Z7534 u35 35) u99 99) u118 118),(R Z2130 u97 97),(R Z2130 u97 97)⟩,Z2978⟩,⟨⟨Z654,Z5305,Z654,Z654⟩,⟨Z1477,Z6910,Z1477,Z1477⟩,⟨(R u48 Z2260 48),(R (R Z7697 u35 35) u99 99),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3166⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5998,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1603 96),(R (R Z7119 u35 35) u99 99),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2378 112),Z3591⟩⟩,⟨⟨⟨Z293,Z4800,Z293,Z293⟩,⟨(R u119 Z1187 119),Z6346,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨Z1959,(R (R Z7414 u35 35) u99 99),Z1959,Z1959⟩,(R u113 Z2724 113)⟩,⟨⟨Z519,Z5141,Z519,Z519⟩,⟨Z1355,(R Z6610 u118 118),Z1355,Z1355⟩,⟨Z2158,Z7581,Z2158,Z2158⟩,(R u123 Z3028 123)⟩,⟨⟨Z697,Z5439,Z697,Z697⟩,⟨Z1502,Z6956,Z1502,Z1502⟩,⟨Z2305,(R (R Z7740 u35 35) u99 99),Z2305,Z2305⟩,(R (R Z3236 u55 55) u59 59)⟩,⟨⟨Z992,(R (R Z6066 u35 35) u99 99),Z992,Z992⟩,⟨(R u96 Z1647 96),(R (R Z7193 u35 35) u99 99),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u48 Z2410 48),Z3708⟩⟩,⟨⟨⟨(R u67 Z332 67),Z4910,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨(R u32 Z1221 32),Z6422,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u119 Z2013 119),Z7445,(R u119 Z2013 119),(R u119 Z2013 119)⟩,(R u119 Z2827 119)⟩,⟨⟨(R u67 Z558 67),Z5203,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨Z1398,Z6769,Z1398,Z1398⟩,⟨Z2180,Z7617,Z2180,Z2180⟩,(R u123 Z3081 123)⟩,⟨⟨Z738,Z5537,Z738,Z738⟩,⟨Z1519,(R (R Z6992 u35 35) u99 99),Z1519,Z1519⟩,⟨Z2328,(R (R Z7795 u35 35) u99 99),Z2328,Z2328⟩,Z3337⟩,⟨⟨Z1042,Z6130,Z1042,Z1042⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z7228,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,(R u48 Z2461 48),Z3784⟩⟩⟩,⟨⟨⟨⟨Z159,Z3881,Z159,Z159⟩,⟨Z1105,Z6206,Z1105,Z1105⟩,⟨(R Z1866 u99 99),Z7275,(R Z1866 u99 99),(R Z1866 u99 99)⟩,(R u113 Z2508 113)⟩,⟨⟨Z382,Z5060,Z382,Z382⟩,⟨(R (R Z1304 u73 73) u81 81),(R (R Z6500 u35 35) u99 99),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u112 Z2070 112),(R Z7496 u118 118),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u113 Z2936 113)⟩,⟨⟨Z617,Z5264,Z617,Z617⟩,⟨(R u96 Z1450 96),(R Z6864 u118 118),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2228,Z7664,Z2228,Z2228⟩,Z3146⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5879,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1573 32),(R (R Z7059 u35 35) u99 99),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2348,Z3462⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4761,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1148,Z6302,Z1148,Z1148⟩,⟨Z1930,(R (R Z7369 u35 35) u99 99),Z1930,Z1930⟩,(R u116 Z2671 116)⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5095,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨Z1339,(R (R (R Z6581 u35 35) u99 99) u118 118),Z1339,Z1339⟩,⟨(R (R Z2135 u73 73) u97 97),Z7545,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,Z2987⟩,⟨⟨(R Z668 u69 69),Z5375,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1483,Z6919,Z1483,Z1483⟩,⟨(R u112 Z2274 112),(R (R Z7704 u35 35) u99 99),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3182⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z6030,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u96 Z1608 96),(R (R Z7137 u35 35) u99 99),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u112 Z2388 112),Z3617⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4807,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u119 Z1192 119),(R (R Z6368 u35 35) u99 99),(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1972,Z7422,Z1972,Z1972⟩,Z2749⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z5145,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨Z1359,Z6650,Z1359,Z1359⟩,⟨Z2165,(R Z7592 u118 118),Z2165,Z2165⟩,(R u123 Z3035 123)⟩,⟨⟨Z705,Z5454,Z705,Z705⟩,⟨Z1506,Z6964,Z1506,Z1506⟩,⟨Z2309,Z7753,Z2309,Z2309⟩,(R u123 (R u119 Z3255 119) 123)⟩,⟨⟨(R Z1015 u52 52),Z6071,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u96 Z1651 96),Z7201,(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u112 Z2430 112),Z3719⟩⟩,⟨⟨⟨Z336,Z4926,Z336,Z336⟩,⟨(R u96 Z1238 96),Z6448,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2025 u99 99),Z7452,(R Z2025 u99 99),(R Z2025 u99 99)⟩,(R u119 (R Z2835 u115 115) 119)⟩,⟨⟨Z568,Z5213,Z568,Z568⟩,⟨(R u123 Z1404 123),(R (R Z6809 u35 35) u99 99),(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨Z2184,Z7636,Z2184,Z2184⟩,(R u123 Z3088 123)⟩,⟨⟨Z748,Z5601,Z748,Z748⟩,⟨(R u32 Z1523 32),Z6998,(R u32 Z1523 32),(R u32 Z1523 32)⟩,Z2332,Z3394⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z6142,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R (R Z1760 u66 66) u97 97),Z7235,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,(R u112 Z2472 112),Z3827⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),Z3885,(R (R (R Z163 u2 2) u3 3) u132 132),(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨Z1122,Z6246,Z1122,Z1122⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R Z7311 u35 35) u99 99),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,(R u116 (R u113 Z2551 113) 116)⟩,⟨⟨Z395,Z5065,Z395,Z395⟩,⟨Z1309,(R (R Z6534 u35 35) u99 99),Z1309,Z1309⟩,⟨(R u112 Z2076 112),Z7505,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z2958⟩,⟨⟨Z628,Z5272,Z628,Z628⟩,⟨(R u96 Z1458 96),Z6898,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2243 48),Z7672,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3154⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5951,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1578 32),Z7097,(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u48 Z2352 48),Z3467⟩⟩,⟨⟨⟨Z263,Z4773,Z263,Z263⟩,⟨Z1162,(R (R Z6314 u35 35) u99 99),Z1162,Z1162⟩,⟨Z1937,Z7403,Z1937,Z1937⟩,(R u116 (R Z2675 u115 115) 116)⟩,⟨⟨Z504,Z5106,Z504,Z504⟩,⟨Z1343,(R (R Z6590 u35 35) u99 99),Z1343,Z1343⟩,⟨Z2141,Z7567,Z2141,Z2141⟩,Z2991⟩,⟨⟨Z676,Z5431,Z676,Z676⟩,⟨Z1488,(R Z6941 u118 118),Z1488,Z1488⟩,⟨(R u112 Z2281 112),(R Z7713 u118 118),(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R Z3205 u118 118)⟩,⟨⟨(R u51 Z954 51),Z6042,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R u32 Z1636 32),(R (R Z7144 u35 35) u99 99),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u48 Z2402 48),Z3652⟩⟩,⟨⟨⟨Z309,Z4817,Z309,Z309⟩,⟨(R u32 Z1203 32),Z6398,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z1976 u118 118),Z7431,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R (R (R Z2757 u50 50) u53 53) u182 182)⟩,⟨⟨Z544,Z5160,Z544,Z544⟩,⟨Z1374,Z6720,Z1374,Z1374⟩,⟨Z2169,(R (R Z7598 u35 35) u99 99),Z2169,Z2169⟩,(R u123 (R Z3047 u115 115) 123)⟩,⟨⟨Z719,Z5467,Z719,Z719⟩,⟨Z1511,Z6975,Z1511,Z1511⟩,⟨Z2313,(R (R (R Z7771 u35 35) u99 99) u118 118),Z2313,Z2313⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u116 Z1022 116),Z6090,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u96 Z1655 96),(R Z7210 u118 118),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u112 Z2434 112),Z3739⟩⟩,⟨⟨⟨Z346,Z4953,Z346,Z346⟩,⟨(R u96 Z1245 96),(R (R Z6458 u35 35) u99 99),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2038 48),(R (R Z7458 u35 35) u99 99),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z2840⟩,⟨⟨Z590,Z5230,Z590,Z590⟩,⟨(R u32 Z1419 32),Z6822,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2188,Z7644,Z2188,Z2188⟩,Z3109⟩,⟨⟨Z763,Z5661,Z763,Z763⟩,⟨(R u32 Z1535 32),(R (R Z7006 u35 35) u99 99),(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2336,Z3433⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z6174,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1818,Z7241,Z1818,Z1818⟩,(R u112 Z2476 112),Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3863,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨Z1096,Z6186,Z1096,Z1096⟩,⟨(R u116 Z1856 116),(R (R Z7258 u35 35) u99 99),(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u112 Z2481 112)⟩,⟨⟨Z365,Z4984,Z365,Z365⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R Z6474 u118 118),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2048 48),(R Z7482 u118 118),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u123 (R u113 Z2921 113) 123)⟩,⟨⟨Z605,Z5253,Z605,Z605⟩,⟨(R u32 Z1430 32),(R (R Z6839 u35 35) u99 99),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2211 u35 35),(R (R Z7652 u35 35) u99 99),(R Z2211 u35 35),(R Z2211 u35 35)⟩,(R (R (R Z3131 u53 53) u57 57) u189 189)⟩,⟨⟨Z773,Z5733,Z773,Z773⟩,⟨(R u96 Z1556 96),Z7035,(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2341,Z3451⟩⟩,⟨⟨⟨(R u67 Z174 67),Z4742,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨Z1133,Z6261,Z1133,Z1133⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z7344 u35 35) u99 99),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,(R (R (R (R u51 (R Z2600 u35 35) 51) u52 52) u55 55) u59 59)⟩,⟨⟨Z459,Z5070,Z459,Z459⟩,⟨Z1322,(R (R Z6569 u35 35) u99 99),Z1322,Z1322⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z7530,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,(R (R (R Z2970 u50 50) u57 57) u186 186)⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5298,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨Z1474,Z6907,Z1474,Z1474⟩,⟨(R u48 Z2254 48),Z7690,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3163⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5986,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1600 96),Z7108,(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2375 112),Z3543⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z4792,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R u119 Z1178 119),Z6324,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨Z1954,Z7411,Z1954,Z1954⟩,(R u119 (R u113 Z2718 113) 119)⟩,⟨⟨(R Z511 u66 66),Z5127,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1351,(R (R Z6599 u35 35) u99 99),Z1351,Z1351⟩,⟨Z2151,Z7577,Z2151,Z2151⟩,Z2997⟩,⟨⟨Z692,Z5436,Z692,Z692⟩,⟨Z1499,(R (R Z6950 u35 35) u99 99),Z1499,Z1499⟩,⟨Z2295,(R (R Z7734 u35 35) u99 99),Z2295,Z2295⟩,(R (R Z3233 u55 55) u59 59)⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z6062,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u96 Z1644 96),(R (R Z7179 u35 35) u99 99),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u48 Z2407 48),Z3660⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z4896,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨(R u32 Z1215 32),(R (R Z6414 u35 35) u99 99),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2002 u35 35) u55 55),(R Z7439 u118 118),(R (R Z2002 u35 35) u55 55),(R (R Z2002 u35 35) u55 55)⟩,(R u119 Z2821 119)⟩,⟨⟨(R u67 Z555 67),Z5185,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨(R u123 Z1395 123),(R (R Z6755 u35 35) u99 99),(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨Z2177,Z7611,Z2177,Z2177⟩,(R Z3075 u59 59)⟩,⟨⟨Z735,Z5483,Z735,Z735⟩,⟨Z1516,Z6984,Z1516,Z1516⟩,⟨Z2319,(R (R Z7781 u35 35) u99 99),Z2319,Z2319⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u116 Z1030 116),Z6118,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1723,Z7220,Z1723,Z1723⟩,(R u48 Z2457 48),Z3762⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u99 99),Z3878,(R (R u67 Z139 67) u99 99),(R (R u67 Z139 67) u99 99)⟩,⟨Z1101,(R (R Z6198 u35 35) u99 99),Z1101,Z1101⟩,⟨(R u116 Z1860 116),(R Z7267 u118 118),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u112 Z2485 112)⟩,⟨⟨Z377,Z5057,Z377,Z377⟩,⟨Z1287,(R (R Z6497 u35 35) u99 99),Z1287,Z1287⟩,⟨(R u112 Z2064 112),Z7491,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u123 (R u113 Z2930 113) 123)⟩,⟨⟨Z613,Z5261,Z613,Z613⟩,⟨(R u96 Z1444 96),(R (R Z6853 u35 35) u99 99),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2219,(R (R Z7659 u35 35) u99 99),Z2219,Z2219⟩,Z3137⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5745,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1560 96),Z7046,(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2345,Z3456⟩⟩,⟨⟨⟨Z185,Z4754,Z185,Z185⟩,⟨(R Z1145 u118 118),Z6294,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z1924,(R (R Z7363 u35 35) u99 99),Z1924,Z1924⟩,(R u116 Z2668 116)⟩,⟨⟨Z478,Z5083,Z478,Z478⟩,⟨Z1336,(R (R Z6574 u35 35) u99 99),Z1336,Z1336⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R Z7536 u35 35) u99 99),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z2979⟩,⟨⟨Z660,Z5306,Z660,Z660⟩,⟨Z1478,(R Z6912 u118 118),Z1478,Z1478⟩,⟨(R u48 Z2261 48),(R (R Z7698 u35 35) u99 99),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3167⟩,⟨⟨(R Z931 u81 81),Z6002,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1604 96),Z7125,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2385 112),Z3614⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4802,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1188,Z6354,Z1188,Z1188⟩,⟨Z1963,Z7415,Z1963,Z1963⟩,(R u113 Z2725 113)⟩,⟨⟨Z522,Z5142,Z522,Z522⟩,⟨Z1356,Z6618,Z1356,Z1356⟩,⟨Z2159,(R Z7583 u118 118),Z2159,Z2159⟩,(R u123 Z3029 123)⟩,⟨⟨Z702,Z5440,Z702,Z702⟩,⟨Z1503,Z6960,Z1503,Z1503⟩,⟨Z2306,Z7741,Z2306,Z2306⟩,(R u123 (R u119 Z3248 119) 123)⟩,⟨⟨Z1001,(R (R Z6068 u35 35) u99 99),Z1001,Z1001⟩,⟨(R u96 Z1648 96),Z7195,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u48 Z2411 48),Z3710⟩⟩,⟨⟨⟨(R u67 Z333 67),Z4912,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨(R u96 Z1229 96),Z6424,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u119 Z2017 119),Z7446,(R u119 Z2017 119),(R u119 Z2017 119)⟩,(R u119 Z2828 119)⟩,⟨⟨(R Z561 u73 73),Z5208,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u123 Z1399 123),(R (R Z6770 u35 35) u99 99),(R u123 Z1399 123),(R u123 Z1399 123)⟩,⟨Z2181,Z7633,Z2181,Z2181⟩,(R u123 Z3082 123)⟩,⟨⟨Z739,Z5540,Z739,Z739⟩,⟨(R u32 Z1520 32),Z6993,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2329,Z7800,Z2329,Z2329⟩,Z3339⟩,⟨⟨Z1044,(R (R Z6134 u35 35) u99 99),Z1044,Z1044⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R Z7229 u35 35) u99 99),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,(R u48 Z2462 48),Z3787⟩⟩⟩,⟨⟨⟨⟨Z160,Z3882,Z160,Z160⟩,⟨Z1113,(R Z6214 u118 118),Z1113,Z1113⟩,⟨Z1871,Z7277,Z1871,Z1871⟩,(R u113 Z2515 113)⟩,⟨⟨Z383,Z5062,Z383,Z383⟩,⟨(R (R Z1305 u73 73) u81 81),Z6502,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u112 Z2071 112),Z7502,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u113 Z2937 113)⟩,⟨⟨Z618,Z5265,Z618,Z618⟩,⟨(R u96 Z1451 96),(R Z6875 u118 118),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u123 Z2231 123),Z7666,(R u123 Z2231 123),(R u123 Z2231 123)⟩,Z3147⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5883,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1574 32),(R (R Z7073 u35 35) u99 99),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u48 Z2349 48),Z3463⟩⟩,⟨⟨⟨Z247,Z4763,Z247,Z247⟩,⟨Z1151,Z6306,Z1151,Z1151⟩,⟨Z1931,(R Z7378 u118 118),Z1931,Z1931⟩,(R u116 Z2672 116)⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5097,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨Z1340,(R (R (R Z6582 u35 35) u99 99) u118 118),Z1340,Z1340⟩,⟨Z2136,(R Z7547 u118 118),Z2136,Z2136⟩,Z2988⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5418,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1484,(R (R Z6923 u35 35) u99 99),Z1484,Z1484⟩,⟨(R u112 Z2275 112),Z7705,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3184⟩,⟨⟨Z936,Z6034,Z936,Z936⟩,⟨(R u32 Z1628 32),(R (R Z7138 u35 35) u99 99),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u112 Z2389 112),Z3618⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4808,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u119 Z1194 119),Z6370,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R Z1973 u118 118),Z7424,(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z2754⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z5146,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨Z1360,(R Z6678 u118 118),Z1360,Z1360⟩,⟨Z2166,Z7594,Z2166,Z2166⟩,(R u123 Z3038 123)⟩,⟨⟨Z706,Z5455,Z706,Z706⟩,⟨Z1508,(R Z6966 u118 118),Z1508,Z1508⟩,⟨Z2310,(R Z7760 u118 118),Z2310,Z2310⟩,(R u119 Z3257 119)⟩,⟨⟨Z1016,Z6074,Z1016,Z1016⟩,⟨(R u96 Z1652 96),Z7202,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u112 Z2431 112),Z3724⟩⟩,⟨⟨⟨(R u67 Z343 67),Z4928,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨(R u96 Z1241 96),Z6450,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2030,(R (R Z7453 u35 35) u99 99),Z2030,Z2030⟩,(R u119 (R Z2836 u115 115) 119)⟩,⟨⟨Z579,Z5214,Z579,Z579⟩,⟨(R u123 Z1405 123),Z6811,(R u123 Z1405 123),(R u123 Z1405 123)⟩,⟨Z2185,(R Z7638 u118 118),Z2185,Z2185⟩,(R u116 Z3092 116)⟩,⟨⟨Z749,Z5603,Z749,Z749⟩,⟨(R u32 Z1531 32),(R (R Z7001 u35 35) u99 99),(R u32 Z1531 32),(R u32 Z1531 32)⟩,Z2333,Z3395⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R Z6150 u118 118),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R (R Z1761 u66 66) u97 97),Z7237,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,(R u112 Z2473 112),Z3829⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z3886,(R (R (R Z164 u2 2) u3 3) u132 132),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨Z1124,Z6250,Z1124,Z1124⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R Z7323 u35 35) u99 99),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,(R u116 (R u113 Z2552 113) 116)⟩,⟨⟨Z401,Z5066,Z401,Z401⟩,⟨Z1312,Z6538,Z1312,Z1312⟩,⟨Z2083,Z7512,Z2083,Z2083⟩,Z2959⟩,⟨⟨Z634,Z5277,Z634,Z634⟩,⟨Z1466,Z6902,Z1466,Z1466⟩,⟨(R u48 Z2247 48),(R Z7679 u118 118),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3155⟩,⟨⟨Z883,Z5962,Z883,Z883⟩,⟨(R u32 Z1580 32),(R (R Z7098 u35 35) u99 99),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u48 Z2359 48),Z3510⟩⟩,⟨⟨⟨Z267,Z4775,Z267,Z267⟩,⟨Z1165,(R (R Z6315 u35 35) u99 99),Z1165,Z1165⟩,⟨Z1942,Z7404,Z1942,Z1942⟩,(R u116 (R Z2676 u115 115) 116)⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z5107,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨Z1347,(R (R Z6591 u35 35) u99 99),Z1347,Z1347⟩,⟨Z2143,Z7568,Z2143,Z2143⟩,Z2993⟩,⟨⟨Z677,Z5432,Z677,Z677⟩,⟨Z1489,Z6943,Z1489,Z1489⟩,⟨(R u112 Z2285 112),Z7715,(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R Z3206 u118 118)⟩,⟨⟨(R (R (R Z957 u3 3) u17 17) u147 147),Z6046,(R (R (R Z957 u3 3) u17 17) u147 147),(R (R (R Z957 u3 3) u17 17) u147 147)⟩,⟨(R u32 Z1638 32),Z7149,(R u32 Z1638 32),(R u32 Z1638 32)⟩,(R u48 Z2403 48),Z3653⟩⟩,⟨⟨⟨Z310,Z4821,Z310,Z310⟩,⟨(R u32 Z1206 32),Z6402,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1977,Z7433,Z1977,Z1977⟩,(R (R (R Z2759 u50 50) u53 53) u182 182)⟩,⟨⟨Z545,Z5167,Z545,Z545⟩,⟨(R Z1383 u59 59),(R (R Z6722 u35 35) u99 99),(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨Z2170,(R (R (R Z7600 u35 35) u99 99) u118 118),Z2170,Z2170⟩,(R u123 (R Z3049 u115 115) 123)⟩,⟨⟨Z720,Z5468,Z720,Z720⟩,⟨Z1512,Z6979,Z1512,Z1512⟩,⟨Z2314,(R (R Z7773 u35 35) u99 99),Z2314,Z2314⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u116 Z1024 116),Z6098,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u96 Z1656 96),Z7214,(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u112 Z2435 112),Z3758⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4955,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1247 96),(R (R Z6459 u35 35) u99 99),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2039 48),(R (R Z7460 u35 35) u99 99),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R (R Z2865 u52 52) u55 55)⟩,⟨⟨Z591,Z5236,Z591,Z591⟩,⟨(R u32 Z1420 32),Z6826,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2189,Z7645,Z2189,Z2189⟩,Z3115⟩,⟨⟨Z764,Z5700,Z764,Z764⟩,⟨(R u96 Z1546 96),(R (R Z7008 u35 35) u99 99),(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z2337,Z3434⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z6175,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R (R Z1839 u35 35) u52 52),Z7245,(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,(R u112 Z2477 112),Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3864,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨Z1098,Z6188,Z1098,Z1098⟩,⟨Z1857,(R (R (R Z7260 u35 35) u99 99) u118 118),Z1857,Z1857⟩,(R u112 Z2482 112)⟩,⟨⟨Z366,Z5007,Z366,Z366⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z6482,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2050 48),Z7487,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u113 Z2924 113)⟩,⟨⟨Z606,Z5258,Z606,Z606⟩,⟨(R u32 Z1431 32),(R (R Z6848 u35 35) u99 99),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2212 u59 59),(R (R Z7653 u35 35) u99 99),(R Z2212 u59 59),(R Z2212 u59 59)⟩,Z3132⟩,⟨⟨Z774,Z5738,Z774,Z774⟩,⟨(R u96 Z1557 96),Z7042,(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2342,Z3452⟩⟩,⟨⟨⟨(R u67 Z175 67),Z4744,(R u67 Z175 67),(R u67 Z175 67)⟩,⟨Z1138,(R Z6274 u118 118),Z1138,Z1138⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R Z7353 u35 35) u99 99),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,(R u116 Z2665 116)⟩,⟨⟨Z471,Z5071,Z471,Z471⟩,⟨Z1325,(R (R Z6570 u35 35) u99 99),Z1325,Z1325⟩,⟨Z2110,(R (R Z7531 u35 35) u99 99),Z2110,Z2110⟩,(R (R (R Z2971 u50 50) u57 57) u186 186)⟩,⟨⟨Z647,Z5303,Z647,Z647⟩,⟨Z1475,(R (R Z6908 u35 35) u99 99),Z1475,Z1475⟩,⟨(R u48 Z2255 48),(R Z7692 u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3164⟩,⟨⟨Z920,(R (R Z5994 u35 35) u99 99),Z920,Z920⟩,⟨(R u96 Z1601 96),(R (R Z7109 u35 35) u99 99),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2376 112),Z3572⟩⟩,⟨⟨⟨Z287,Z4794,Z287,Z287⟩,⟨(R u119 Z1181 119),(R Z6330 u118 118),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1955,Z7412,Z1955,Z1955⟩,(R u119 (R u113 Z2719 113) 119)⟩,⟨⟨Z512,Z5133,Z512,Z512⟩,⟨Z1353,(R (R Z6600 u35 35) u99 99),Z1353,Z1353⟩,⟨Z2154,Z7578,Z2154,Z2154⟩,Z2998⟩,⟨⟨Z694,Z5437,Z694,Z694⟩,⟨Z1500,Z6951,Z1500,Z1500⟩,⟨Z2302,(R (R (R Z7736 u35 35) u99 99) u118 118),Z2302,Z2302⟩,(R Z3234 u59 59)⟩,⟨⟨Z989,Z6063,Z989,Z989⟩,⟨(R u96 Z1645 96),Z7189,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u48 Z2408 48),Z3672⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z4904,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R u32 Z1218 32),(R (R Z6415 u35 35) u99 99),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u119 Z2006 119),Z7441,(R u119 Z2006 119),(R u119 Z2006 119)⟩,(R u119 Z2822 119)⟩,⟨⟨(R u67 Z556 67),Z5186,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R u123 Z1396 123),Z6756,(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨Z2178,(R Z7613 u118 118),Z2178,Z2178⟩,(R (R Z3077 u52 52) u59 59)⟩,⟨⟨Z736,Z5499,Z736,Z736⟩,⟨Z1517,Z6989,Z1517,Z1517⟩,⟨Z2326,(R (R (R Z7788 u35 35) u99 99) u118 118),Z2326,Z2326⟩,Z3333⟩,⟨⟨(R u116 Z1031 116),Z6122,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R (R Z1734 u2 2) u33 33) u162 162),(R Z7222 u118 118),(R (R (R Z1734 u2 2) u33 33) u162 162),(R (R (R Z1734 u2 2) u33 33) u162 162)⟩,(R u48 Z2458 48),Z3763⟩⟩⟩,⟨⟨⟨⟨Z141,Z3879,Z141,Z141⟩,⟨Z1102,(R (R Z6200 u35 35) u99 99),Z1102,Z1102⟩,⟨(R u116 Z1863 116),Z7269,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u112 Z2487 112)⟩,⟨⟨Z378,Z5058,Z378,Z378⟩,⟨(R (R Z1301 u73 73) u81 81),(R (R Z6498 u35 35) u99 99),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u112 Z2065 112),(R (R Z7492 u35 35) u99 99),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u123 (R u113 Z2933 113) 123)⟩,⟨⟨Z614,Z5262,Z614,Z614⟩,⟨(R u96 Z1445 96),(R (R Z6855 u35 35) u99 99),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u123 Z2225 123),Z7660,(R u123 Z2225 123),(R u123 Z2225 123)⟩,Z3139⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5746,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1561 96),(R Z7048 u118 118),(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2346,Z3458⟩⟩,⟨⟨⟨Z186,Z4757,Z186,Z186⟩,⟨(R Z1146 u118 118),Z6298,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1925,(R (R (R Z7365 u35 35) u99 99) u118 118),Z1925,Z1925⟩,(R u116 Z2669 116)⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z5089,(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨Z1337,(R (R Z6575 u35 35) u99 99),Z1337,Z1337⟩,⟨(R (R Z2133 u73 73) u97 97),(R (R Z7538 u35 35) u99 99),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,Z2984⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5314,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1479,Z6914,Z1479,Z1479⟩,⟨(R u112 Z2269 112),(R (R (R Z7700 u35 35) u99 99) u118 118),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3176⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z6018,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u96 Z1606 96),(R (R Z7128 u35 35) u99 99),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2386 112),Z3615⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4803,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u119 Z1189 119),Z6358,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨Z1968,Z7416,Z1968,Z1968⟩,(R u113 Z2726 113)⟩,⟨⟨Z531,Z5143,Z531,Z531⟩,⟨Z1357,Z6626,Z1357,Z1357⟩,⟨Z2162,(R (R Z7588 u35 35) u99 99),Z2162,Z2162⟩,(R u123 Z3031 123)⟩,⟨⟨Z703,Z5441,Z703,Z703⟩,⟨Z1504,Z6961,Z1504,Z1504⟩,⟨Z2307,(R Z7743 u118 118),Z2307,Z2307⟩,(R u119 Z3252 119)⟩,⟨⟨Z1003,Z6069,Z1003,Z1003⟩,⟨(R u96 Z1649 96),(R Z7197 u118 118),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u112 Z2428 112),Z3715⟩⟩,⟨⟨⟨Z334,Z4916,Z334,Z334⟩,⟨(R u96 Z1232 96),Z6440,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u119 Z2019 119),(R Z7448 u118 118),(R u119 Z2019 119),(R u119 Z2019 119)⟩,(R u119 Z2833 119)⟩,⟨⟨Z565,Z5209,Z565,Z565⟩,⟨(R u123 Z1401 123),(R (R Z6784 u35 35) u99 99),(R u123 Z1401 123),(R u123 Z1401 123)⟩,⟨Z2182,(R (R Z7634 u35 35) u99 99),Z2182,Z2182⟩,(R u123 (R u116 Z3086 116) 123)⟩,⟨⟨Z740,Z5541,Z740,Z740⟩,⟨(R u32 Z1521 32),Z6994,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2330,(R Z7809 u118 118),Z2330,Z2330⟩,Z3341⟩,⟨⟨(R (R (R Z1063 u5 5) u17 17) u149 149),(R (R Z6136 u35 35) u99 99),(R (R (R Z1063 u5 5) u17 17) u149 149),(R (R (R Z1063 u5 5) u17 17) u149 149)⟩,⟨Z1749,Z7230,Z1749,Z1749⟩,(R u48 Z2466 48),Z3789⟩⟩⟩,⟨⟨⟨⟨Z161,Z3883,Z161,Z161⟩,⟨Z1114,Z6222,Z1114,Z1114⟩,⟨Z1873,(R (R Z7298 u35 35) u99 99),Z1873,Z1873⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,⟨⟨Z391,Z5063,Z391,Z391⟩,⟨(R (R Z1306 u73 73) u81 81),Z6506,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u112 Z2073 112),(R (R Z7503 u35 35) u99 99),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u113 Z2939 113)⟩,⟨⟨Z621,Z5266,Z621,Z621⟩,⟨(R u96 Z1452 96),Z6889,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2237 u99 99),(R Z7668 u118 118),(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z3152⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5907,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1575 32),Z7079,(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u48 Z2350 48),Z3464⟩⟩,⟨⟨⟨Z261,Z4768,Z261,Z261⟩,⟨Z1159,Z6310,Z1159,Z1159⟩,⟨Z1934,Z7401,Z1934,Z1934⟩,(R u116 Z2673 116)⟩,⟨⟨Z498,Z5103,Z498,Z498⟩,⟨Z1341,(R (R (R Z6583 u35 35) u99 99) u118 118),Z1341,Z1341⟩,⟨Z2138,Z7551,Z2138,Z2138⟩,Z2989⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5422,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1485,Z6934,Z1485,Z1485⟩,⟨(R u112 Z2279 112),(R Z7707 u118 118),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3191⟩,⟨⟨(R u51 Z943 51),Z6035,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R u32 Z1629 32),(R (R (R Z7140 u35 35) u99 99) u118 118),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u112 Z2390 112),Z3619⟩⟩,⟨⟨⟨Z300,Z4809,Z300,Z300⟩,⟨Z1195,Z6374,Z1195,Z1195⟩,⟨(R Z1974 u118 118),(R (R Z7425 u35 35) u99 99),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R (R (R Z2755 u50 50) u53 53) u182 182)⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5147,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨Z1363,(R Z6686 u118 118),Z1363,Z1363⟩,⟨Z2167,Z7596,Z2167,Z2167⟩,(R u123 Z3044 123)⟩,⟨⟨Z714,Z5459,Z714,Z714⟩,⟨Z1509,Z6971,Z1509,Z1509⟩,⟨Z2311,Z7767,Z2311,Z2311⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z1017,Z6076,Z1017,Z1017⟩,⟨(R u96 Z1653 96),(R (R Z7206 u35 35) u99 99),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u112 Z2432 112),Z3733⟩⟩,⟨⟨⟨(R u67 Z344 67),Z4932,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨(R u96 Z1242 96),Z6454,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2032 48),(R (R Z7454 u35 35) u99 99),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u119 (R Z2838 u115 115) 119)⟩,⟨⟨Z581,Z5217,Z581,Z581⟩,⟨Z1407,(R Z6813 u118 118),Z1407,Z1407⟩,⟨Z2186,Z7640,Z2186,Z2186⟩,Z3105⟩,⟨⟨Z761,Z5636,Z761,Z761⟩,⟨(R u32 Z1532 32),(R (R Z7002 u35 35) u99 99),(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2334,Z3397⟩,⟨⟨Z1070,Z6158,Z1070,Z1070⟩,⟨(R (R Z1762 u66 66) u97 97),Z7238,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,(R u112 Z2474 112),Z3830⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z4733,(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨Z1126,Z6254,Z1126,Z1126⟩,⟨Z1899,(R Z7327 u118 118),Z1899,Z1899⟩,(R u113 Z2556 113)⟩,⟨⟨Z403,Z5067,Z403,Z403⟩,⟨Z1315,(R Z6550 u118 118),Z1315,Z1315⟩,⟨Z2084,(R (R Z7513 u35 35) u99 99),Z2084,Z2084⟩,Z2965⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5280,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨Z1471,Z6903,Z1471,Z1471⟩,⟨(R u48 Z2248 48),(R Z7681 u118 118),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3156⟩,⟨⟨Z894,Z5963,Z894,Z894⟩,⟨(R u32 Z1581 32),Z7099,(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u48 Z2361 48),Z3512⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z4779,(R (R (R Z268 u2 2) u5 5) u134 134),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨(R Z1173 u55 55),(R (R Z6316 u35 35) u99 99),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1943,(R Z7406 u118 118),Z1943,Z1943⟩,(R u116 (R Z2677 u115 115) 116)⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z5110,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨Z1348,(R (R Z6592 u35 35) u99 99),Z1348,Z1348⟩,⟨Z2144,(R (R Z7569 u35 35) u99 99),Z2144,Z2144⟩,Z2994⟩,⟨⟨Z678,Z5433,Z678,Z678⟩,⟨Z1490,Z6946,Z1490,Z1490⟩,⟨(R u112 Z2286 112),(R Z7724 u118 118),(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R Z3208 u118 118)⟩,⟨⟨Z967,Z6048,Z967,Z967⟩,⟨(R u32 Z1640 32),(R Z7153 u118 118),(R u32 Z1640 32),(R u32 Z1640 32)⟩,(R u48 Z2404 48),Z3654⟩⟩,⟨⟨⟨Z320,Z4854,Z320,Z320⟩,⟨(R u32 Z1209 32),Z6404,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1981,Z7434,Z1981,Z1981⟩,(R u119 Z2815 119)⟩,⟨⟨(R u67 Z546 67),Z5178,(R u67 Z546 67),(R u67 Z546 67)⟩,⟨Z1388,Z6728,Z1388,Z1388⟩,⟨Z2171,(R (R Z7602 u35 35) u99 99),Z2171,Z2171⟩,(R u123 (R Z3050 u115 115) 123)⟩,⟨⟨Z721,Z5469,Z721,Z721⟩,⟨Z1513,Z6981,Z1513,Z1513⟩,⟨Z2315,(R (R Z7775 u35 35) u99 99),Z2315,Z2315⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z1027,Z6102,Z1027,Z1027⟩,⟨(R u96 Z1657 96),Z7216,(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u112 Z2436 112),Z3759⟩⟩,⟨⟨⟨Z353,Z4957,Z353,Z353⟩,⟨Z1254,(R (R Z6460 u35 35) u99 99),Z1254,Z1254⟩,⟨(R u48 Z2041 48),Z7471,(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u119 (R u116 Z2872 116) 119)⟩,⟨⟨Z593,Z5240,Z593,Z593⟩,⟨(R u32 Z1424 32),(R (R Z6830 u35 35) u99 99),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2193,(R Z7647 u118 118),Z2193,Z2193⟩,Z3121⟩,⟨⟨Z765,Z5712,Z765,Z765⟩,⟨(R u96 Z1547 96),Z7009,(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2338,Z3436⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z6178,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R Z1840 u35 35),(R (R Z7248 u35 35) u99 99),(R Z1840 u35 35),(R Z1840 u35 35)⟩,(R u112 Z2478 112),Z3860⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35996 ok35996)

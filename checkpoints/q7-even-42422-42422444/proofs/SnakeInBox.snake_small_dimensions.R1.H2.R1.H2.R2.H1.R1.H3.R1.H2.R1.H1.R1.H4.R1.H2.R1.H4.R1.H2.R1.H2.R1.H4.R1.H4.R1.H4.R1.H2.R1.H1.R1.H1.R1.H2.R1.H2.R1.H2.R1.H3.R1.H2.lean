import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s18577 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7896161319033439420456) (lf 90117) (lf 90117)) (node (lf 8389107771) (lf 1044946173620453388) (lf 8389107771) (lf 8389107771)) (lf 1810649) (lf 3473789)) (node (node (lf 82209907429036952849055752) (lf 9372081013107238862932) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 13691846853) (lf 111063828299798) (lf 13691846853) (lf 13691846853)) (lf 16712130775) (lf 7822122132363240767512)) (node (node (lf 1315079681447600132) (lf 107762944606258) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 114912858300615) (lf 13557334052) (lf 114912858300615) (lf 114912858300615)) (lf 3350935) (lf 7895963154052764991516)) (node (node (lf 7583703087) (lf 882780298319118344) (lf 7583703087) (lf 7583703087)) (node (lf 14564368585) (lf 137455328985138) (lf 14564368585) (lf 14564368585)) (lf 3473729) (lf 9371729702649489375262))) (node (node (node (lf 40134926016521) (lf 8855337970971087274030) (lf 40134926016521) (lf 40134926016521)) (node (lf 4228341791) (lf 90169483231246) (lf 4228341791) (lf 4228341791)) (lf 62129453998121) (lf 7822104113566684741648)) (node (node (lf 1252047977422454807) (lf 1044923633363648520) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 40136939708425) (lf 1108019656671526934) (lf 40136939708425) (lf 40136939708425)) (lf 9445854497302812360888) (lf 9297915701458217795608)) (node (node (lf 57727112241189) (lf 13288874054) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027448521) (lf 129753512558630) (lf 14027448521) (lf 14027448521)) (lf 3522833) (lf 7822239228152575868956)) (node (node (lf 168229171806259) (lf 111059801882632) (lf 168229171806259) (lf 168229171806259)) (node (lf 8389369947) (lf 134153572876356) (lf 8389369947) (lf 8389369947)) (lf 3457357) (lf 7896044219945569435678))) (node (node (node (lf 1155085) (lf 9298086854736732602422) (lf 1155085) (lf 1155085)) (node (lf 516153) (lf 1062958373240619022) (lf 516153) (lf 516153)) (lf 139104127393965) (lf 7895918111459421437968)) (node (node (lf 50031738740763) (lf 88520215707662) (lf 50031738740763) (lf 50031738740763)) (node (lf 7969930299079227113608) (lf 129755660206106) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 139105067245805) (lf 7896107267041817853976)) (node (node (lf 8560118009301034123400) (lf 6051162634893771505672) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 134704738771141) (lf 137454792523814) (lf 134704738771141) (lf 134704738771141)) (lf 3473693) (lf 8043681221830785957916)) (node (node (lf 93694038668630720082395158) (lf 135249057988616) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6376087639) (lf 15570911336) (lf 6376087639) (lf 6376087639)) (lf 3408225) (lf 8043735266125826129950))) (node (node (node (lf 1171471) (lf 7822347338732888768584) (lf 1171471) (lf 1171471)) (node (lf 1548465) (lf 1108015260235644942) (lf 1548465) (lf 1548465)) (lf 139104933028021) (lf 7896107262643771342864)) (node (node (lf 86441664369572614550765582) (lf 17247649818) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 112713566560397) (lf 9076545771971115532324) (lf 112713566560397) (lf 112713566560397)) (lf 1056893) (lf 6346391615862070296604)) (node (node (lf 1062952877965025444) (lf 1098953083653898248) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 135254830153943) (lf 135253487173682) (lf 135254830153943) (lf 135254830153943)) (lf 3522857) (lf 9298140883638609985564)) (node (node (lf 12416639145) (lf 1044912086343630860) (lf 12416639145) (lf 12416639145)) (node (lf 17114587295) (lf 16376496244) (lf 17114587295) (lf 17114587295)) (lf 3252619) (lf 9371729708147047514152)))) (node (node (node (node (lf 4630585349) (lf 8855401018067335692328) (lf 4630585349) (lf 4630585349)) (node (lf 8389107757) (lf 1062977064804352012) (lf 8389107757) (lf 8389107757)) (lf 1777825) (lf 3383707)) (node (node (lf 7674638256168252833928) (lf 134151224172660) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 47834058006599) (lf 13288128534) (lf 47834058006599) (lf 47834058006599)) (lf 17114783927) (lf 6198817661073102192664)) (node (node (lf 12081004709) (lf 127552006717490) (lf 12081004709) (lf 12081004709)) (node (lf 122609439694991) (lf 11006525476) (lf 122609439694991) (lf 122609439694991)) (lf 3514795) (lf 6862963500321660567580)) (node (node (lf 7583703057) (lf 129751499292680) (lf 7583703057) (lf 7583703057)) (node (lf 16711884953) (lf 9076689904751377694788) (lf 16711884953) (lf 16711884953)) (lf 3178821) (lf 7379517371482252951582))) (node (node (node (lf 110512261243017) (lf 9371873826633658515502) (lf 110512261243017) (lf 110512261243017)) (node (lf 8523341879) (lf 111060204273678) (lf 8523341879) (lf 8523341879)) (lf 16175145161) (lf 6198808649475800924176)) (node (node (lf 10330573028833030774806) (lf 137449759113224) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 99135754527527676485877768) (lf 1044925280483049498) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 140204578660539) (lf 7895990173451506008088)) (node (node (lf 89464347826477860678582280) (lf 127554154201170) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 16174948557) (lf 1044946175365283878) (lf 16174948557) (lf 16174948557)) (lf 3326231) (lf 7379535384781250838556)) (node (node (lf 11363716799950966136868) (lf 1107996568135319560) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 6241820701) (lf 129755929690182) (lf 6241820701) (lf 6241820701)) (lf 3195219) (lf 9297996769550045495326))) (node (node (node (lf 24740957921293) (lf 9371900852629469298742) (lf 24740957921293) (lf 24740957921293)) (node (lf 499761) (lf 129755929231374) (lf 499761) (lf 499761)) (lf 138554371571884) (lf 7600815242275805528080)) (node (node (lf 10404369013426501148682) (lf 1044923633766301710) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 119860593524939) (lf 129757942186010) (lf 119860593524939) (lf 119860593524939)) (lf 9445872513899808129212) (lf 8855364980474223640600)) (node (node (lf 483375) (lf 76974940848136) (lf 483375) (lf 483375)) (node (lf 14832804037) (lf 9076897053841562697766) (lf 14832804037) (lf 14832804037)) (lf 3490079) (lf 8043699236229295472668)) (node (node (lf 135252682408119) (lf 891789696731103244) (lf 135252682408119) (lf 135252682408119)) (node (lf 8523604055) (lf 16510435446) (lf 8523604055) (lf 8523604055)) (lf 3514795) (lf 8855401012569777553438))) (node (node (node (lf 43433863667727) (lf 8855392028460266979400) (lf 43433863667727) (lf 43433863667727)) (node (lf 1515681) (lf 16778379278) (lf 1515681) (lf 1515681)) (lf 138555110105268) (lf 7822347307946563190800)) (node (node (lf 270367) (lf 135250735710234) (lf 270367) (lf 270367)) (node (lf 130306155323589) (lf 11006263332) (lf 130306155323589) (lf 130306155323589)) (lf 2105597) (lf 7822131141761518780444)) (node (node (lf 8707709976289488437388) (lf 129751499096072) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1777753) (lf 671794) (lf 1777753) (lf 1777753)) (lf 3195187) (lf 6862945487022662680606)) (node (node (lf 16711622825) (lf 1107962482066341900) (lf 16711622825) (lf 16711622825)) (lf 778273) (lf 3375481) (lf 9297978760649094119464)))) (node (node (node (node (lf 1122313) (lf 9372026945722454507560) (lf 1122313) (lf 1122313)) (node (lf 16980091067) (lf 1108015260101427212) (lf 16980091067) (lf 16980091067)) (lf 1908935) (lf 3506559)) (node (node (lf 1745077) (lf 88519813054472) (lf 1745077) (lf 1745077)) (node (lf 118211393167559) (lf 671766) (lf 118211393167559) (lf 118211393167559)) (lf 2039929) (lf 7600770210677578252312)) (node (node (lf 161631296618535) (lf 107762944720964) (lf 161631296618535) (lf 161631296618535)) (node (lf 5436465225) (lf 15839035428) (lf 5436465225) (lf 5436465225)) (lf 3211529) (lf 7822203199355556839452)) (node (node (lf 16174686383) (lf 909834885995724808) (lf 16174686383) (lf 16174686383)) (node (lf 52232909905947) (lf 1044942872669470788) (lf 52232909905947) (lf 52232909905947)) (lf 3211591) (lf 8043600158137004769310))) (node (node (node (lf 109962438312073) (lf 9298122879135705120814) (lf 109962438312073) (lf 109962438312073)) (node (lf 12819325111) (lf 9529868302) (lf 12819325111) (lf 12819325111)) (lf 15638012073) (lf 7895909104260166680592)) (node (node (lf 972878685320454280) (lf 88520081686540) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 119310502125705) (lf 11140382746) (lf 119310502125705) (lf 119310502125705)) (lf 138555311210682) (lf 7896026202248525037592)) (node (node (lf 128104447402149) (lf 16778534994) (lf 128104447402149) (lf 128104447402149)) (node (lf 185823505580115) (lf 1107996570148585510) (lf 185823505580115) (lf 185823505580115)) (lf 3473689) (lf 8043618171436002656284)) (node (node (lf 16443154597) (lf 9127477256) (lf 16443154597) (lf 16443154597)) (node (lf 14832853205) (lf 15839313990) (lf 14832853205) (lf 14832853205)) (lf 3375445) (lf 7896107270340352737310))) (node (node (node (lf 81000834017446539126980612) (lf 9372026953419035902006) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1056817) (lf 1044913185855520782) (lf 1056817) (lf 1056817)) (lf 132507057856689) (lf 7822203192758487072784)) (node (node (lf 14832345229) (lf 107762944606230) (lf 14832345229) (lf 14832345229)) (node (lf 1679437) (lf 134156257230874) (lf 1679437) (lf 1679437)) (lf 14093889002893308837950) (lf 8855392002071987912728)) (node (node (lf 1417261) (lf 909805199181332488) (lf 1417261) (lf 1417261)) (node (lf 1761367) (lf 107757643006002) (lf 1761367) (lf 1761367)) (lf 3260709) (lf 7896161312436369653788)) (node (node (lf 3825655861) (lf 9395453964) (lf 3825655861) (lf 3825655861)) (node (lf 8523603999) (lf 129757942186066) (lf 8523603999) (lf 8523603999)) (lf 3285391) (lf 9298140884738121613342))) (node (node (node (lf 113261375783055) (lf 7896161339924160348238) (lf 113261375783055) (lf 113261375783055)) (node (lf 46734143692805) (lf 15837904918) (lf 46734143692805) (lf 46734143692805)) (lf 69827109511255) (lf 8043744265628499492880)) (node (node (lf 1319071) (lf 11007172644) (lf 1319071) (lf 1319071)) (node (lf 8117504253868195217548) (lf 8560172045895129923620) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3187075) (lf 9150296715071022415900)) (node (node (lf 105015105872015) (lf 7305649318299359805448) (lf 105015105872015) (lf 105015105872015)) (node (lf 5973385289) (lf 15570108466) (lf 5973385289) (lf 5973385289)) (lf 3424565) (lf 8043537107742221467678)) (node (node (lf 34638576115739) (lf 107761535320076) (lf 34638576115739) (lf 34638576115739)) (lf 1056849) (lf 3506553) (lf 7896107275837910876200)))) (node (node (node (node (lf 22541666164741) (lf 7896026214343152943150) (lf 22541666164741) (lf 22541666164741)) (node (lf 16980091053) (lf 9529638926) (lf 16980091053) (lf 16980091053)) (lf 1630375) (lf 6420151563962208682000)) (node (node (lf 30238650343447) (lf 882794046778015752) (lf 30238650343447) (lf 30238650343447)) (node (lf 1646665) (lf 135255768875030) (lf 1646665) (lf 1646665)) (lf 113643749955257345633878072) (lf 8855148807692109463576)) (node (node (lf 100067236446375) (lf 111063963279430) (lf 100067236446375) (lf 100067236446375)) (node (lf 7583965257) (lf 16778559524) (lf 7583965257) (lf 7583965257)) (lf 3408145) (lf 6862999529118679597084)) (node (node (lf 16174686377) (lf 107761266884616) (lf 16174686377) (lf 16174686377)) (node (lf 122060556427466) (lf 1062977068562448452) (lf 122060556427466) (lf 122060556427466)) (lf 3342663) (lf 7379535385880762466334))) (node (node (node (lf 106507) (lf 8043618184630142189620) (lf 106507) (lf 106507)) (node (lf 17114325175) (lf 8560172033800502018062) (lf 17114325175) (lf 17114325175)) (lf 136904835670185) (lf 6862900443329807499280)) (node (node (lf 50029725442059) (lf 141296640081932) (lf 50029725442059) (lf 50029725442059)) (node (lf 119310502109321) (lf 15838101530) (lf 119310502109321) (lf 119310502109321)) (lf 1711438235534524476) (lf 9371765728147973521432)) (node (node (lf 128105521160357) (lf 16779149473) (lf 128105521160357) (lf 128105521160357)) (node (lf 51132995625029) (lf 9076843010646034153510) (lf 51132995625029) (lf 51132995625029)) (lf 3277083) (lf 9371783744745506291740)) (node (node (lf 30239992635415) (lf 9076842994153359736840) (lf 30239992635415) (lf 30239992635415)) (node (lf 16980353229) (lf 135253218738246) (lf 16980353229) (lf 16980353229)) (lf 3359063) (lf 8043699237328807100446))) (node (node (node (lf 112160656195725) (lf 8855419042361449857082) (lf 112160656195725) (lf 112160656195725)) (node (lf 1564849) (lf 137448483602446) (lf 1564849) (lf 1564849)) (lf 2007157) (lf 9297978747454954586128)) (node (node (lf 52228882915351) (lf 8657453082) (lf 52228882915351) (lf 52228882915351)) (node (lf 130306155323595) (lf 2048026) (lf 130306155323595) (lf 130306155323595)) (lf 9445881521099733975230) (lf 9371909843336049639448)) (node (node (lf 130304812884133) (lf 1125977981295116296) (lf 130304812884133) (lf 130304812884133)) (node (lf 65426780905495) (lf 13556662322) (lf 65426780905495) (lf 65426780905495)) (lf 3260711) (lf 8043744272225569259548)) (node (node (lf 3825541145) (lf 8560036924712169029644) (lf 3825541145) (lf 3825541145)) (node (lf 14967070879) (lf 16375513170) (lf 14967070879) (lf 14967070879)) (lf 3506545) (lf 6715398561528040243240))) (node (node (node (lf 9346855575561) (lf 8855401042256591503444) (lf 9346855575561) (lf 9346855575561)) (node (lf 1459212463857246212) (lf 11140382742) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 1684415537855774774) (lf 6420169582758764707864)) (node (node (lf 1351717) (lf 111061815795750) (lf 1351717) (lf 1351717)) (node (lf 52232104501263) (lf 8560181053094384680996) (lf 52232104501263) (lf 52232104501263)) (lf 3260675) (lf 6862945485923151052828)) (node (node (lf 855780697969049742) (lf 7305658325498614562824) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14564384981) (lf 135255768875058) (lf 14564384981) (lf 14564384981)) (lf 3350935) (lf 8043555122140730982430)) (node (node (lf 12752224443) (lf 8560181039900245147660) (lf 12752224443) (lf 12752224443)) (lf 1827033) (lf 3375485) (lf 7896134297435675148328))))) (node (node (node (node (node (lf 17314168836) (lf 8855392010868080934952) (lf 17314168836) (lf 17314168836)) (node (lf 4094074909) (lf 13557137420) (lf 4094074909) (lf 4094074909)) (lf 1810641) (lf 3506557)) (node (node (lf 79724190736521) (lf 9298239994716249522262) (lf 79724190736521) (lf 79724190736521)) (node (lf 14228717765) (lf 107757643005974) (lf 14228717765) (lf 14228717765)) (lf 16712130743) (lf 7895909108658213191704)) (node (node (lf 99517413531813) (lf 108862456250418) (lf 99517413531813) (lf 99517413531813)) (node (lf 114912858300559) (lf 1107996570014367780) (lf 114912858300559) (lf 114912858300559)) (lf 3416479) (lf 8043537106642709839900)) (node (node (lf 3288702993) (lf 111059801620488) (lf 3288702993) (lf 3288702993)) (node (lf 16711885013) (lf 8560181070686570725444) (lf 16711885013) (lf 16711885013)) (lf 3506497) (lf 6862999530218191224862))) (node (node (node (lf 40134926082057) (lf 9298059828740921819182) (lf 40134926082057) (lf 40134926082057)) (node (lf 8523341883) (lf 8560036925811680657422) (lf 8523341883) (lf 8523341883)) (lf 1621357445551554600) (lf 7895891089861657165840)) (node (node (lf 1252047979033067543) (lf 10805641224) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 57730333745223) (lf 747687700647411738) (lf 57730333745223) (lf 57730333745223)) (lf 9445854497302812229816) (lf 9371702677753190219800)) (node (node (lf 57728185999399) (lf 1107994370789785670) (lf 57728185999399) (lf 57728185999399)) (node (lf 16174948559) (lf 11140481062) (lf 16174948559) (lf 16174948559)) (lf 3211543) (lf 7896026204447548293148)) (node (node (lf 1482805) (lf 1044946173352017928) (lf 1482805) (lf 1482805)) (node (lf 6241869853) (lf 135253084520516) (lf 6241869853) (lf 6241869853)) (lf 3359055) (lf 8043618172535514284062))) (node (node (node (lf 15944059559947) (lf 9371873831031705026614) (lf 15944059559947) (lf 15944059559947)) (node (lf 516145) (lf 108861181181966) (lf 516145) (lf 516145)) (lf 138554573168844) (lf 8043492064049366286352)) (node (node (lf 50031738707979) (lf 882794047180668942) (lf 50031738707979) (lf 50031738707979)) (node (lf 8560262142083443769480) (lf 13288128538) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 139105067180253) (lf 8855337958876459368472)) (node (node (lf 8560118009301034107016) (lf 7231754255613330292744) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14564368581) (lf 134151559610406) (lf 14564368581) (lf 14564368581)) (lf 3490077) (lf 8855337961075482624028)) (node (node (lf 93696104730989123407757334) (lf 16778330120) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8523604059) (lf 1108013065238921320) (lf 8523604059) (lf 8523604059)) (lf 3440993) (lf 8855392005370522796062))) (node (node (node (lf 25840603766799) (lf 8855365006862502707272) (lf 25840603766799) (lf 25840603766799)) (node (lf 1548449) (lf 137454792327182) (lf 1548449) (lf 1548449)) (lf 136905641074869) (lf 8043681215233716191248)) (node (node (lf 122608365592719) (lf 127554154201114) (lf 122608365592719) (lf 122608365592719)) (node (lf 130306960629963) (lf 1125991177313894436) (lf 130306960629963) (lf 130306960629963)) (lf 1056889) (lf 6715326497336932417564)) (node (node (lf 1062946280693858444) (lf 1107960283042856968) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 135254427492550) (lf 16778870834) (lf 135254427492550) (lf 135254427492550)) (lf 3309867) (lf 9371927859933582409756)) (node (node (lf 16711622839) (lf 129751767728140) (lf 16711622839) (lf 16711622839)) (node (lf 9371950412022486253726) (lf 16510713974) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3277175) (lf 7379517376979811090472)))) (node (node (node (node (lf 2483134469) (lf 9298122875837170237480) (lf 2483134469) (lf 2483134469)) (node (lf 8389107741) (lf 127552744914956) (lf 8389107741) (lf 8389107741)) (lf 1712289) (lf 3408255)) (node (node (lf 1286297) (lf 16778535041) (lf 1286297) (lf 1286297)) (node (lf 179225630408775) (lf 1654806) (lf 179225630408775) (lf 179225630408775)) (lf 140204310192311) (lf 6420178589958019465240)) (node (node (lf 1368103) (lf 135250735710258) (lf 1368103) (lf 1368103)) (node (lf 8191291231262545068174) (lf 127554355527716) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 3547567) (lf 8043555121041219354652)) (node (node (lf 11879702701) (lf 9127215112) (lf 11879702701) (lf 11879702701)) (node (lf 9150562459341049888920) (lf 129755929673796) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3293509) (lf 7527091324072197799966))) (node (node (node (lf 92369178460297) (lf 7896161322331974303790) (lf 92369178460297) (lf 92369178460297)) (node (lf 4228243487) (lf 78070828908558) (lf 4228243487) (lf 4228243487)) (lf 16175145129) (lf 6715317483540607893520)) (node (node (lf 84628054252200188107210760) (lf 88520081489932) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 114912455614661) (lf 11006148634) (lf 114912455614661) (lf 114912455614661)) (lf 139654890217690) (lf 8855220865286147522584)) (node (node (lf 89464347826477860678565896) (lf 15839010898) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14027432081) (lf 129755929428006) (lf 14027432081) (lf 14027432081)) (lf 3375385) (lf 7527109337371195686940)) (node (node (lf 12416622757) (lf 137452510576648) (lf 12416622757) (lf 12416622757)) (node (lf 8389369933) (lf 13557612614) (lf 8389369933) (lf 8389369933)) (lf 3277139) (lf 9371783745845017919518))) (node (node (node (lf 42333143965709) (lf 8855401025763917086774) (lf 42333143965709) (lf 42333143965709)) (node (lf 466993) (lf 13557153806) (lf 466993) (lf 466993)) (lf 1657395039200477232) (lf 7895963147455695224848)) (node (node (lf 33537051025421) (lf 10805690382) (lf 33537051025421) (lf 33537051025421)) (node (lf 13826097355) (lf 15570108442) (lf 13826097355) (lf 13826097355)) (lf 9445872510601273245884) (lf 9298086838244058185752)) (node (node (lf 385035) (lf 1125976881783472136) (lf 385035) (lf 385035)) (node (lf 16443482325) (lf 1126034058402234406) (lf 16443482325) (lf 16443482325)) (lf 3522847) (lf 7896134290838605381660)) (node (node (lf 135252279746726) (lf 9395421196) (lf 135252279746726) (lf 135252279746726)) (node (lf 6376054815) (lf 2048202) (lf 6376054815) (lf 6376054815)) (lf 3539297) (lf 9150548917749667250206))) (node (node (node (lf 9961593105864873598986) (lf 9298113886230101524552) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1450145) (lf 9076897040647423164430) (lf 1450145) (lf 1450145)) (lf 136355885252788) (lf 9298086833846011674640)) (node (node (lf 270365) (lf 882795697723179044) (lf 270365) (lf 270365)) (node (lf 130306155323533) (lf 1098968476816916516) (lf 130306155323533) (lf 130306155323533)) (lf 2105593) (lf 7895918118056491204636)) (node (node (lf 1433647) (lf 9127018504) (lf 1433647) (lf 1433647)) (node (lf 5973401685) (lf 135247849734194) (lf 5973401685) (lf 5973401685)) (lf 3277107) (lf 7600815249972386922526)) (node (node (lf 16711622809) (lf 137448349122572) (lf 16711622809) (lf 16711622809)) (lf 761945) (lf 3408249) (lf 9371765736944066543656)))) (node (node (node (node (lf 13745036271621) (lf 9372080988917983051816) (lf 13745036271621) (lf 13745036271621)) (node (lf 12685058221) (lf 134149814779916) (lf 12685058221) (lf 12685058221)) (lf 1908903) (lf 3539327)) (node (node (lf 14295474329) (lf 738678858701897736) (lf 14295474329) (lf 14295474329)) (node (lf 14430052551) (lf 15570108438) (lf 14430052551) (lf 14430052551)) (lf 66528440393833) (lf 7822131139562495524888)) (node (node (lf 161631833489447) (lf 129755526733892) (lf 161631833489447) (lf 161631833489447)) (node (lf 7583965263) (lf 137454792507428) (lf 7583965263) (lf 7583965263)) (lf 3244301) (lf 7895990175650529263644)) (node (node (lf 11879686313) (lf 882780299258789896) (lf 11879686313) (lf 11879686313)) (node (lf 1558297154291458130) (lf 13154009156) (lf 1558297154291458130) (lf 1558297154291458130)) (lf 3227975) (lf 8855256897381701435422))) (node (node (node (lf 900812294652559497) (lf 9298239972726016966702) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12819325103) (lf 1107963581577969678) (lf 12819325103) (lf 12819325103)) (lf 136905372803273) (lf 8043483056850111528976)) (node (node (lf 32437673631771) (lf 882794047046451212) (lf 32437673631771) (lf 32437673631771)) (node (lf 128107132035269) (lf 1107976775717404698) (lf 128107132035269) (lf 128107132035269)) (lf 139654822838458) (lf 8855256894083166552088)) (node (node (lf 128104447402121) (lf 15570575464) (lf 128104447402121) (lf 128104447402121)) (node (lf 185823505596499) (lf 11140743206) (lf 185823505596499) (lf 185823505596499)) (lf 3490073) (lf 8855274910680699322396)) (node (node (lf 1499191) (lf 1098953083654389768) (lf 1499191) (lf 1499191)) (node (lf 14832853197) (lf 1099008064738984006) (lf 14832853197) (lf 14832853197)) (lf 3391829) (lf 8043681222930297585694))) (node (node (node (lf 112711552868493) (lf 8043681238323460374586) (lf 112711552868493) (lf 112711552868493)) (node (lf 96718788214909369626001440) (lf 129751902208014) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1153054011597390000) (lf 9297942718657935556624)) (node (node (lf 990895282853224588) (lf 15839010838) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1495245659191222284) (lf 135255768875034) (lf 1495245659191222284) (lf 1495245659191222284)) (lf 140204578889951) (lf 9298113859841822457880)) (node (node (lf 3020201997) (lf 639585919380340744) (lf 3020201997) (lf 3020201997)) (node (lf 65426781003847) (lf 13153894450) (lf 65426781003847) (lf 65426781003847)) (lf 3309861) (lf 8043735265026314502172)) (node (node (lf 3825655849) (lf 7231862344203410636812) (lf 3825655849) (lf 3825655849)) (node (lf 14967070935) (lf 15570108498) (lf 14967070935) (lf 14967070935)) (lf 3375473) (lf 9371927861033094037534))) (node (node (node (lf 927837191354318991) (lf 8855392031758801862734) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1459212463857270853) (lf 213014) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 69826975031351) (lf 9298122862643030704144)) (node (node (lf 1319069) (lf 1107975679092113444) (lf 1319069) (lf 1319069)) (node (lf 8707854109071898083468) (lf 1062957275205369892) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3195139) (lf 9297870667660967264284)) (node (node (lf 104465417232550) (lf 8560027915313891016712) (lf 104465417232550) (lf 104465417232550)) (node (lf 5973385241) (lf 137454523580466) (lf 5973385241) (lf 5973385241)) (lf 3359031) (lf 9297915704756752678942)) (node (node (lf 4228341787) (lf 1126007668377944076) (lf 4228341787) (lf 4228341787)) (lf 663585) (lf 3539321) (lf 8855337967672552390696)))) (node (node (node (node (lf 40133852209157) (lf 8043618181331607306286) (lf 40133852209157) (lf 40133852209157)) (node (lf 16980091037) (lf 78070828711950) (lf 16980091037) (lf 16980091037)) (lf 135255501095078) (lf 6715299469142098378768)) (node (node (lf 47830836387863) (lf 891801246032773128) (lf 47830836387863) (lf 47830836387863)) (node (lf 44535120453701) (lf 16375513110) (lf 44535120453701) (lf 44535120453701)) (lf 136905775554793) (lf 9297870665461944008728)) (node (node (lf 1384489) (lf 108862456348742) (lf 1384489) (lf 1384489)) (node (lf 5436416017) (lf 1126035157779660836) (lf 5436416017) (lf 5436416017)) (lf 3440913) (lf 8043591149838238384156)) (node (node (lf 32439284441139) (lf 9076680864566774104072) (lf 32439284441139) (lf 32439284441139)) (node (lf 137453853442267) (lf 127556503011396) (lf 137453853442267) (lf 137453853442267)) (lf 3490121) (lf 7527109338470707314718))) (node (node (node (lf 1812062219) (lf 8043618185729653817398) (lf 1812062219) (lf 1812062219)) (node (lf 12819226783) (lf 107761669537806) (lf 12819226783) (lf 12819226783)) (lf 139104396091597) (lf 7379409277394614468624)) (node (node (lf 50031738724379) (lf 1044923633632083980) (lf 50031738724379) (lf 50031738724379)) (node (lf 128106595131529) (lf 409626) (lf 128106595131529) (lf 128106595131529)) (lf 14020102025498824769596) (lf 8043618169236979400728)) (node (node (lf 128104447385737) (lf 16510099574) (lf 128104447385737) (lf 128104447385737)) (node (lf 64327135158341) (lf 1126027461332369446) (lf 64327135158341) (lf 64327135158341)) (lf 3293467) (lf 7600959364060951412764)) (node (node (lf 65424633258023) (lf 15838806024) (lf 65424633258023) (lf 65424633258023)) (node (lf 14832738461) (lf 16778838086) (lf 14832738461) (lf 14832738461)) (lf 3359067) (lf 7822347315643144585246))) (node (node (node (lf 112161729937549) (lf 9150566947541339553850) (lf 112161729937549) (lf 112161729937549)) (node (lf 1564833) (lf 127552879132686) (lf 1564833) (lf 1564833)) (lf 68727597867061) (lf 8043618164838932889616)) (node (node (lf 34636696870927) (lf 107762944606234) (lf 34636696870927) (lf 34636696870927)) (node (lf 114912724082829) (lf 747687701452734500) (lf 114912724082829) (lf 114912724082829)) (lf 1153061709118423230) (lf 9298239960631389061144)) (node (node (lf 130303739076749) (lf 738665108095549448) (lf 130303739076749) (lf 130303739076749)) (node (lf 103367511432038939215052822) (lf 127556905664562) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3309863) (lf 8855401011470265925660)) (node (node (lf 8120639529) (lf 91268860657676) (lf 8120639529) (lf 8120639529)) (node (lf 14967038159) (lf 16509747282) (lf 14967038159) (lf 14967038159)) (lf 3539313) (lf 7822203205952626606120))) (node (node (node (lf 44533509398537) (lf 9298122900026426048596) (lf 44533509398537) (lf 44533509398537)) (node (lf 117111747322053) (lf 5503336470) (lf 117111747322053) (lf 117111747322053)) (lf 17114800375) (lf 6715317487938654404632)) (node (node (lf 29139809902597) (lf 91270270304294) (lf 29139809902597) (lf 29139809902597)) (node (lf 12322848423588720590862) (lf 1062958374717014052) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 3293443) (lf 7379454319987958022172)) (node (node (lf 104465350049934) (lf 8560036922513145774088) (lf 104465350049934) (lf 104465350049934)) (node (lf 14564384969) (lf 16779149362) (lf 14564384969) (lf 14564384969)) (lf 3375425) (lf 6862972508620426952734)) (node (node (lf 4094124085) (lf 108861046964236) (lf 4094124085) (lf 4094124085)) (lf 1827025) (lf 3391869) (lf 8855364989270316662824))))) (node (node (node (node (node (lf 872488965) (lf 9298113868637915480104) (lf 872488965) (lf 872488965)) (node (lf 8389107765) (lf 129751767990284) (lf 8389107765) (lf 8389107765)) (lf 1810593) (lf 3539325)) (node (node (lf 114908697043081) (lf 9372081028500401651824) (lf 114908697043081) (lf 114908697043081)) (node (lf 14228750533) (lf 13153894422) (lf 14228750533) (lf 14228750533)) (lf 136905775308983) (lf 8043483061248158040088)) (node (node (lf 11544101029) (lf 10805198898) (lf 11544101029) (lf 11544101029)) (node (lf 122609439695047) (lf 137452510806052) (lf 122609439695047) (lf 122609439695047)) (lf 3449251) (lf 9297915703657241051164)) (node (node (lf 3288670225) (lf 74772294025224) (lf 3288670225) (lf 3288670225)) (node (lf 16711885001) (lf 108864805060676) (lf 16711885001) (lf 16711885001)) (lf 3522881) (lf 8043591150937750011934))) (node (node (node (lf 9740205143287027277828) (lf 7822347324439237607470) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 4228309039) (lf 91268994875406) (lf 4228309039) (lf 4228309039)) (lf 1621361843598065704) (lf 9297843639466133225488)) (node (node (lf 1252047979033116695) (lf 1098966828892192776) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 57729259986953) (lf 882795691481792538) (lf 57729259986953) (lf 57729259986953)) (lf 9445854497302006923448) (lf 7600842268271616311320)) (node (node (lf 57727112241161) (lf 127556906131560) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027448465) (lf 107763280150566) (lf 14027448465) (lf 14027448465)) (lf 3277079) (lf 8043600157037493141532)) (node (node (lf 31339638579237) (lf 129755929182216) (lf 31339638579237) (lf 31339638579237)) (node (lf 6241820749) (lf 16778821700) (lf 6241820749) (lf 6241820749)) (lf 3457359) (lf 8855274911780210950174))) (node (node (node (lf 15944059559941) (lf 7896161326730020814902) (lf 15944059559941) (lf 15944059559941)) (node (lf 516129) (lf 111060204535822) (lf 516129) (lf 516129)) (lf 138554573168812) (lf 6715371526736136437776)) (node (node (lf 10404224882845128286218) (lf 891801246435426318) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 8560262142083443753096) (lf 1654810) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 139105067180221) (lf 9298059816646293913624)) (node (node (lf 385069) (lf 909804099669688328) (lf 385069) (lf 385069)) (node (lf 16443449557) (lf 135251071254566) (lf 16443449557) (lf 16443449557)) (lf 3359007) (lf 9298059818845317169180)) (node (node (lf 104465954168998) (lf 7231763265011608305676) (lf 104465954168998) (lf 104465954168998)) (node (lf 6376087583) (lf 1933514) (lf 6376087583) (lf 6376087583)) (lf 3473761) (lf 9298113863140357341214))) (node (node (node (lf 43432789811215) (lf 9298086864632337252424) (lf 43432789811215) (lf 43432789811215)) (node (lf 2105533) (lf 134149948997646) (lf 2105533) (lf 2105533)) (lf 139104664330421) (lf 8855337954478412857360)) (node (node (lf 122058542678175) (lf 15839010842) (lf 122058542678175) (lf 122058542678175)) (node (lf 121509793849485) (lf 882795691481907236) (lf 121509793849485) (lf 121509793849485)) (lf 1056881) (lf 6862900449926877265948)) (node (node (lf 1062952877965025420) (lf 747672307484540936) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1108007568621101254) (lf 127550328815666) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3522863) (lf 9298239962830412316700)) (node (node (lf 12416622761) (lf 9395650572) (lf 12416622761) (lf 12416622761)) (node (lf 778333) (lf 2048236) (lf 778333) (lf 778333)) (lf 3309943) (lf 7822239234749645635624)))) (node (node (node (node (lf 4630618117) (lf 9371909852132142661672) (lf 4630618117) (lf 4630618117)) (node (lf 12685107381) (lf 9076842996352382992396) (lf 12685107381) (lf 12685107381)) (lf 9445732885817342951584) (lf 3441023)) (node (node (lf 1482905) (lf 725156514947497992) (lf 1482905) (lf 1482905)) (node (lf 179226167279687) (lf 127550328815638) (lf 179226167279687) (lf 179226167279687)) (lf 16577650871) (lf 6862900447727854010392)) (node (node (lf 30239724216359) (lf 891820489163980868) (lf 30239724216359) (lf 30239724216359)) (node (lf 999913480378695822) (lf 9076843009546522525732) (lf 999913480378695822) (lf 999913480378695822)) (lf 3383707) (lf 9297933718055750565916)) (node (node (lf 11879702697) (lf 1098953083654127624) (lf 11879702697) (lf 11879702697)) (node (lf 1794139) (lf 13557596228) (lf 1794139) (lf 1794139)) (lf 3342661) (lf 7822239229252087496734))) (node (node (node (lf 109961364504713) (lf 9298113871936450363438) (lf 109961364504713) (lf 109961364504713)) (node (lf 8523341871) (lf 1044913185855258638) (lf 8523341871) (lf 8523341871)) (lf 16712016073) (lf 6862891436130552741904)) (node (node (lf 10330573028833030774792) (lf 738678858970333196) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 119310502125765) (lf 91262820859930) (lf 119310502125765) (lf 119310502125765)) (lf 139654890217658) (lf 7600878297068635340824)) (node (node (lf 101716168335525) (lf 1318994) (lf 101716168335525) (lf 101716168335525)) (node (lf 16174948553) (lf 13557350438) (lf 16174948553) (lf 16174948553)) (lf 3408153) (lf 7822257242551085383708)) (node (node (lf 12685058213) (lf 1044909887320637448) (lf 12685058213) (lf 12685058213)) (node (lf 6241755165) (lf 1098989373041311814) (lf 6241755165) (lf 6241755165)) (lf 3293523) (lf 7600959365160463040542))) (node (node (node (lf 42334217707533) (lf 9150548930943806783542) (lf 42334217707533) (lf 42334217707533)) (node (lf 1056825) (lf 1098989369283215374) (lf 1056825) (lf 1056825)) (lf 13577380161131920359472) (lf 9297915697060171284496)) (node (node (lf 51129237069837) (lf 1107974028549603342) (lf 51129237069837) (lf 51129237069837)) (node (lf 14631403723) (lf 1108013059601661978) (lf 14631403723) (lf 14631403723)) (lf 2089087) (lf 9371873814539030609944)) (node (node (lf 483339) (lf 639585917232857096) (lf 483339) (lf 483339)) (node (lf 16443416773) (lf 1126035157913878566) (lf 16443416773) (lf 16443416773)) (lf 3178789) (lf 8043708243428550230044)) (node (node (lf 1107989974287311014) (lf 891789696731136012) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 8523604047) (lf 1108019662308687988) (lf 8523604047) (lf 8523604047)) (lf 3178857) (lf 8855419026968287068190))) (node (node (node (lf 95668115996815) (lf 8855401035659521736776) (lf 95668115996815) (lf 95668115996815)) (node (lf 9445588753034933305504) (lf 1126035156303265806) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 138554908508340) (lf 8855391997673941401616)) (node (node (lf 270361) (lf 891802896977936420) (lf 270361) (lf 270361)) (node (lf 130305886822541) (lf 137449959735332) (lf 130305886822541) (lf 130305886822541)) (lf 2105585) (lf 8043492070646436053020)) (node (node (lf 3154436111) (lf 738665109035188232) (lf 3154436111) (lf 3154436111)) (node (lf 5973401673) (lf 16777887794) (lf 5973401673) (lf 5973401673)) (lf 3309875) (lf 7822176178857304195102)) (node (node (lf 1531963) (lf 7305793435686459179020) (lf 1531963) (lf 1531963)) (lf 761937) (lf 3424633) (lf 8043618178033072422952)))) (node (node (node (node (lf 22541129293829) (lf 8043618180232095678508) (lf 22541129293829) (lf 22541129293829)) (node (lf 16980091061) (lf 135249326424076) (lf 16980091061) (lf 16980091061)) (lf 2023623) (lf 5756068777307456864272)) (node (node (lf 14295670937) (lf 747686057956655112) (lf 14295670937) (lf 14295670937)) (node (lf 14430101703) (lf 1108013059601661974) (lf 14430101703) (lf 14430101703)) (lf 113643749955258445950812216) (lf 7895918115857467949080)) (node (node (lf 161631833538599) (lf 1107993271278157892) (lf 161631833538599) (lf 161631833538599)) (node (lf 5436465169) (lf 134151425392676) (lf 5436465169) (lf 5436465169)) (lf 3244303) (lf 8043564128240474112028)) (node (node (lf 11879686289) (lf 8560172030501967134728) (lf 11879686289) (lf 11879686289)) (node (lf 138003542139083) (lf 1107993268392181828) (lf 138003542139083) (lf 138003542139083)) (lf 3260743) (lf 9150404802561591132190))) (node (node (node (lf 1006739467) (lf 9372026949020989390894) (lf 1006739467) (lf 1006739467)) (node (lf 12819325087) (lf 909834886398377998) (lf 12819325087) (lf 12819325087)) (lf 136905372803241) (lf 8855139796094808195088)) (node (node (lf 50029859676187) (lf 891801246301208588) (lf 50029859676187) (lf 50029859676187)) (node (lf 114912455598217) (lf 13556400154) (lf 114912455598217) (lf 114912455598217)) (lf 2072701) (lf 9150404799263056248856)) (node (node (lf 97318121808009) (lf 1108013062487457896) (lf 97318121808009) (lf 97318121808009)) (node (lf 1744981) (lf 1107976775717765158) (lf 1744981) (lf 1744981)) (lf 3522841) (lf 9150422815860589019164)) (node (node (lf 31339772796951) (lf 1107960283043348488) (lf 31339772796951) (lf 31339772796951)) (node (lf 14832853149) (lf 1108015263993741382) (lf 14832853149) (lf 14832853149)) (lf 3473749) (lf 8855337962174994251806))) (node (node (node (lf 112711552966797) (lf 8043699252721969889338) (lf 112711552966797) (lf 112711552966797)) (node (lf 1564861) (lf 9530130446) (lf 1564861) (lf 1564861)) (lf 1153054011328954544) (lf 7822239221555506102288)) (node (node (lf 17044242358287) (lf 1318934) (lf 17044242358287) (lf 17044242358287)) (node (lf 12249052440094493409292) (lf 16375513114) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 140204578889919) (lf 9371900836136794882072)) (node (node (lf 130304007577765) (lf 8559928836122088685576) (lf 130304007577765) (lf 130304007577765)) (node (lf 47834326425623) (lf 1107993268392067122) (lf 47834326425623) (lf 47834326425623)) (lf 3162407) (lf 8855392004271011168284)) (node (node (lf 3825655833) (lf 1125990076191637516) (lf 3825655833) (lf 3825655833)) (node (lf 14967070927) (lf 1933394) (lf 14967070927) (lf 14967070927)) (lf 3457393) (lf 9298239963929923944478))) (node (node (node (lf 113261375897743) (lf 9371909873022863589454) (lf 113261375897743) (lf 113261375897743)) (node (lf 1459208065542299652) (lf 882795691481792534) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 1684415537923154006) (lf 9298239956233342550032)) (node (node (lf 1319065) (lf 882796797234806822) (lf 1319065) (lf 1319065)) (node (lf 1695823) (lf 107763145932836) (lf 1695823) (lf 1695823)) (lf 3219847) (lf 9371657643955939688476)) (node (node (lf 96768768655502) (lf 747672308289945608) (lf 96768768655502) (lf 96768768655502)) (node (lf 5973286937) (lf 1933362) (lf 5973286937) (lf 5973286937)) (lf 3424567) (lf 6862963501421172195358)) (node (node (lf 3959840795) (lf 909835985775804428) (lf 3959840795) (lf 3959840795)) (lf 106390194915959185433296928) (lf 3187075) (lf 9298059825442386935848)))) (node (node (node (node (lf 22541666230281) (lf 7600959373956556062766) (lf 22541666230281) (lf 22541666230281)) (node (lf 1564735) (lf 129751901749262) (lf 1564735) (lf 1564735)) (lf 1908841) (lf 7379382255796850196496)) (node (node (lf 47832447000599) (lf 111061480046600) (lf 47832447000599) (lf 47832447000599)) (node (lf 48933166964805) (lf 16509747222) (lf 48933166964805) (lf 48933166964805)) (lf 136905775554777) (lf 6715371531134182948888)) (node (node (lf 26940786663461) (lf 1044943976006484038) (lf 26940786663461) (lf 26940786663461)) (node (lf 7583965201) (lf 111061814886438) (lf 7583965201) (lf 7583965201)) (lf 3457297) (lf 6863008536317934354460)) (node (node (lf 168228903354419) (lf 909835985507368968) (lf 168228903354419) (lf 168228903354419)) (node (lf 6241869909) (lf 15839297604) (lf 6241869909) (lf 6241869909)) (lf 3539273) (lf 7600896314765679738910))) (node (node (node (lf 122891) (lf 7896107283534492270646) (lf 122891) (lf 122891)) (node (lf 17114325167) (lf 9002893891570336563214) (lf 17114325167) (lf 17114325167)) (lf 139104396091565) (lf 7526983229984559317008)) (node (node (lf 32437673615371) (lf 10805673996) (lf 32437673615371) (lf 32437673615371)) (node (lf 128107668906121) (lf 135247849472026) (lf 128107668906121) (lf 128107668906121)) (lf 1711438235534327868) (lf 7600959361861928157208)) (node (node (lf 6789194545579406164104) (lf 2105594) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12544308438262711230546) (lf 15839051814) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 3391773) (lf 7822320292945868685340)) (node (node (lf 65424633258007) (lf 137454792278024) (lf 65424633258007) (lf 65424633258007)) (node (lf 16980353181) (lf 1654866) (lf 16980353181) (lf 16980353181)) (lf 3318163) (lf 9371873817837565493278))) (node (node (node (lf 112161730035853) (lf 9298140900131284402234) (lf 112161730035853) (lf 112161730035853)) (node (lf 2105535) (lf 15838855182) (lf 2105535) (lf 2105535)) (lf 1675407238955171892) (lf 7600959357463881646096)) (node (node (lf 52228882915343) (lf 108862456250394) (lf 52228882915343) (lf 52228882915343)) (node (lf 121509793849541) (lf 7231871364596804927524) (lf 121509793849541) (lf 121509793849541)) (lf 1153061708849987774) (lf 9372026936926361485336)) (node (node (lf 130304812884109) (lf 129751499063304) (lf 130304812884109) (lf 130304812884109)) (node (lf 1108007568621101254) (lf 1654834) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3326247) (lf 8855419025868775440412)) (node (node (lf 8120639513) (lf 9076545758776975998988) (lf 8120639513) (lf 8120639513)) (node (lf 17114587351) (lf 2048082) (lf 17114587351) (lf 17114587351)) (lf 3178869) (lf 7895990182247599030312))) (node (node (node (lf 82209907429036952849072140) (lf 9298239993616737894484) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 116561924391109) (lf 409622) (lf 116561924391109) (lf 116561924391109)) (lf 140204444672215) (lf 6862891440528599253016)) (node (node (lf 1315075283132653572) (lf 11141390374) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1504253957957607438) (lf 108862657576996) (lf 1504253957957607438) (lf 1504253957957607438)) (lf 3318163) (lf 7600815248872875294748)) (node (node (lf 3288719401) (lf 91268592222216) (lf 3288719401) (lf 3288719401)) (node (lf 16711885015) (lf 16375513138) (lf 16711885015) (lf 16711885015)) (lf 3408193) (lf 7379481342685233922078)) (node (node (lf 4094124077) (lf 9002902897670079692812) (lf 4094124077) (lf 4094124077)) (lf 2105567) (lf 3416479) (lf 9298086847040151207976))))) (node (node (node (node (node (lf 2483101701) (lf 9371900844932887904296) (lf 2483101701) (lf 2483101701)) (node (lf 4094009373) (lf 9395912716) (lf 4094009373) (lf 4094009373)) (lf 1777873) (lf 3359103)) (node (node (lf 7674638256168252850316) (lf 88520082333708) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1630279) (lf 1107993268392067094) (lf 1630279) (lf 1630279)) (lf 17114783959) (lf 9371648634557661675544)) (node (node (lf 12080971941) (lf 127554154201138) (lf 12080971941) (lf 12080971941)) (node (lf 113813078204559) (lf 129753378603044) (lf 113813078204559) (lf 113813078204559)) (lf 3482023) (lf 9371702679952213475356)) (node (node (lf 7583703081) (lf 1044909887320375304) (lf 7583703081) (lf 7583703081)) (node (lf 14564270233) (lf 9002902928456405270596) (lf 14564270233) (lf 14564270233)) (lf 3547567) (lf 6863008537417445982238))) (node (node (node (lf 9740205152083120300036) (lf 9298086850338686091310) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 4228309023) (lf 882783596854001678) (lf 4228309023) (lf 4228309023)) (lf 16712081641) (lf 5829873768000938803216)) (node (node (lf 1253401) (lf 1107974028146950152) (lf 1253401) (lf 1253401)) (node (lf 57729259970569) (lf 891802890870751258) (lf 57729259970569) (lf 57729259970569)) (lf 9445854496202495295672) (lf 7822203197156533583896)) (node (node (lf 57727112224777) (lf 1654945) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027432137) (lf 108862791794726) (lf 14027432137) (lf 14027432137)) (lf 3293463) (lf 9371765730346996776988)) (node (node (lf 64324987412517) (lf 13557104648) (lf 64324987412517) (lf 64324987412517)) (node (lf 8389369941) (lf 1126035159927144516) (lf 8389369941) (lf 8389369941)) (lf 3162451) (lf 9150422816960100646942))) (node (node (node (lf 42332338626565) (lf 9298113876334496874550) (lf 42332338626565) (lf 42332338626565)) (node (lf 499769) (lf 1044946173754671118) (lf 499769) (lf 499769)) (lf 131957301805228) (lf 7379454313390888255504)) (node (node (lf 10404368998033204142090) (lf 88520216166414) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 120410416455883) (lf 671770) (lf 120410416455883) (lf 120410416455883)) (lf 9445872513900345000124) (lf 7822347312344609701912)) (node (node (lf 368651) (lf 8559919828922833928200) (lf 368651) (lf 368651)) (node (lf 134705007206597) (lf 16778575910) (lf 134705007206597) (lf 134705007206597)) (lf 3440927) (lf 9371846795140289593372)) (node (node (lf 1107989974287311014) (lf 78074720927756) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 6376054863) (lf 16376217716) (lf 6376054863) (lf 6376054863)) (lf 3490145) (lf 8043744273325080887326))) (node (node (node (lf 43433863553039) (lf 7896161336625625464904) (lf 43433863553039) (lf 43433863553039)) (node (lf 1515697) (lf 135249460641806) (lf 1515697) (lf 1515697)) (lf 138555110105300) (lf 9298059812248247402512)) (node (node (lf 1318945) (lf 1318938) (lf 1318945) (lf 1318945)) (node (lf 130305886871693) (lf 111061680668708) (lf 130305886871693) (lf 130305886871693)) (lf 2105599) (lf 7526983236581629083676)) (node (node (lf 1062952877763625100) (lf 1044909887320178696) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 135254830145734) (lf 15838363698) (lf 135254830145734) (lf 135254830145734)) (lf 3162419) (lf 6715371534432717832222)) (node (node (lf 16711622837) (lf 1098955282677383180) (lf 16711622837) (lf 16711622837)) (node (lf 778329) (lf 135256305746036) (lf 778329) (lf 778329)) (lf 3342711) (lf 7896026211044618059816)))) (node (node (node (node (lf 4630814725) (lf 9298239969427482083368) (lf 4630814725) (lf 4630814725)) (node (lf 12685107373) (lf 15838838796) (lf 12685107373) (lf 12685107373)) (lf 2023657) (lf 3473791)) (node (node (lf 1482909) (lf 725157614459142152) (lf 1482909) (lf 1482909)) (node (lf 179226167328839) (lf 15838363670) (lf 179226167328839) (lf 179226167328839)) (lf 1144050661371592886) (lf 7379409281792660979736)) (node (node (lf 1324087980348211239) (lf 111063829061700) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1712209) (lf 1126027461198151716) (lf 1712209) (lf 1712209)) (lf 3178761) (lf 6862972507520915324956)) (node (node (lf 11879702673) (lf 137448080687112) (lf 11879702673) (lf 11879702673)) (node (lf 51133398278171) (lf 137452511068228) (lf 51133398278171) (lf 51133398278171)) (lf 3162439) (lf 7896026205547059920926))) (node (node (node (lf 109962438246537) (lf 9371900848231422787630) (lf 109962438246537) (lf 109962438246537)) (node (lf 8523341855) (lf 129751901945870) (lf 8523341855) (lf 8523341855)) (lf 16712016041) (lf 7379400270195359711248)) (node (node (lf 14563877001) (lf 747686058225090572) (lf 14563877001) (lf 14563877001)) (node (lf 110514274869385) (lf 1044926379994693658) (lf 110514274869385) (lf 110514274869385)) (lf 1144052860663316666) (lf 7822239225953552613400)) (node (node (lf 92919941079177) (lf 135250735710290) (lf 92919941079177) (lf 92919941079177)) (node (lf 185823237144659) (lf 1098989370893828134) (lf 185823237144659) (lf 185823237144659)) (lf 3424537) (lf 7896044218846057807900)) (node (node (lf 16443220149) (lf 129751499554824) (lf 16443220149) (lf 16443220149)) (node (lf 8389369885) (lf 13288226886) (lf 8389369885) (lf 8389369885)) (lf 3342675) (lf 7822320294045380313118))) (node (node (node (lf 42333143932933) (lf 9298239977124063477814) (lf 42333143932933) (lf 42333143932933)) (node (lf 401441) (lf 137452510625806) (lf 401441) (lf 401441)) (lf 13577380161131920359472) (lf 7379481334988652527632)) (node (node (lf 10478164998020239958028) (lf 10804740118) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 14631420107) (lf 1933338) (lf 14631420107) (lf 14631420107)) (lf 1720445434923302974) (lf 7896161310237346398232)) (node (node (lf 1342104577880981514) (lf 7231763262812585050120) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 1098999269854716100) (lf 111063828299826) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 3195173) (lf 8855364982673246896156)) (node (node (lf 135252682399910) (lf 129751767531532) (lf 135252682399910) (lf 135252682399910)) (node (lf 6375989279) (lf 137455463907446) (lf 6375989279) (lf 6375989279)) (lf 3309929) (lf 9150566932148176764958))) (node (node (node (lf 113260302041231) (lf 9298239987019668127816) (lf 113260302041231) (lf 113260302041231)) (node (lf 1613893) (lf 90162369609750) (lf 1613893) (lf 1613893)) (lf 2023543) (lf 9371900831738748370960)) (node (node (lf 270353) (lf 111061681578020) (lf 270353) (lf 270353)) (node (lf 130306960629901) (lf 7305793448880598712356) (lf 130306960629901) (lf 130306960629901)) (lf 3162371) (lf 8855148809891132719132)) (node (node (lf 11142112670088899641358) (lf 7231862342004387381256) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 5973401625) (lf 129757942186034) (lf 5973401625) (lf 5973401625)) (lf 3326259) (lf 7895963155152276619294)) (node (node (lf 33539064487963) (lf 909834886264160268) (lf 33539064487963) (lf 33539064487963)) (lf 1056857) (lf 3449251) (lf 7600959370658021179432)))) (node (node (node (node (lf 40133315338245) (lf 7822239238048180518958) (lf 40133315338245) (lf 40133315338245)) (node (lf 12684992669) (lf 111060204044302) (lf 12684992669) (lf 12684992669)) (lf 2023591) (lf 5829855753602429288464)) (node (node (lf 116560313417880) (lf 88519813251080) (lf 116560313417880) (lf 116560313417880)) (node (lf 117661570236615) (lf 1933334) (lf 117661570236615) (lf 117661570236615)) (lf 113643749955258445145505848) (lf 8043492068447412797464)) (node (node (lf 100617059377319) (lf 137452108128324) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436448785) (lf 135250937036836) (lf 5436448785) (lf 5436448785)) (lf 3375377) (lf 9371729701549977747484)) (node (node (lf 16174686381) (lf 1062957273326321672) (lf 16174686381) (lf 16174686381)) (node (lf 138003676356811) (lf 137452107481156) (lf 138003676356811) (lf 138003676356811)) (lf 3293511) (lf 9371765731446508404766))) (node (node (node (lf 1812045835) (lf 9372080992216517935150) (lf 1812045835) (lf 1812045835)) (node (lf 17114325179) (lf 882783597793673230) (lf 17114325179) (lf 17114325179)) (lf 132506789159081) (lf 6198817656675055681552)) (node (node (lf 32437539397643) (lf 88520081948684) (lf 32437539397643) (lf 32437539397643)) (node (lf 128107668906181) (lf 127550328553498) (lf 128107668906181) (lf 128107668906181)) (lf 1711438235534524508) (lf 9297978751853001097240)) (node (node (lf 101716168319113) (lf 135255769227382) (lf 101716168319113) (lf 101716168319113)) (node (lf 48933972369477) (lf 127554489745446) (lf 48933972369477) (lf 48933972369477)) (lf 3244315) (lf 9297996768450533867548)) (node (node (lf 65424767508503) (lf 127552476479496) (lf 65424767508503) (lf 65424767508503)) (node (lf 14832804045) (lf 134153707094086) (lf 14832804045) (lf 14832804045)) (lf 3539285) (lf 7896125284738862252062))) (node (node (node (lf 94568470151309) (lf 8043735281518988918842) (lf 94568470151309) (lf 94568470151309)) (node (lf 1564857) (lf 1098956382189273102) (lf 1564857) (lf 1564857)) (lf 9445818463007429755056) (lf 7896026197850478526480)) (node (node (lf 34636696870935) (lf 3355713562) (lf 34636696870935) (lf 34636696870935)) (node (lf 114912724082885) (lf 16509747226) (lf 114912724082885) (lf 114912724082885)) (lf 140204578693311) (lf 8855401009271242670104)) (node (node (lf 130304007577741) (lf 9076437670186895654920) (lf 130304007577741) (lf 130304007577741)) (node (lf 65426781003799) (lf 13288128562) (lf 65426781003799) (lf 65426781003799)) (lf 3211559) (lf 9371900838335818137628)) (node (node (lf 3825639449) (lf 747674507313201164) (lf 3825639449) (lf 3825639449)) (node (lf 17114587355) (lf 135255768875090) (lf 17114587355) (lf 17114587355)) (lf 3482023) (lf 9372026940224896368670))) (node (node (node (lf 1187857) (lf 9298239990318203011150) (lf 1187857) (lf 1187857)) (node (lf 1459212463588810756) (lf 11006148630) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 1684412239320891446) (lf 5829873772398985314328)) (node (node (lf 1319057) (lf 891803996489564198) (lf 1319057) (lf 1319057)) (node (lf 44535523106831) (lf 891802891676336164) (lf 44535523106831) (lf 44535523106831)) (lf 3227907) (lf 6715371533333206204444)) (node (node (lf 104465417232526) (lf 7231871349203642138632) (lf 104465417232526) (lf 104465417232526)) (node (lf 8120901657) (lf 134156257230898) (lf 8120901657) (lf 8120901657)) (lf 3391803) (lf 7895981169550786134046)) (node (node (lf 11584834534455804051482) (lf 891789697536802828) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 1827037) (lf 3219847) (lf 7822347321140702724136)))) (node (node (node (node (lf 40133852274697) (lf 7822320302841473335342) (lf 40133852274697) (lf 40133852274697)) (node (lf 4228341815) (lf 9529671694) (lf 4228341815) (lf 4228341815)) (lf 66528037642281) (lf 7600743184681767469072)) (node (node (lf 47832447049751) (lf 88519813513224) (lf 47832447049751) (lf 47832447049751)) (node (lf 57729259987013) (lf 2048022) (lf 57729259987013) (lf 57729259987013)) (lf 136905641238745) (lf 7895963151853741735960)) (node (node (lf 22542605918217) (lf 129755660951622) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027448525) (lf 1044926379994791974) (lf 14027448525) (lf 14027448525)) (lf 3490065) (lf 7379517370382741323804)) (node (node (lf 168229171789875) (lf 108860778528776) (lf 168229171789875) (lf 168229171789875)) (node (lf 6241869901) (lf 137454792769604) (lf 6241869901) (lf 6241869901)) (lf 3391821) (lf 7822257243650597011486))) (node (node (node (lf 221195) (lf 7822347328837284118582) (lf 221195) (lf 221195)) (node (lf 17114325151) (lf 1126007668512161806) (lf 17114325151) (lf 17114325151)) (lf 132507057627309) (lf 7822131135164449013776)) (node (node (lf 50029859659787) (lf 1107974028415385612) (lf 50029859659787) (lf 50029859659787)) (node (lf 8560262142083443769540) (lf 13153894426) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 14020102025498824769596) (lf 7822320290746845429784)) (node (node (lf 8560118009301034123428) (lf 5239505895649074839560) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12544308438262711230532) (lf 1108015261846257702) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 3440925) (lf 7896107269240841109532)) (node (node (lf 65424633159703) (lf 134149546344456) (lf 65424633159703) (lf 65424633159703)) (node (lf 1826911) (lf 16778870866) (lf 1826911) (lf 1826911)) (lf 3375457) (lf 7896161313535881281566))) (node (node (node (lf 918828892453732493) (lf 9371927876426256826426) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1548473) (lf 1099008060980887566) (lf 1548473) (lf 1548473)) (lf 139104933028053) (lf 7822320286348798918672)) (node (node (lf 52231030431771) (lf 10805198874) (lf 52231030431771) (lf 52231030431771)) (node (lf 130305886871749) (lf 91270471270436) (lf 130305886871749) (lf 130305886871749)) (lf 1056895) (lf 9372080980121890029592)) (node (node (lf 846773498580074636) (lf 9126985736) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 122060287959238) (lf 134153975529522) (lf 122060287959238) (lf 122060287959238)) (lf 3457321) (lf 9150566931048665137180)) (node (node (lf 12416639157) (lf 1125991175703281676) (lf 12416639157) (lf 12416639157)) (node (lf 17114587343) (lf 15839592552) (lf 17114587343) (lf 17114587343)) (lf 3211639) (lf 9297942731852075089960))) (node (node (node (lf 82209907429036952849072136) (lf 9372026969911710318676) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 116561924391109) (lf 891820483057057814) (lf 116561924391109) (lf 116561924391109)) (lf 140204444672183) (lf 7600761203478323494936)) (node (node (lf 1315079681179164676) (lf 1107976778603741222) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 12322848423588720590862) (lf 1044946175231066148) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 3326211) (lf 7822176177757792567324)) (node (node (lf 3288719377) (lf 9076545756577952743432) (lf 3288719377) (lf 3288719377)) (node (lf 14564384921) (lf 16509747250) (lf 14564384921) (lf 14564384921)) (lf 3440961) (lf 7822203200455068467230)) (node (node (lf 4094124061) (lf 9076689873965052117004) (lf 4094124061) (lf 4094124061)) (lf 1826977) (lf 3441021) (lf 9371873823335123632168))))))
set_option maxRecDepth 524288 in
private def p18577 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x318e1468c618b120cba62dc3890949313e27e856d033930e619a832e8b8b17142b34c35834611aa615c2a10519256e4ad800914e9308e0938c21800e03f23d6c1810afd1c3610c84ca8d1701e400284f70a260142304c19d17fe0402303c20f02c917f62e38610899b06f40d081ed099917de2d6832e8beb13cc5f5828c8bdf112c2f0c59f0b81133623c8333099a0e3425945dd81d6181a2ebc31b18c91576076855c8353080c0d445d189c230d22e6c4e3189d139e0758c2087c3139c1f045cb8d161eb22e4c0eb184516f61b98c668b37138462d445b89c6116a227c4e5089d13ae275870c8b0f13ac615449989c6126224bc4e3092d133e26f84ce892b138c24a44b989c212e2040c0ef010101f6077807c815b03b405640a981da02a2055c0ed015512fe27084be896f138425b44bd89c212f2225c4e5089515962c385648af317242cd45498b921522001c579000515be2bc856e8a5315e4294453b8b7a14ea293c5bd0a4d16962eb85a48b43175c2d045758bde15d22bbc5fd0aed16ee30485ba8a73174429c45138bc2144a288c5f70a2117162fa85dc8b8717d42e643f58b960fd22e0c5c507e916fe2e183f48b0717041fa45818b7e0fd2129c58304a513fe2c08252800713fc00144f389e6000a03fc0ef00fd038607480e090bf139c63047d981ee318a276c0ef10bd13a62728c3885830e0416043b989d20ee2044c0f70111021e07b808681a703cc06940e581e2039222ac4ed08a9114e27684528633139418c44cb89d2132a253c4eb094d137627384dc894b13ac25244a389d6128a250c4eb0941136e27384da89b3139c26c44c989d21322263c4e9098d015610b80548b0b094c1fa87d90b0915362a6855482f7094c2c3858482eb05d412c817a80d700ec0354c6d85c205a22a7cbeb0a9d31ae1ac828e98d3124c23b4bf988ee16542f1c5d10bc515362fa854d01f924f608a84fb800613ec2ad425d84ba24f22c8c28f0a2b000c2c885f709e501ae06a806b00062fe428a4c6781d607640564c65803e060c0248c3698c706540434c6187ae13721aec3dd06b9317e19383b308191136272844c98bb13a40f384610945316e10584bc87c30f8411f840f09b9312e1fa8c4b01c1033e077804b075a033a62cc0eb040e0124067455d83ba0ddc28ec3f50a3a02a2282c55d0225076e07781dd06ee141403f412b83b604aa2cec2e100b1148629085870b39315e2ec851f8b92147a42fc189063a01f23e9c34d05051eae10584bb81d60ebc25d4763855e0a022a1c5c90a851ce63d587630e72030437a47ab8fa61eac05a885e98ab0c1c167454b84f60bca285c50b0a951f4e05d80b30fa5314e0d8815e98a30abc0164c3d81d6033a2afc5d70abd14f6076853c8a5f17bc297457f8afe094a61bc0ed187915ce29785ef0a3514263048572897730dc2a185090c0612ea627c1dd092a02b42f885338b9214ca227c181089d30de10580ce88b7116c61b4c4d8a1203b429980ac989715142df4c4987ea147629785ef0b85141e283851c988f174c2a2c6090a8914f6056853d019d31162b485df8bee177a27cc4f90005310e1a6828498830aec1404c3f8a1614820d4c0eb035130ce0d881088bab30cc07e453d8a7a17f4296459f8a0e17522b0c50b0ac1140e281859f05a530f604085058a36141429780ac98772fdc2c74c3983120c742274c37840a12fa61ac20b075e126425f85eb0bf717f42fd4c338aa6162e2de858a9863050420c82c28a6b142c29a4c2f820604fa60bc3330b57000c2d585d109f1143e2fa850e8abb157460b828c903b06e42ab47eb89ce0f7c206470d886a129a104c209040207f438642098e12082439b42c1864e0b02303c607019d0ed607983b50fd51a2e03380650d150b0613d82c08fd70f54206430b86420f543f5830b081a0b1c1c0828487fb0ff41ff826c88af13b422b47eb87620ecc14247ad8d22018c352457d8afa094a185c321061610323bec7ad00ce01943be47ad8f5a018c40e457b8af6094a185c2ad06151f6628585ca8bdb14142f6460787ea14f42fe85c087771fac11687d880ab03cc1dd805501a516ce2fe85b28b8f14242e383f48a1b0fd42df850d0c0e13422bdc57b185b182430345238bee148a29bc5e10a6d30ae21c84a68ae3064c109810302bd06a606781a90a7e17bc2b84c2984f60b121dcc3b90995309e11881f8825b06ac0968106816303d41c380b0984b03d40584c2384163082268c4df09a1308627083af04a6033c2be8c1f8bfa14f260ec44d04a617542eb85808b7318242dc4c1b8ba6168e30485a28a4b174429245978b7a165a27bc4f7000513f600184fb89fa13ea280c5010ab930662ae828f182f14042cc44f589ea164414745578aae045260ac1ed0959304e1a98c11851e303e19985898b2217dc2d444f18b1213c4277c4ef00053036170828484bb13a4273825c97db000c5f681009817067c60283308b5b16f42d64c098ba216aa132c2df08850976132825d03f212b2603c333034230162d685bd0ad9155e2ab84f50ad20682601c19d0ad213d42ab8112980306ec0d04bff8ace2ff62fa854c97f7069c0cf456b8ba215aa5fcc5e109ed2fde2fa858897eb07d40d04bf3810601c25f8c0ff17df000c5f6c54d0bea13ba5f5c5f70b212fa62fb855686330c640c384210899) (ReplayFast.packedGroup 6 0x35ae205826b08a5348e2f681d901ee03c4059864303fe039c26f82230ebd02de07881ef016603dc32185ed01ce03cc13184051a4602dc12081d503ba075c3c887cf0f0a355c3e6831d08fe1ce43b0846f090a1f1c1e484d10c22171c34b8c9188c2132a3b0c0f1016603dc32181ff081209a462e84a519221a5c3e8841d08b212fc300859f09d111fe1ff825b08fe137205bc1f3016d16de135825b02e515fe1ff825b0912137205bc1ef016603dc0788643081609ac05b818908a61f32232c4bf0fa102de0f780b301e21d843c285ed01ee190c0738d2303fe15fc29782531ac2150c0bd85b70c0a02dc13184051ad6132c22c84650f820ea46b6476181ce07bc0598d2303fe15fc29785ed0ec202b26b6c0ad019e0cfc0098c8a9ad707bc05980f10d2e166c3e84d67881609ac21b84569ac3007c0564d2381e2139427187cd1aae1f3a3b0c0f103de02cc07b86430bda102c135801f0f661d8427284290f991d860f780f1016617b407b8643003e1ecc00881a303fe102407380f30816094c2a180cf0eea1d843e0827b189b10c4162476181e603d469141ef81e6098c20280f51ac21d8426581ef120f118422f80968ebf00740c28c4c83df03cc6b0876101e21bb411085ed081609ac3af8d6708ae1d746b581fd03f607bc385871b1ada1c0c20f89069adb098c1358ccc9ad703cc07b8633063a06240ee84e301ce05ec2ed844a9ad312cc2644d67880a098c26484b31acb0ffc12d8d63881e13726b0c939096a12c26afc0d90151357623187529ab703dc078863903121e9239ac0f101e61e9c05a873499bf03c40798cde8cfb03c407980f50cfa02d43464d598ebe02cc3e7469781660ebc3e845ed81e203cc07a869701661a1224bc4e303ba0ddc2f684969aaf102c135843508ad31de04c81d518ee038266fccdf0f5135561708cd1059a346418582809aa70e341674179847a05e46a8c41709b9353e0a980fc9a9b03b407483550141031e29b80c69a97079c23184a69a9306540444d478076000a6a2c341068e10326a1c2df0599350601f80029a7f0b3418f82ce9a7b13042584d3b8646115269cc2c71a21212e67583d5059913d627a85a88f9303c407a884b0f92026436b4d3786ae301a69ac3550372301a699c0f701e201ba698c0f701e20c1c0374d2f853200b2696c11f0ba934ae054852f0afd34a610584be9a4f32640d04d2585ea01ba691c335012d3486153829f113515ce0ad810882cf190404c862282c7058c130816686cf07741bb80ab0ae601fa1b1c36707f20d8a0f0c063045603820c6c1e1031a045c0a04d1f83ba125268ec2e10501346e0ac815504d9023e047805c9a330c1c1654d1786aa0cba68ac3d5061909d614f82749a270f5c25484d89a230a14166828107020f541d8832108190dee1e9837a9a1f330c25f41e5821207940824137835604dc0834d0d854e09d2685c32d08a934260978d07820a084c0834c6d85be31b21bdc37b18bd341616e82ad0819340e0c9820f04d9340607b80f5025e00aa67fc5af065d33f601e800299f70d546084c8d823e0444646855499f303dc07a802a83230c8c0c8845499ef165c2e74cf588921114194845499e700142794cf1814a0a3c2948598997706e465d4483890632421bec37d0949161e0f4858683a3087c0e8857c99df0ebc676c5fb097933ae16f82ca885310a422b425d85da0a020c5c25d0315317e12e8c5e8617097418543b584ba0ed2206c25d081909b612e826c99d303540de878e99cf33240978053005d339617a82ce99c70b4417a82ca99c333643e84cdf816a1cda66ec03509f91de608d81068a1b0f44117850c8d071bac04c86828cf71b8c04d867a8eeb1d243dc80b310a91b86370877901761dd266dc083005930860e78c2099b321740598760826704cc0b94cd7801e09d22f6c5ed0b7d335619d827699a7022c02c4cc197de3302668c2e10595333e23784d0999b040c0b04279801e09e2665c1210221332609781048bab003c2ea4ca38236328a663c2d104e9331601d84fc998717ec2c147938d66026c3c94cc1801e03f2345c0350d1532fe2e98cbd985a133a65dc4fb022532e600284fc8a37146c65bc52f015931366268252996b0b9c1654cb384160ebc30184bc83c7078c2524cb181de17042df85070a5e01fc12580ac842f085c0b24caf8a2a0a2a0c7c18f011132b62fd857c995708340fc4ca9837a0682653c0e500e9062e109818b04d922e645c88b704d9238647088df04d932960dd819c9947068c0834ca18376289e089811b144d327e09d81069913041c235811b0922044c23b85e30ab1289e6448106929b289c150894c99030d5c6404c9d86a60a322bdc57b099d1f6619587d899370aec1414c998ad613e264bc4b1095a08e442f4211896612ac10884ca992b08542654c9183c6128a63ecc9100b117562ea8274839f31f42a941cb839e095c0e54c9383ea3002648c21702c1323e0928112991b2ff46104c8b89e209d2644c1a30339321e00484f6990b0a6413e4c71837a31c2641c335066132060df80a498ff0abc1414c21823e308263ec00709f931ee0df811498f3148c0524c778a92094a2fbc5f70bc931d60b6811498e70e341994c71834e0672637c299066a0a0a61cc29918720a0a2fec5fd099d319e152828c98cb0a041428299066a)) (q (ReplayFast.packedGroup 6 0x1aec2048081186e147c1b983770bb2215c24b844d083a352a38ec815107203dc32d80f50d7609a41358011003a007c3f68853020610c40a146e3897e0c5c661466383120c7460e460f81e603dc319873111ce02dc0c181890e1610f42bf45ef87fe096c26d45e1863a17842744503862e012c28185828997239c30780b71a7a116407880f301ea132c39c890701e203cc372822f078a337c1d085ef096d183e05b8d3d08b2239c07880f30176030426587390786088c2f486f3040212e42f7ccbd0bf117a607a80f3120d15fe07880f30eba02cc3e6454b91ce102413484a50bda03dc07a8435086600cc2a588a9003a008c331454b81e203cc38180b30ee1139e26c84e689db00740ec8081019605ea273c40904d2129407b865b01ea1aec21a84330fda00cc00e88a889b3102c135849b08a9132e1ff825b08f6136224bc8e7092e216a264c8e701e203cc670449781e203cc6ac449591ce03c4079883b0f0e02d438e448986a6319222bc2bf005910e625983ff04b63542214c189089508160c4831d0bdd05e617382cc816f02dc47241698276041206fccb70b7d02de07880f3016e037c06080bb01ea19dc1ff825b02d2137424384890dd61b8c04e88d482d312cc49c40df81ee03c4205826b01be18e40b4831d06361e94214879882d303c406f80b70cfa03cc37281690e6a0ddc10283a301ce05e439c83c30b8e098c2028d691966337a0bcc0b70cfa05a439a837703ba081407880f301be1b941d183ff01ce098c202825b0872171c2f8860309ba11bc0bc849488a714d40564439816e03c406f81ef87821e840f0c3ff04b6121c26e4169840a03c406f80b701e607bc0f0816907820f0c3d0847d0e71081607880df01e6102c13584e509be1e9439c8d6508ad078607880df01e61b9405b867d081209a41b9836f06ea1e7c3d0879908fa1ce40f08d5b08a610e425284a71a96121422f87830f0e337c10281d70452139a21cc1e11ab603c43d281ef01ee18e420e84390ed20074040851f0bb21132229c0f101ee18e407986e508161014020804b0a961e6a0f0c40b04d607820f7c0f101ee18e4205826b063a0c6c3d2879903c310cc22b4169816e03c407980df0dca0e8c07385c70b060fd43018c1f0b6614d405b80f101e6037c37280b9074619f4131840502d205e622c84cb0b36337a0b4c0f101ee18e407986e504c6101469487a90996117c230879f0f06075c1018d611ad9037e07b80f3016e02d43168d6b0e660c740c480f102d21ce426f80df078a19f4204826901ce098c20284cf0c1e18442cf844d083a12cc2648cdf0742171c1bb8735094e116430585fb0c22039c07983a1097e171c10283730e32118c396416981e602dc05a840b04d605a4229873282d302dc05a80f302f21c3c07b862d078a19f41ff8263080a096c26e816908de1cd41bb81ef07421cdc26584591a3e121c24485e90e5e1c742a2809f03c105e606f80b7078a02d433e83ff01e6098c202826b04b6137423781690e6a0ddc0f783a10e6e132c22c8d1f090e05e424485e90e5e018438e8545013e03820f7c0b70cfa0ddc0ee80f701e602d4316831d0312139406f83c501ce098c202826b092e16142e3841f0be21be424a84590996337c1048205199a1c620b4c0f3016a19f423f871d0132234a06fc0f3016e02d4078822f044e1ce42bf871c816f02dc205826b03de03d405b86bb02d2216c1bb81dd0f9e03cc39880f70cb603c43d180e704c609ac0c4831d01be03341018207019620e440a8c37003a33343f640df81ea1aec07b865b01e21e8c079822f01b6035c11582270e720d9c40d883b1aca004400e818d0fd9033606f831d0312161412980cd0a3e14cc27680d50151037e0c480de8abb06241bb81dd0416157406fc0df01b234aa2aec20b075e0c740c4837703ba161406b855c82d31f3c05b80f50d7603cc39880f70cb603c43d1840904d2039c1318405192205a40ec81d503ae1fb441d88391aae11fc42c8739063a0f4468784cb0946161c66c846f10a60ebc1ba850c9a1f03d435d80f30e6203c43d180e708b2118c230885719b20ea41b98d0e8f9f02dc205826b09ca07be229885882d302dc6918c9102d203d435d80f30e6203dc32d80f10f46039c131840504a615f429985fb0f9e1fb400e85bd10ae07bc2658cd91abf0ebc2cd47cf816e348c648816901ee196c6ab87cf063a2162691c0f10f4603cc11782270e7211fc41d4c9181e602dc39880f10f46098c2028203041620e46488cd88f9f03d435d80f30e6203dc32d80f10f46102407382530afa14cc2fd875f10a6161c0f7885707520dcc6af85848ebf14cc1ba8d6083df116422f8cd9075e12fa0b4c0f70cb606140c487ed1aae216205bc0f701e2039c07985ed03de02cc0ff8643016e0f9c1f783eb06e60dbc1ba83770f821f1c3d987cf02d211f439c84650abe05ec0c281890ee2359c3e6455f881203c40ec81d70ee21e14231858688cb102413480f10c261814268846f0946116422f846488fb0ffc12d847d09b905a607880f3043e088c3c8812b88fe1ce205bc0f103de02cc07b864303fe17b407380f3016e1dc400e818503b2348c39c8d6b0f9a139418e875f043e1e4423f87cf083e30dc0ec8185003a03c4079826304d6010402486e1015a05a429880f90abe04aa3afc1d90ebd) (ReplayFast.packedGroup 6 0x924676852c819b035406e8c490155032e07980f70c66061438180f50d0a102c135801f0e8210dc22a40b381e203cc02f80cf01ea03cc02f868501ee18cc059801d0e06007c3a08011081209a4205826b086230c2059c0cb016603cc02f873101e21bb411080f70c6602dc204826901ce01fc28f81ff0406125c25180cd18ba34f438d888b03f6094a101c0f301ee017c31980b301e21bb407a868504d2096c1b3809903921c920ffc0f301ee017c31980b300fe145c616851f0e6203c4376822101ea1a14473846f03fe125c1b3809901360364392875909a2122c39c41ff819603cc02f873101e21bb411080e7019a07fc12981fb0e3611ec10141ff81e6239c07884df08f61ce2066c0f501e6017c34281d503ae1c9438d847f0405032e05980f300be1cc447380f10dda02f411080f70c66132406583e507560e9c3ba8753019a1ce425781ff05f601fc28b8247185a333a17dc0f501e61a1407b8633003e004c3a08c8b052309ec48b424781e6017c39884c90402138407886ed044203d4342840904d2039c28c851f0bf6094c25c81dd08b2128c24b41ff81e203cc02f80cf8dda03dc319826b04b6018403181770e29033607980f100be1bb407b863307fe096c06680630e2a16dc21c84da819b017c07980cd0e9a132406583a70ea603c447383ab0eea0f94398820109c202cc376822101ea1a1407b863301ce31dc392847f092e077427f82530a0e152403f80e10022007c04d87410eb20a4416040cd81e6017c26480cb074e1d4c07888e707561dd41f287310402138405986ed044203d434280f70c66039c0328c770e4a11fc24b81dd09fe141c2d2807f0022007c3a082c1050e0bea065c4c901e6017c398820109c202cc07886ed044203d434288e7081209a407384bd0bf2180c3028c2d02f607540ee81d70e4a125c38d847f0e720f4426885c708de0dcc6ae84a2816703cc02f873101e21bb411080f50d0a03dc31988e7016e039c13583f107da0c5c18e83150eea15fc3a6843f0876132410484bd0c0a05ec0ec81dd0e06125c21a8d3a80bf239c06580cf00be07cc066405f81ee03c447380cb0166190c05b80f309ca13842bf87d1087610f43dc805f0096221a067c0f701e2239c06580b30c8606242bf80b701e6060c370843f0f7210f434b84c903fe166c3018543019d033607888e7019602cc0ff85ed01ce03cc06683e707d60dbc1b9837706ea1f1c3e084970f6611f42af873902f61192066c0f111ce032c05985ed01e603340ea81dd03ae1e4424b878508fe1ce410184c90d2e12bc2cd86030bf230b412383c90f8e12142a587610afd091e07b80f111ce032c059864301ce171c18e84d10afe11bc2a5420384c6101423080db8966131a066c0f701e2239c06580b30c8607fc2f680b70812039c079840b09fe05ec2be82530b3e181460f85330ebe1ecc06680db0b0a1a5c1d683a90eea02b43e0843b002209ec2bf82c5083a198a06dc8e7019607fc1f2844b0afe036c07b80f111ce032c0598643016e03cc21e8c590dc1036e25e84c8819b03dc07888e7019602cc32181ff016e03cc18b831d0eea15fc21d8cef0991032e07a86bb07de125c1bb84e3048e032c07b865b01e21e8c47380e7040621640c4831d019a036c06b822b044e0d9c40d84950022007400f87ed10a610c40c6420381e21e8c47383ff01e6102c135825b040608bc39c8d6308a9080e07a86bb07de125c1bb82470406032c07b865b016e039c205826b08be107422a445f89c6174424c885d0be610f40bd818310290fbe1238203019603dc32d80f50d76239c204826901ce348c1f78889094e1074331885909d610cc3f68033003a22921f7c8e71a46091c10180cb01ee196c07a86bb01e21e8c05b80e701e634f42f7873909be0fbc42c8189019a05ec1f583730c0a215c25f845f10b90fbe05b8d3d09cd091e10180cb01ee196c07a86bb01e21e8c47380b701ce03cc12681d503ba075c24a8497107211fc39c83d1048e118423184c910ae0ebc1b984bf0976180c024804b0b8e20543ba831d087e2162123c0f50d76077424b81d5092a1024241420381ea1aec2048459040607540ee84950906125a101c0f70cb6080c40a8183019603d435d88e701ce091c1f783eb06ee316424b85431a46094a123c0f70cb6080c40a8049030603d435d88e7081203c4079840b0bae214c12383ed075a0ea461b877510ae004400e827b189a1fb2123c0f70cb603d435d8203102a175c42980490306116406580f10f46239c20480e718b214f429f8543003a14bc3f680a90b0e035c24b84e304a5080e22c80cb01ee196c07a86bb01e21e8c47380b7081209a412384c909c20ebc101824b030a06243f6885909d610fc24b885506ee0c5c0258c3d0bba14fc06c852f0151080e12384c9075e03dc32d80b709da216421f8855062e012c10180f70cb602dc12384c909da216421f88550196150406744ed875e138406580f70cb603d435d80f10f46239c204826901ce03cc2ae831d092e129c691841d09d217642ed859f0a3e05ec27681d50fda12542c3847f10a61ce41ba83d10b81091e06580f70cb602dc21e844110b2215402583ad048e150461e424781ee196c18e82038b420b4a065c8e7016e091c12482070196080c10588151072217421e88590e3a03dc32d831d01ea))) (q (q (ReplayFast.packedGroup 6 0x77407b862709c602dc073807b073e1b9c21d84410dde1b840c481fd0af501ee05b88e700be007c05d80c1009a088c1e180b301e203d4079867706ee138c07385fc809b03cc07b80f10c4e0c5c18e86e708761bba00fc0b309c6017c47380b701ee03c407380f30cfa0ddc0ee804d1a7a007c05a83a30c7217bc39c83c30256017c07880f311ce02dc0268d3d003e02d42f78739078603dc31c83a3016619f41bb84e301ce140c02f88e7003e02d407880f3016e013469e85ef0e720f0c07b863901720e8c22c80b30cfa07741bb84e30f3601ec0f780f101ee18e407387a5063a037a065c0ad067e02062d9852c80f703c43cd879901ee18e41bb84e30812102c008801d00261da427e8c8b02e6020416285eb04f616cc19f879e803f02dc0268d3d11ce017c33e80f701e203cc31686e5017e032c00f80130e5201ec1cf839d0e56322c148872c80f7017c47380f101e61b9407b862d0cfa032c00980bf09fa007c00e80b7009a34f42f78739045e0f1422c80b303ba0ddc27180e700f602042f885f30b8e05ec18b831d0e561ccc21f843b041102062e781dd06ee138c0738499040a108a03dc0f301ee18b4473805f0cfa032c00f8729003a1be407886e5016e013469e85ef0e7208bc1e280b306ee138c0738189030605fc03d87330e121c3c2c085c7086e10f4284860319be116c04040cb81e203cc47380b7009a34f42f7873900be1b941e280f70c5a1164059867d03ba0ddc27180e70196036c39980cd0492060c384843f087a1cac3718cde819b03cc073867d01ee18b407886e5078a036c399822f01ba033206dc189063a0332065c8e7016e013469e805f071e24c2026c0f701e6017c47380db016a18b433e80cb073e0e74396804d003a045c37c404d91ce017c06d80b501e603dc316804d0e660c740c480b30cfa07741bb814301aa02ac298859f0895045e079872b01ee18b400f811708621ca20a1c0f701e618b418e818903b5045e07b80f30c5a10242058011003e30a439440cb81ee03cc02f88e701b602d4316804d0e660f14059867d06ee138c08b408181e6017c47380b501ee18b405f80b30cfa0774134826b0022004c0a0818d09fa042c24a856d0132067c0e0404d81e6017c47380db016a0f14059867d06ee138c05b80e703fe064437c80cb07ea17042e38c3f0a6a168430180810e120134101872a810307fc07b80f30c5a19f40ee837704d209ac21e8cdf08b61c6408180ad0022007c0a184370e51013607b80f30c5a10242058183009a020416a8011003e09bc39484370589080e0ff80f3087e10ec10484bd19bd032e02f88e701b602d407981910df203dc316831b0e5210dc0654191816e239c02f80b30cfa07741bb84e3016a03cc07b862d01ce19f41e281ff03220c5c395843b19be10fc104801d030a037425e80d70bfe14bc05541ff81e60e841cf8cdf08761caa0c8c01d030a033606683f5187e01fa06ec0f701e618b407383ed062e1cac21f843b0412337c0bd86050979036e05988e700be19f40ee8377016e03dc07880f30c721b941d180dd0ed200740c880db062e0c743cd87a503df10fc3708207009214f20c8c0f101ba1da4059805f11ce19f407880f70c7200740ee837707fe096c22985db03221e946b180ca8323107c27440dd881609ac06e8d5b0856115206ec05f01e203cc37283a301ee18e405988e70cfa07741bb84e3016e039c06e8739078604ac3cc817301b60c5c18e83150f361e943ce843f087606443708cdf0ef6081c25e822d1959036e473805f01e203cc39c83c30dca0e8c059867d06ee138c0738263080a171c301859b01b6337a0b9c0f101ee18e4073841d086e05ca095c01f0636037a06ec05f01e203cc37283a301ee18e405988e70cfa0ddc27180e701ba04ac20e842b02e717843d2412b81e203dc31c840b04d6045c22a87a4822f039c10240dd81e207bc02f40cb881609ac22a40b380be239c204826901ee03c407380f301ea02cc05a83a3017618e434687a701ba045c2c384a709d61e6420e80cb0f4a0dd427284e90bb21d7c2e381d5078604ac24a411780be239c05980b501e202ec3d383a3016e03cc22c8d3d0bde17a439c8cdf0786082c25f85f9185a045c12184ce822f116405988e700be02ec05a80f10f4e17a466f820b074602dc25f86010b3e17e461680f31a7a17bc39c83c301ba03dc31c840904d2045c12084d108de129420e8435019611343d2411788b202cc473805f017602d407887a70bd2337c10583a3016e12fc30280f31a7a17bc39c84df01ba039c0bd81170452125208bc4df01e2039c135825b02f608b43bd811702e5037602f88e7016602d407880bb01ea1a3407b8639016e1da400e80dd1a7a33e445440dd91ce017c05980bb01e202d43d3840904d2037425140cb863a0c6c3d284330f3102ce02f88e70196132c05982690812037620784a6819f146c03f40cb81e203cc39a80c10de102ce02f840904d2132c251405f91ce102413480f701e6017c3988633016606140c487030afe032c24b84eb086a136425240cb80be02cc47380f30e6203dc31981890afe032c0c2870302fe1c5412580f10dda03d4342826904b60ddc06780ab0132026c3928759022e12340e640cf80be02cc30784c901e603dc31981830e1602dc4738731031215fc21f87490756) (ReplayFast.packedGroup 6 0x5b452a450381fa056420c8ac709ce2cca275c57300f60b960d1811b1805056654880fd85ca10540ac841109d603f400784e681fb140c20884eb001e03f2087c23f09b903f60dd8c930ad2159c5498be917fa048407e810e8a071044275800f09ce2a72275c2051595139e01f81f5091905661728159082a29dc0dc8b1706ae2aac58084e703ea0c1c6a98c0689cf28840fa846289b70bec64944c986ae06f427c8c170a4a15ac05280c119510b961728159082a106455881f5168a06f41ab8c07071a2b7c00784cb165a315451243b5993232a2172c41914f10566172841509d610642088159076a06e401f81f5091a0684006856917d2044c08d810703621324273833b17c201ec50944c997c601ec50a43b588222b3c26d8acb06ae0ed4264833315aa0e3456c82cf060a12e20accb3d168a2cdc55881bd06ae13240fa8b43180e2d1c61984c1071a056425584b1046e07e225cc4c1097234f2172c41914f210541728a73153a2864276c1f509d90b9620a8419152e29e427583071a62346416783b305b229cc1c68a9d007e07d454f81bb05ca0e5c603895f081a0d44158829689ff130423644ed8376118a275c4151516106459681b917920d5c27383350676138c5e341dd83ba13b2273c357065e0ed60dc84ea85cb06ec00484fd0ab615b427340c981aa032202eccb502b60b940bc82e7076a017227ac1b9037a2cd2265c03b01aa132c27c44838076035424184f889db02b429a861289d716a42d78be90ade139e0898ca31949108e006842289c706c464444db882a2b5a26cc4911869132e29280a489930cec23f44c786ae0bec65444bf89a203842858612897b126c23541f39a620c1c0f98d1889771de408944b98956128e11b84dc86fb079c1be4497837224f224ac1b9189d12360dc8d2680d705b403542ef80120a9c64542eb85d60bba245c00f04010ff61fe81a0867f156c0894317862e0e5c1ca833e890b00ec64544838a72032223fc357037a17dc6344317859e0c5c166447d860e0b6a232c58b0b5a09e613c81d106610fd60fa83f488c705b42ab446187da068222fc333014a03040d0445d853e0dd222dc51506e9114e5fc80b28897002c01c815317d910fe090812a887b04842a68cca8877003c0ed4439806e000a219c29f086510d61ba85891a2d03360668cae88670dd41e2858f071a2fdc66382cc885714d43024429807e0d541f24129825215842ed4423806e13f21fec0c90a7615b216dc3a1059d021616d808505950fd60b6881c87e3170c21243ef86b233a205ac29f0b3216341458ce301690906120855a84870bd412143eb82420faa110c3550b2e16b4110828e87db31e42b44083810600aa1f5c1b902250dde1bb8cd687cf028405281d501590f9600182238b3216bc11143c586aa303c1ba43c3853e25ca1e0cbeb19390ede016802b0532046c2ea43ad8b52301c29180bd817a0292042c08519a60eb21d5c34307550eb6042832100590eae15c827e87470a8414543a181060e741ec806e851f0d54147424386aa090a1cfc35509ea345a1cec08317e601bc1cdc23b01c90dee2d58d16819b0bd40668c8a86ef30ec1bac35505190d9e13683fd08120d7a177c2ef08190cfe0fe840d06020b2a18bc30503f9015e07980f700ad0bee602832e85cb0bac042805a81a3034402e42d58542322a148c23104d907f616d81fc84a707d40cf415d82ba055c136424b8b8a1172124c3b1076e0b32123c14b18f5090e1c68c108483165c2d68223851e088617a820998e60b3a05dc29f0175081e66580fd828a03f2102c121001e08140a2814b198108160908ccb0ab6155427e8bfd028e03f2101cd410b31080601f81f519322fea0ffc03f195d07f6172840c83e70dec16741ef807e286a0f0c3f9073507461c681d083b70d546a08cfe83a30b4416641c185a20a6464540cb86e6032a0c8c0ef04090636074850c830707ec0e8417f855634120bdcd11059505ce1ba85d6828703b42e6412b8016353a08bc2df1095039e01a8cf281bf0c7421440dd875e34a206dc2371a25033616882ca81770cec05ccc9d06a6318205bc2df0ec502d614f8cd681670d64146407b82b6041202fc10d0156070c284852a809b0b5c14083210595007e07880f311ce01ec39c805f003e030405d804d07820784375404d91ce007c0f980f101e6239c059805f003e02ec07a80c10cee0ddc07b862709c602dc05a85db01721b840fe8183009a0fb41d0839f0de61b9c21d844b0ddd013630280f101ce03cc1fa84bd009a1bca05cc0f301ee03c431380e701720fd418b831d0dce10fc37740b981e203cc06640b58166239c02f801f017603c407a80f3018219dc0ee80f70c4e138c05b80e701721b8405a80cd87420e7c37984410dcd02d647380f301e2017c00f80c101ce02cc27180bb01ee189c07a867703ba02e43708377016e02d4379843d040a1bba05cc1fd030605ea05ac0b311ce017c00f80bb01e203d407980c10cee07741bb80f70c4e138c05b80e7040212f40bd86030312060c2e386ef0dc20c5c21f86e680f702cc473805f003e02ec07880f501e6030433b81dd06ee03dc31384e3016e039c1e1822300f61bcc1d08201097a180c30285c702f60c5c18e81830dce1bbc21f86e080f7007c111805f078602cc47380bb01e203d407980c10cee)) (q (ReplayFast.packedGroup 6 0x22c197833b05360cd405e8271078a0e341668be7162e04b461981b100aa11ac62d8096817b10a4197408b865e0cec14d808b017a126c2ad856d1606143459840bd81160cbc1aa80bd16062cc45e6829f0362041c0dc811b0a09022e02e832f0852003424d856d03ea06840dc8b4913ba12ec59f400183ba0cbc06c829b01ae0cdc19d835500ba105c000808b001209c424d83c506ea15b42ca852501820392045c32f011602f414f845d08b61654061856b01cb06840dc8b2c817b139c594408b86aa0ccc1e285a90b5e0a7c5f4856f0a05000602e841703ba0cbc06c829b01ae0cdc19c833b066a0d540ba826f017a0e3469f82cf05ea0a3c2c985950b3214dc292856b0872080c000800904e203040d0808b03722d0a060c38d03da030425980a1090e134c26a847b028603943e5408b836a067c0d181a908d60314240849d01320afc360808b0e7d080e19780d903ba02f41c682cf05ea080c14740bd882e0cbc1aa8333078a16a4604829f054209c45f580bd09f10776209840f065e036414d80d706760cd40ee8b03179a06c4083842f08d50a6e1aa829a83bb0364197835503ba0a6e0de839f04e2126c1e283750ada165465482738a4a030405241dd865e103c06b81dd071a0b3c17a828f0b2a16642b5843903ea06840cf81b903462b844ee8573167d077619780d906aa0ccc1e285af04e2350206bc32f001e09cc06b841303ba2d6c14f803f08b50776197835503a3003c01f83e481af074406b81750835035e1398b5d065e07741978355001e09cc06c81d107ca107419b833906762dfc06b838d072202fc16682cf05a20bd41bb828f19e20a6c2ca81b70a4a178c6a683e70a6614bc2f885bf0932137c23a40d781b209cc0e8832f16fe0cdc1aa83330b52148c2ef80d71645074613980d9081e074458e820516b5074619781dd065e07441978355001e0f9401b803b081e0cdc19c83a1071a0e4405f82cd059e0b4417a8377051e0a6c2ca85251a9a0f9c29789090b7d0e8667d82f5059e261c51683a113c109ce007832f06aa0e7c1398417007e0f945e441d1853e0742139c32f001e0e7c1aa80d904e600fc27383e516610e7e1aa81bd09920a7406180bf07da32a214ec355075a0cca139c32f06aa003c2078273007e139c1f28b2884e70174197800f06760cd414f845d08b60ddc1e285950b320b441c680c30ad61404166819f07d6068c597846d09822caa0eec2a103a30ddc0e883c4817b00dc01d8355051e0bd4167838d066616a429181dd037202f469a41dd92f6288c1d089d881b303641978d170b522fac22e81dd03e3104c5b841dd865e345c2d48beb08ba1454004800d01b2105c21d81dd073e10d417a829908262f0c50689b9161a339c16541dd9a2e16a45f580b3053a00240f841cb99c609ca06cc43b065e345c2d48beb0a46177c22e84cf0a2a0034004851b073e10d417a829d01b2035c56d81cb163d03665b08b79196a27a206bc355037e320423c84770146036406b81dc8a37345c2d48beb08ba103c5b8451583b60cba267c32f099e076a281caff0a1a2ca2267c32f1a2e16a45f5845d0b5e15bc21d800903ea32a40d0819f0372068c281840f166d07c61cf8d170b52177c2918355098e06f40f8847908ee028c1e681dd83ba133a21dc43b065f0cbc0ba8b56865f0cbc02e81750a2a0cd419d8bb906ae06f45db851909822ec228cc46d08ce068c248819d0a2f311423b45158a2a07d4263451582ea2ee4197c32f02ea105c593432f82ea2d5c197800f001a05d40dc8afd13f613ac5d8432f82ea0cba271c1bf09c512ee65a82e70982110c22481971a750cbe2738b5685f70bec19785a90b5e2fa42b784bb1949017602e8ad88a1b06e451344bb8346066c25d42fb86a60bec60041cb88262c844ba81cb13ad142e575898d16ee072c4f3450395c225fc64f8b3889b7136c55944f595462abc64f896489b7104c566424386a6136a0f0c353065d017654f850d09ea0034004805d03c22bb44f5898f025e01ec5bd41e180ba13d4004800d0a1a140c0fa849b0ada067c0d181e1020e04bc4a58573137907865898b050486275202ec4f500120034286850b15da27ac4c78b6316f601740f081788a1713d4006850d0a0607d424d856d033e06840d181b915c6277c2b98b4089eb143428181db1a820cec2cc845d0a1613d45c08aed16e606c4098810689eb140c1aa8d410b5e0ccc1c681db0676166422e850b007e13e42b5850d03ea13240cf845b0b22068c15082f509ea0b3c083812f13551436281800f06aa35042d78333071a00fc2c882f5059e2f2a285c3551a8216bc199838d007e13e42b581db066a142c5b18ce50b21142e01f81f509ce13240cf8b4b16762d340d184bc8a0705d45dd44f5961e103c58d424382f2090c65a449b8b2e16b41ba82711a2d09e62c685af04f110e6006843883c310040f042958936119a104c1bd1a6d072e09d807a82eb13d407e8419082a2aec5ba81cb16462dfc0df835716ba0824006850b13ca01840b68cb502ea0a5440c420996ba350426585af0a060822285cb5d0a0632d44f2450396ba0c1c51844f581fa29f223ec4c11a7a12b467a825910bd05660a6814b0aad03f607e8159082a106427a8ac71666140c006800908fa2ef2047c15b0ae60b9c047447d83ea26c42ab8a0708fa) (q (ReplayFast.packedGroup 6 0x2432036c92711660164173891280b301b406380591165031e131825b018e0e3417d40c791aa01b446d80c71186035413480f104b62404099800b000a23ac44c8d0111ea07140dc843b0f1504ce03680c711b607d421240c780da031c46a8d311a660b3448682f5071a33ec48840c591aa13e429c80c4818f243c036c06d001a09a4131826b04b6016421e406d91aa098c12d80c700da00d447384f70a6e07e400f838d01920de41f4406d818e249c46a826904c609ac12d806d118234c4166803911ba0e3422e88e080db031c01b892701ee03c4135825b01ea0b2c17a829d118e34c448d80030b320a2c14c82a1053e227c4948033026601b214ec927053a34c4465429d91aa0a741aa8920853b249c166838d018e00dc60b40c780b222f2062c0d5018a0a74063445d86aa305a063c0d5018e13da227c2f50b2110f600088b8887703dc079804f008e18aa1f4c3e912010cc6198828b066a321202cc0f701e6016221ccc39193910ce2ce892688531ad404d884c884b236c461848311a1006e07b80f101ea18ec00d861687e709a407b826b01ea00b40a0437786ee23fa1f8c8cf06b223a2013c0270a1e13ba1f6c4fb02210fa6000890487cf0aec1de41618fbe1ff4034877280af03dc079805702c201621e0c2d119150ef607b80f500590ede16f82808763001c08f8bf0875b2fec0038c9886f30de400081f511b50de60fa88de805703dc07a802b005a0aec1bc43a1874220f404d87888743027404c87b0873f0d541ac892e80331ad435884710d71005607b80f5002a1914009869c802b03dc07a8019002a186a1bcc26901ee09ac07a811b028234bc28243778372242a1a7c16d08790cde131826b18d90b96137840b080a058417882e5058e0cbe00f826304b607e2172c2e504c609ac0b0815105a209a407b80f104b60004037889f118e1a2c45c432d80461882172c16104d6098c0af82e504de102407b840b01ea06c464f802d00020afc07e890485cb09ac131815f04de102407b80f3080a03d4015834f0206025a0b0c16102b60004495429b9a422284150891c82c30b44131826b02c20b9c14d429d871a07b400f429b82a223bc14e88ef0536106417242fb83f2007a172c89d12320a842ea81270826249214ec0f701ea0eda14dc89d11de23e469682a705422494208891885230d0c1a4840c84f307a40c9814084e70a942128cf7051909c60838d030211093e081846c848f0a24154424587e6093c12283e9197e1132121ccdd067d085e0c9821681a3015c20681fd01a1077e0ef82908443324c01f8c98819300ec06440d3877a034a107c5650c2508160ce856917d602ca101c46d08ce0e140f384a483bb0ec41bc83d3081907461968442839706c408340e58372056407241b58752032a0c8c4e50321063626f818c835313843d541498626113a072c48d0292125a066c10905ca0412061c20f03f1030626084aa817f008402840bd837213aa045c3550372022c14e80c3017e1182045c1b906aa13e460b8273091901762608448800301740008a7280bb01740008a7c80bb01740008a8a80bb06a404580e5000202f4066805d15262a5c05c84c1066a030205cc29f017106a605e80cd01ca00041a98a9315360cec14f8c6281cb0394000841314f1022e045800114ed039605e80e5019905d62ca85990ad605362808ca082030d4c17d40e586a600fc1218c9307ca09c41e08568819b02f4000805d02020394549829f019a2a5c25d89ca8203000407280bd00022a6c19d8a9715260a7c066810106620e340bc89ca820316a42d38beb17ee072c14540cd801a00dc066408b811603660008a96811702f4045835303a1022e000808b153a105c53c408b801e000402e80d90982350413c833508da119c072808b040a2a52045c1a300ba1304007808b08f604042568151041a33d40a1c25903f103962078a9c81b3000406c833b154208142078a9281b3003c6a0827881af06cc08c40c1836211b205ec00102ea2a22045c05d0aa61544232856b066a11b423381a308f630540cf400180022aec0008ac50116000402e80bd0182035c22e849b0b2a15b42f28c0906aa133456b40d7818202f40458009001e0034000849b0ab615b406b84db037a06740d184f501b22aa456481070ae604bc4a340d98002022c00780bd0182126c2ad856d01ae002426d81bd033a068c20984f481af06e408a81490341030605e808b001e000420b849b0ab615b4558850d155502f6045800f001a00040ba89cd154e023c560408b817a000455a80bd01160d54000822108660f942ad8ab7081e2af41238413155902f60008ac5017a03040458355000210cc1f282210ada136c0a68ca8817b000405e8ac48183105c0008ab1081e022c00081b915960a7c0ac845a817b022c0dc835502b20f92045c00102ea2b0a000c32f01b20cec05e808b0002035c19a8ae716b62d7c0d8829f08ba041c235858f023612441f840bd8116030400080d701b20cec19a832f08260d545738b61163a138c5af408b8182000406b80d906760cbc02e80bd001a09c407283c5071a022c5bb817913cd0396004800d08260cbc19d833506aa142c5bf8b2309c62ba2060c0c100022d72060c05d01b20cec000840f017a00345be808b93ca12ec5ba400181b20cbc14d80011792036406b81dd0002) (ReplayFast.packedGroup 6 0x6446e83f1008603cc07b89270b3a006c00983e511bd007e02180f301ee249c2ce801b002e006400988d5003e24bc4918355089e010c6758936803f005c493801f11aa010c07980f70b3a006c00980f100560e7c692859080570064493804301e603dc2ce801b11aa246c1ab891b0086004c60b838d1a86247a00fc01708120ffc00c8365124e010c07980f70b3a006c00f802b005a2354009891b0992240a016c8d501aa010c07980f70b3a004c1ac80c50b2217d426582f5036e33ac07880f70c8203d434a826304d605cc0b287768057235400f80d5008603cc07b89270b3a006c00b840907fe00641b2801301e2248c45f80c5073e132c320804b00f201243db88a70eee0cdc6808376803f235402180f301ee249c2ce801b002e006400988c5119a0d640018223118d006e01f8150803303d402180f718a2005c20483ff04d209ac1b0841908220504134825b039a00ac208801b003e102413484a5003221343f3841f126500662048269094a096c1ff84dd01e200643cb879508e224ea00cc40904d2129446a80f5013610a400c869d083e24d200dc8d501e203d400d87930f9100ae205826b0822115200fc8d511fa06fc49d401b91aa03c407a87c9013e027434c401791ce24b401f840f082a004c46a80f701ea24cc490845b05320a9401688a2802b10541b04013808603cc07b84330026010c00a8017001600141f38892802f005402188ad000e0f9c446401584b609a4131826b002a22e445888d5115607e400f81f5071a103c10488be802b00542078005113e225c46a840907fe09a412d81c906c2229c1ab81bd0035005602180f701ea0aec09d80328027004c00a88d508120ffc13480f701e203cc12d80f5005607241b080168057235420483ff04d203dc07880f304b603d420b8415038a0d7c00bc0170036026c33d80450c35006e07b80f30e46011432b401791aa03dc07880f301ea027c341804502cd005600b88b501ea010c07b8c51083222c444688d504d209ac12d88af038a05040dc8014802f010c03688d504d2098c135825b116222e41aa80171a0222bc0dc802a802f22ec143804311aa1024205888d05860a9414183350869004e03680470026010c141833511aa005c1de88a1069a227c44b88a508fe229c00d84151135006e46a840907fe0a1c1aa835f00b1005e02180f701ea2234628804e802703c407a801b0026005c347404f84b609a4131826b1172235420483ff06be22d41aa80b2808f01b446a826904c609ac12d80bf008e22e41aa8357116a105445f4047808610242058005008e09ec02782c31a0203cc07a809719f2040c46a80c706aa23ec0998904818f235447b81331205013e02188d501ee03d4628889f06ae1054453404781ee03c4079804f0c4e011c373404f81ee03c402780450c7902fe06380bf00b1031e03680b3017f09a4131826b04b60a4c1b340b391aa09a407b80f104b603d432086950026223468088b1038a22bc0dc878e80db23c400588bc80b303dc07880f30c820114375405782da0fb2021c06d082202fc063805901660b9c0368d310086015c45d88c9001a03440988299077904c6021805905a21212068c8d5017e031c0368d3100ae232402c80b305ce22ec06a840901ee03c420580f5058a228403c863b0c2e008c31b841907e5015e0688299077a010c02c82d100ae0bbc03680fd112d0346063805901660b9c02b804305a2322c0068001116d02fe07b80f5017e22440168043018e016405982e71156003402b81c0817f015c021806d00b20b44177841111c502ce063805900860b9420483ff08161014059406d818e016402182e508120ffc205840500da02ce06882f280db016402182e5017e041405f80c700b20b9c03688b511ce015c02182d102360a6c44d82ef123a103c09880b312450a6e02188b5001a235468088f71976240a05fc06d11ce015c47680c700b20b9c14d811b008622d400682d102a633e444d8c871916144c05f429b808622d409584230aa502ce46a88f7084606fc19f406d818e0164173805700860b9407b80f505360a7400185990b1a01b420781691a5e2354021805905a2335c05988f280db015c47380c700b20b9c14d829d081e235402184f317d2000c2cc80f701e201b420982a1112a229c63d81bf06b231ac0b584cb05ea01cc447429d80b2010c172800f001a0024456816911190a6e46a80c700b20b9c02182e50536003c0068009115a223468088b1026622ba14dc05900860b4464580430816102415f83bd0535015e01f805702a300e445540c7880a102c02c82f100af015c021406d80860f0402c404380860e3419740439222016446a840b080a01b402082f1008634c4486835511b600dc60b88db080a102c02c806d00820bc40218d31121a23540058005018e23ac48088991a0234d447a404380860de448040c783ea2402021c8d51186236c06a805905a2010c0a8806d0d16226401a8425001623ac4808d0107fa06e447a4043880a102c02c806d00820bc420483ff01ee03c40638d31121a0d7c14e806f11aa0d5407b80f3058e305c3ac80430ce10a76202840b00b201041788d31081203dc07a800b000a23ac44c816908ad031e03688d5018e002c00288eb1202226468088f5026706e406640c7918601b401a88d5182e0d5c1aa8915082a))))) (q (q (q (ReplayFast.packedGroup 6 0x15d40e187111abe20b204cc8490f1a205c0db883e80c7084c0f38043043a11640d8815f0082014c03187210352211a031c09f03a618fc37487c50f8606242e4405f80c620043f2876d013e017a031c06109a2182c30885fb0a920bec40587e90ee605843fe809f044d018640688130ffe2044383836b09c2006e189825e802313fc260846700ba084c0f38443093a0bcc02184d5018212b41e983bf07f6105c6178055076609ec11a81cd0206087423784590036004402f806109a2203435188130ffe20441b780ed027d0186305860d0bf614bc17d880b0d4207543f4405f900e1db43ed81b70fed0046237806101da017c0088023003a0a4c0fe86610cba199c33281810285017e0ec8063013202ac2958c2d09a21e5c02f878081330dbc1b987be80c707640318099045e183429780ab06de0dcc438409983b221d4414884306de017a031c1d900c6026403480e10a8e14bc2ba80ab03860dbc1b9884481331c5c41b882f106a13841b98313041d018e11781b70c1a14bc055836f06e620aa030c0610cee19e433f81b70d0d018606d80610d4e1b540db869280c303ac1d480610132018c1b586d9036e1aa206dc0eb0d961b3435286ad041605f406d409986261b740db86aa80c70b140c686de80c3062c34a401b89fe1304233805d0426079c221849d06160bcc02184d5018212b41e98415077e0fec0e68055076609ec11a8103043a105c2378459002e03ac031801b00a6021c008857105e201840ef826f013204c40b7817f03171a6c34c869103030c4c180416f8db21b5c35886a9030205ba0bfc09f06d61ab435b86b3027f0c4c16241318d5e1b3c04f8692813307640da82eb0f7e0264422406380ba13fc10984c108ce079c02184ad00aa08d4081801701820ecc13d81cd08b20c5404e8131049e01ec0ef82f1050609bc161801100c504c60af813f05da077c0988033074205fc011818b136d0c5627f84c108ce079c25681cd00ba084c021823500e606c40af82ed146a0004522430b85b20b8c022839709a60302031c09d00c607640da42f38982119c179847b09590c161d48191878e0642180c36b05890bfe1b8825e85f70e9c25b42c589c20e9c16242f380ba030e12c80c285df12c425683d70732100c1d9844303a3065c22a413182620c9c0e842c58b0617ec25b42bf81de0db417741d586d60752153c3f7076612e2131c09f029108f611e804e8253074c0868128845b03041d983d9073106be1d983d3008904c61c282be80cb030469e84d70261018e0a180650f76018c412406580ca019c3bf41438cd208b4328409d8b96187c30b80690c31005e00b867b013e027433b413b878e0c44270825e80bb13fc0d7814300b9036e0e982c480bb13fc0d7805d09821114194846704c60ecc022849f093a036c09d84ac81b7036c23e42638982119c0608d3d046e11ec26e414380ba1304222832908ce13fc0f383f90286030426b82a708a2010a0a1c05d09821114194846707ae12b4213813b8286115204ac2bb1936327c09d8094849707d40d3824b17f5097616f8ceb022e096e14282810642004a04ac0950065075e03d82ed04ba056c12d844680e30c14180801304c601b4142406f80de0e6c03840a98b4a14c2040c1d7067a020405442ef8636160a175c09b013a1e32172c7210ea211cc3ab42a789a612941338454836f08ac0db417f85ca05fc15382a115f10b964b78af1024a2b72162c4df0af508a61e383c90ffd07ae1c481eb094908961dd8229044a1f82155c2ab065a197a155c021003a1afa116c66f0c7e188432a822d013206da14ec11f024226da0b7c10d02dd08be11784d085370fec203835e84e3334468e8c0d064209c213cc1b11866072c13c846a8527103c20a82c285230c0c165420d81aa31a405285290bcd08160de820483f7124c1ac81bd08a507de14f8c9c830707ec0cd81830aee07da0eac1d5013a02a2081c20d020509ee1ea831f008909c6063827b072e0b32136c2ed188109ae0d3800b02a61822018c1070062025414142698376323a131c28105060c7c009426197b2069c58441c383a604340e1420f81da0ea428e4129863200842108128836f0f4403484be82df1344107816e82930524034822b036d0946189814918360bfa113c227079e03820a8c4e918ae0542126ccb1049a0944067425f81d60ebc6618d5e84b7066421b8d0a84330adc141413d84be04f210ac0e9062a01941e78c4a841307ac1c48c2483fb0cac00d41df83be07f434f809f0d3907f604c809b0fcd077e3b78689013a1d9a0eec4e50f59054618e8150827b098410a8219021204f20e6c20d0466010a0e4cceb1a8601241db41c585c201620e0c009001a25020dbcc4701c1062e0908977053e25e20bfc971078625ba0bdc013050505ce08f800707d9059e1ca82cc82bb054c4e74151831201fa099c3530ad215b45f585ad087104c610680428027004c14841038026077a07bc01304e103d600982ea81e7004c18b40f1802607f2068c01302b9031e0098d44818b004c6aa40bf8026346a059c0131a7101b6009817e80b3004c0bd404f8026062a025c01318bd0126009830a808f004c3f5404580261032021c01304d900b615582d7050100ae009829703ba0b3a00fc2df0509006e0298d48803315b465440178d061c8a009c01f002e) (ReplayFast.packedGroup 6 0x45ec4017843e060a008c4c108ce01740088197002e109c69d401780ba004427f82130982119c0f381970086109c22a840307f6101c25284d50182084c0d8815f196a0e62008c4c109fe119c00882950886127c00b809b096212b442f825900ba084c05540178022130414a8017003603041ee84b88037005c26084670022127c14a841100c1005e260844300220a54153801705b20fec1cc84b8802f130423384ff03ce017410984430022127c14a82a7008e007403280210826013c216842f00be116402283bf00ce01a41eb839700aa005c64d82f1008203440ab821d00e6018c00d807c80e706a42708072802f0174260844300d201540088295054e119c24f8045072e0f5c03383bf09fe079c1098047003a019401084e10826013c216842f00be11643e982f1008203440d4821d002e2704039c2e505f60e9c03e86010bf603d42cf8319057e18d200bc459035201cc10480170556285c03e801b013a008c07a40698982110c2338011093e0a5415380450182135c27f805d042607e2033c3e107b20302032c32b032a014c04380450086038c03a402189fe130423381e700ba007400882950826013c2168443093e0a9c023842f00be01940338045077e0082033c4c10886119c008849f052a0a9c02384ff00ba10bc02f842d03ce104c027801d00ca104420e830f07f60b6425c8069095201cc03388831066213c3ea8885013e11cc0db4067830e030c22685d90af2033c0338151144a06c408f8a2080cb219442088270cd6026443b402180221304233842d0886127c14a82a7008e10bc02f841d00ca21bc33a888310fa20cc1b883110042061403382470a4201fa032c4c109fe119c0f38011052a104c027842d0822110c24f82a7008e10bc02f841d00ca030e33386730cb2194c144810d164d01960c380650bb215e42e985a30626030c067c82d1062208c1b58021048d030e189806705f9026e25883d709590196189844c808f0c7c13d80470181017e26084670022127c14a805f08220d74060806187a60d9202fc0110982119c21684c108ce004424f82950886017427f81e7054e017c16c8045072e01940618d3c80bf130427f846703ce004414a8413009e1074221805d08b201a404d830f0656017c11e8061019e1fe43b787f11002202c1e780da819f033c1e383cb0ed5033e06783010ffa203c3fa87df02c20a2412840cf8fca1db43ed87f704c6200a030c0e901de18da02fc09b061e004403484c109fe119c0f382950826013c20e844300ba1164256801d00aa089406e822900be033c270806108e61bdc3f182ff0fc90186030880681bb1fe440687f11002202c4048245079a036e1b882c48137004403487d3013613042218295054e13fc23381e70826013c24f841d00ba116402283bf07ae12b402a801d044a017c178804101b61fe43b787dd10122d74075814881b7033c0d4870708e61bda067c81308e61fa204dc0110982110c14a82a709fe119c0f3805d018234f425c823707f6034407040698022130422183e10459013e64b8231038d0076119804e8023130422184ff00ba084c23381e708b2004425281eb06fa080c20383f906d2036c11e81290fa601a41738055013600742b880dc803b015408d8033003a033c0768023021e037c09d8131078e0c44162813f0ce904c63a7813110ed04fe07683c7058a1d9441983a900ce093209dc75b110604c62de842b1abd037e336875510fa21e4439831b09c2037a087c023084226b40008994819f046c019813f0636033c34086d10da61b3c36384e501bf0f1c12f40cf863603bc06786db0dae037c36440cf80420c6c0c280ef09ca108418c89b9135a259c4ca85d90672147c2bc85c700fe0aa41c882f91825007602a801d027e1afc36286c10d861af4077813a813706540438043047e01d200ec0ed00aa050c087801c80d313fc260846703ce01743e98407080204c4178823701a1007600e88690cbe219c430886b103e1ebc27283af00d100761d4801d0cca21b4437886310421ed427080698456026c10a401d89ca0074327865d0c760c4c11580690cc203b41e3809b189500760c381d9003a1df418e80ce828718bc3a1873b0e7e1d1439e813b863a037e1e3830081bb05bc06e86470fea1fc43f987ef075e064206ec13b02860c6c27080dd04be18042cf80df10120f1c3fd413b8c96192409d864c82df1bf437d86290dfe1c0438283c7062203bc1624143900a202c3fe8305101d04fe31186150c3e187409d862482531304221812909620b1c098c05d09820bba094c0db0982119c27f81e7002212941fc84a281eb1c7c239874681d706f428c40db898212b423384ff03ce0044252844300ba030c06d40e18fa60bc206dc0c107f2100406d82e70731036e27f805d0426314a008c4c1088613fc02e821308ce12741798011015703d4629401189fe0234008401b86d60bec2fc8c2d0a8a14242dc84d10156006c074809f01c20b141ad81c305ee20a200dc4e10dea1f5c00d87bc8157138442187270036214204cc189025101f617d81a90c021d2c38986310dd61cfc283806902fa0c6c03e40638426079c021821d08b2026403187bf10f621e4422875101d2138406e818703a6082c65640998132074c05584d10eae20bc440887f0416070c2ba80eb03b902ae305860d0bf6)) (q (ReplayFast.packedGroup 6 0x21c01180f30002274a079c023001a2bd2043c0f3004602646a08086813303cc0178023007e08846a0858d01322bd4585829f024209d2079c08b004603cc036825d15f503ce011802f01e203f457a40f180022bba025c2b10095022e0118a21005e07d423181b9004629da043c5af0b3203bc588406b85c2061202dc05b01e5019e0048162806f2bbc0e48afa805f2ba4011c117006e019c064808b005e01ac00389b1006e019c017808b0192045c035800f00462e4a035c40700d6021c5c9406b80d603c40b7817481e30fe4078839d05320bd40ff406b80d603ec1a1821881f708842078b9480d703ec0b7822100d5045e01b8067011600bc08b80071362008c0c041178192045c5c982e119a20d0c17a827f053207fa08bc11702f905d60ba89ac82fb2d940bacd410169045e08b81c51725045e08b816f807e058e150804f0243338c6574117819226c407dc2bd01e302bc66d40c981920b2c167839701e10326184807f01e2059a035c40f1369019e01780370116019c035800f000e07d40648a370046254a064c4630372045a035c0fb019213f42a9855b00d62944090820680d7032400180fb02c601ac08b4163816a0fd454640fb809203ec0078a3707ea2a0a07dc40f04422f6a033c08b006e00bc0338a7b01f628ac5a8806b0046001c4c2402385c2334412e82cd02ce0eac1cb80ed008a0c94011411795060974547406b819213f42ad806b02da0bd46658cd1172103ee00780c9000602d45e94067811600dc0248b51011600bc0078a7b081e28ac0338b6a811700bc08b8163011606e41aa82230a0215bc08980fb0339058e01b81c5027700045424117806e045c1708cd1059a0e5c12d411780022d4a077c2df1a8633ac1c682f50661014616f81171a86059c1488045071a0adc641827c806f00dc028825d141d036e6a18ceb071a0bd4609403780a203bc06d80370016097427e8553087e2f4206dc05101de103c12e800b01b62d9a077c051005e03bc005803709fa154c21f825d17bd03be005803700060294207800b04ba03bc0458a9880a301445038051000227c2028c13b006e002c27e856d0ac6154c0a9812b16d207d4028413b805e002c01b84fd0aa6000409d800b006e000c052840f150e022c5aa413b887e2e6a086c35504820faa077c25d16f10386085841a815702ac0f040c587ba084203bc0030149019e1ac816280a30684086814e805f061c01780f300ce003c003805100b62662028c41500a2031451d8ba309da2d4a033c187005e05d40338d1901020b9c0008b9c80cf01dc0c3802f00ce05d2049c1c914b9019e08580c50002018c049803f00ce28e2049c05702422e6a03bc411030d016e17082ad068609fa028c30707f20e72017c187082200bc02d8d1905a201b40288077007e350427e858d0aa610fc4f88d0d129101de01f84fd0aa60a740958a0a80db31541cb83071a3203bc036405b805e061c208803f00b6002c003894880b713f42a9805b024210fc02b89c680b70a7402b8a5a80a3003c067402f830e05d40178d19060e038462a838d072e05f402282b1052e0d44077803f182e00ce007805a805f061c01980b7005e297409d8a0e805f00fc2088a5b0ec60b4405b82af082200bc0058a08805f015c27b811b0a2600bc03b8a0902a60142019c03f030e1044085803300c62e6c665855b09fa016e00589f08067061c20a800f006605bc5188a6702fe271a019c03f0822296c27e8563082205b40198153141500ce0a781f516e1008e170827f0b3a016c04980230065062e0d383b083130a440434187976205d412e8182830b03b414040499a3a0b8466880490599020668e8c0d19a20134040418380022e120bac175175d06060078b5082eb104420a817516d22f4c5038bdb02ff10fc5ff8c9282fb0c1c037c32b00dd05d60628b6901fa2e4a0b7c12100ad058e0df84ca82bf057c56b416195621064561415f882e2ac2061c0c31845005e0cd88d911ae005a0abc1bd189d020e08d808282a30d34008405586a630aa014c1b118661f4c0148054829306c41a684bd04f1050e15d87d2820305d40804055869a01541424101820202ae6378c9c80830a84020405f8156136402f401d825e332400e8118827f0e5c1ca828301db0ae4076413b82a6002c1a7413183722a1a094c1b91832044a093c15313c5034e10d80d2821f0c8c675407f860601fa036c06d052d03fe5028153160d03d60c9860681df00b462a830703e600ac1e98cd118fe0222076c2b5008902260378089031e096465340eb85be096c65a40e987a60f6c16440e385d20ad414040e19a320ecc62a40df80aa042206ec00d001224fa06dc22117ad034617182d90089033e067800b000a25ba067c9d3000e250a064c03d03dd017e02f80c38a9e319a055c12704e502961a98222813f0d54052409d86fe06ba00ac40707f6005414d405380a61f6202bc03d00ad02662078b16810f303468e8cd1010309241c0807f8612011203ec357041901d601f8039139901ce2498357037a145c638406983ea0322033c4fb199501960e7805e80ab015404b4063947605b4592406188d211b41c181e280bf049c00380fe80bb0dcc040404f80120b52015c3070055011e00781c08083003c13b402382c6064c63e402197d60a345f485230146008c089401b9742) (q (ReplayFast.packedGroup 6 0x2044d2816f05da105c4d084891351009e003802700fe07244d74027800e003c0138047132e05e465a838d05ea304c20b899a804f07244dd4025804a287c012802f004e01ac5278d410b1a25440278041066a0044524404f9492054451a4027804e0094017804f1a8201742cc8a59082e256402a8a6c80bb28fc0a28a62809f104c027826f1a8216642c6805d00820cd40088a5301f6105c530405d92a625540fb841712ad013e51d841714ba295406d8a66804f0094017802704de080409d4027840228f452b8a5f01b6105c5354025804e00bc012804f00ba2b146a38599177e09bc0958c9d082e2f3a02ec025158a009c0278d470b1a00bc5e289a702ce0042027cbcb171a05445e24027804a009c5624025804a2b1c0178065004a25ac67e859902162afc02a815e804b00bc01d84f30a2233142b68d470b1a16640328069010e08040fa8b930542010402783a30bea0e9417c82f706d6094c19e85b10b6a16ec2d082d300f200941c9848300b9021e6a38001082e021c1114069936200bc6a38417014a088c1aa896280cb00bc03480a100ca0d34606828505a20b7c0ae868b139d019603281a703922b42050cd47198a166405087d3069a0a64606828505a20b7c06580ff0d162812065c03b193a07d406b84171421028610081c917c1019601e806508262b2a034c96b04de01a41a6828505be26bc1a6828505be1164662856d04de094c0d2895d007613e429280d508ba02841bd4069840226cc01d84f90a721494662856d04a6069c0d2896101aa01a40ed80a186aa0e3c06580a0827728f40008a56825726ac1508b8e805f00bc20c8bba81830e1c161402f805e10645ab402f805e00de20c8baa805f10645218419005e2bdc000803680e7060c5d7402f80e610640178bae80e71064060841700922ebc0008b87171201cc2098b8280e700040398a7e818310640608417175e04ac01e8001170e2e240d3815714fd03060e484190826105c09d8ac104022eca017c41908262b0c0fa841717620044260833500c2068c605838d018200bc69e406188d201841c184a503d2046412b826702ed04ae007800b13d9035e0a985530ac615b4095814f0342046c06b413b801627e44fb89ff13fa01cc4e440c9801e002c4f9404d88320132063cbef184502060058007128901fe0078172809b01345b4804d02962ef403f8ac717aa09745ec848b172501fe0a6816b17a90136026807f16ba000412e8b5280ff2dd4026c04d17560134064841715162b140fa81631791017e00884c10136031a026c001009a017c12e8b8480bf2ec4026c14d082e0524000804d04ba2e8c0b58ba1027631c42b780a4809b00045ce8417010201345f18be1141e09ac0de8a96809b105c209804d028e0a0c14282dd17c62f7c1a9805f137604fc03f4173800e264a0b7c00f000e26420b5c011068a0d2c04580d0815f02bc0e8826481872dc45bf89e513160d4c0a980c282cf0cd4020414d829a2f720b1c133195105365e58001174a09745f2414b80b62bda0a4c05b15f903ee1a9805518ce2e6203fc2b900fd016e58080fb1612052c57a8b191622016c0a480b908262c2a02dc3350676016a06bc16b01ad052e58080fb16222c2406d8149882e2c5a03fc07f059d051e1a08347018e022e03f808a826b001409a414585be310a0a1c0fb160102ae2d780aa81f703ec56f40d180fe03441654135854a17d2090cac516ba04845de8415055e2f24141833503ea131c545412182422d72094c2431946313a090c0fd1719047e2b7814c80df01bc044411d807e2b1208bc1350209043620b8bc881f7005c58c40f983ea0ed2079c0f3001e00244b640f395ca001c4c040dd81ba2714002894e81e332ec651849481d7041c10b8108806b06ac0834023806a008a067c149005300a40e540af85be1122023c047019d008607c802080b7004458a402181d6005c0108a8b03720fac2ac856b034207d456240218042005c5e0402f846e32aa010c0af002e016c0758021002e03245628411037600bc0998c92805f2eb401f826b031600ba075c01716b9008601080af802e2ef2010c021081e005c5e44021802e02bc01080c90266324c56240af802e2d640758017015d03ae0a18001002e2d3a064c001171902be4d380998132052c0a38c8c813330840a28172810f0d4c1aa8a868107002c501406b8402293202dc40f1791015e0078b8c805f00bc20889f504da2672028c415175500be2088ba8804f08045e3402188222eaa00bc021002e2c22011c00500f20a9409280268043008c5638017802e00840178051154e000455282e119a20b3417a838d19f629ba028c021005e005c02d8001154900be00b802f05c2062400b802f05c20b341cb816700d600840758969023e001c02b8a1c802f005c0108aaa802f00bc00b8021010609744e78051010d022e1cb82ce810f2b2455c810d14e10146207800b0072000c2d7822300a20d4c5694083802e00bc036802104ba2b0200bc02113a2008450f800b007213f42b1855b02a605b402b8c75029e047400b844a805f00840008abe8043008c045802f010e0324079809901e2020c4ad800103720d544b78223004214a42b785a908bd020e16d82f5000229d40578355010604a2078c0f1060e32d407e8af281e7022c0408087810e09740118b10810f) (ReplayFast.packedGroup 6 0x940168d1918aa1054183838d072e012c14b801500560d4404e80df0666068c2d7856f033a3294098402d803e042c0318a850372155c0fa8abe804b009468c8c55060e0e5c0374025882a0092013c00d0242007c07e8a8113220394002802713dd00a654280bd1739009e05e8b8a804b009401e8039138900960858063174606ec08a855b17d213f406e899901ce27c2006c00d175e009c006c025005200340008025804a007c5cd8b93005a068c54281b906aa300c0ce8125024615a45f5852317d20dd4147809f014631d41518311079e02b405482fc805b007c0148b93020e15cc08d8a850372044c2ad85590a4e16b42b583550146345c19981a1014e0cd41c681ed012e034c2584029803e2e740008bd4804b00945d780278002007c5c24025881e009c0128001001b2a4405e80e5001a281a012c01f1726007c0128b8c804f2f545e2802717c500960128027823e0292012cba3003f007c0298023804200ba00fc025003e014c011807100262dd2011c023003e2d5a012cb5d003f009400f841100a601b4090810b006a0094029801f00da10440908027158a324c2b48be900da08844d38269000a2802013c02500a601b4020401f804a00ec0858053004e00a40e280710026007c5f181bb02b2283c52e80491375007e038801318fe0abc0238349052e0e5c0624013805a007c16f8013072e0b22014c10b004a00a40908045006b00d45e24045808206ec012811d024200a402289a704d2156c27e80051405011652389a300922802020c03b179100a62088025804a00ec0704025804a09740118baa804b00ec0298023008200941fb8029176a29042768ac08083008c5d4403b807609740118415176100ee011805080530fe40454023805209740118b5c80532dd4011c0530042016c01181c50046075c5e2402380a600840858023004e016a011c02300a6008402d4023804600a412e806080532ef401d802380460a1c029802904ba0164026840f05ba0b5c02280130506030406f81ad192a02240598211096213540fc4029978a014c5628bbd03ea00a44d38137151606e41aa8d35019a31941c680bf0882135425540299406047400280f11515009e02a834d005209e2011c053004e008a01ac2ed02b601ec0f2844703320502013c021004e075c0e28bc48047014c02b80350042009c143810b004600a409b804707f2129c20d839709a6013c0264023808200d45188b711316008c4f2404180820a1c01a80e08083014c02b80350042009c08580cf008204dc02383f9072e134c02684a7009f12cc25582df098a03a4613848e809b0fdc1cb84d30421010602b8093006a015c01e804100ba2b3c563804d009d01761fa895f07ea008c4e5404197a601040278bde80af2d745258ac507ea2a2a020c9b7000a282a01ac03516ba014c0108027081e00d45de803b82022f2201ac1c90216014c0108027007600941cb83f700aa010401a828700ae0424083805d0e1a03d416084af07be0b2202bc10b00a60084013803b05320154012839707ee068c0d68c9500ae096426b8165096604140f68235023601942ca85990ad61404088819f02da28ba032c28d05160d4417a83e280c32f545f1810116e9017607580b1012d00ee02a802500820edc140803b07720e5c1fb805709ae084202bc1f9096100ee12a81ad1a0e04f401d809a80ab1f4c21881ca80a72f9412e8bca809b2744002896a804b009414082850566004a024c0050251011e0228281050a0d24076404585ba0b5c076817a808331040b48053012900ee07b8035827200d2001c04d000500ce58c802f802e2c02013c0030285009616b82dd00260864022400f80ee2f8a005c265021e02ba001c02f00b6000c0058057001e002c0178bc505da105c5e484891779003e00580830005002e20b80250006003c017800b01922e7c0bc8cb5071a0bd45cb8c13174d009601780250006002c0078033050e2e740bc8cb5072e0214186400b8006002c12e8049141d000e013800300022952013c003007628ea001c003005e00ec01e8b53082e07c414f85f516d20d4c5bf4003804e000c0008bbc804f000c01d8b8c800700f40178027000600042098bd28007000c05a4027804e00bc01d8025050e01044f88cb502f2021468a40418896068c0d38ba5174200442608413082e0182013c03b005e2f5401e802708262f7a013cb9d09e62fac0fb8026807701045188041005e011c01d8b5d009e2da2023cb75008301045258a1f004a297416f8285066a104c07180af096a092c534815114c901060238041177a00ec27e856d05be310c563826104a5010601780470076013c00180410219013e00185af0b3203ba023cbd5005e00f4001841700822f8a01dc03b03922b12020c5990155009e20b8be2804b0094013800701e601044c14027804a2aec012804f145200940278027005e00fc51580030b32011c4a68c9d082e28ca023c03f0006011a027c02516ba00bc0128027009e262c6a38599082e2d4c5b4805516fd013e6a380478b5e16640238b6d01de2dea023c417082609c40618b68804f009c0128b5c808307244c44027804a01040178b69131600fc5be8b530542009a020c025146200945b4802f131609746a380a516f201040248126808300fc063840f16dd009e2788cd4804b00940178027000e)))) (q (q (ReplayFast.packedGroup 4 0x2e0058015001a008a00ac00b003e0052005c00b0056105c5f1802b00162dd45ea841917622b3c0008a97173a06f40998bf4801700ac001802d0056006c4e18417003a104c20c84c10022002c19a89c1133226dc4cf80b913610076015802d0036105c00e802b082610644e089b7137e26c44cf80bb1331007612e802c8037097409781cb082604bc6648155020e105c6848419004a04dc013801d094200dc0d98c9704720d8c26184b3071a0e5c03981a300360344048808d07160a640178031000200a41028a9080632e4c1e28a848037006c018803514762e4c5d18b9b150a01f455f40378346105c08c823d02e208ec259838d06c601cc018803514762e8c5428abf07de2d4a01ac29f00022f4a018c02f006208141e28b688063006c5498a8501762a42017cbdb078a2a72016cbc50056105c4d3803717962f24001841317822d745de8001171a04b40718cc902aa04bc083801d00be2f1c5458031053207ea00ec103003900ae4be8b3300560004592402b96662cf459680b705be0a04593828505320cd421a8a78805300045b44027808602fc08b4025974a007e0008bdc801b007c0068bdc803f00040068015803e2e92006c00d16d20004006801f16a5003600a800d01fa007c5c94015801a03f400a801f00510056013800d003e) (ReplayFast.packedGroup 3 0x5c008800f000e023c006800b002a103c59389db166e0d5409a4015803a005c003800d168a003c047800d0016276c5588cb9002707d400c4011801e001c047800d0016276c20a8005156229e459180f91689001e0068007168e2ccc007800100262c92003c00d164e006c0068b23001a29e400a81f500160034007805b000e0eb45a18011066a0dec599401d807e006e0068ab0802b2d1c006c015001a00ca00bcbcb165a00840068b008013002c004800513e1004e0388012802b0264005400f978a2f9400a8b3d0016005c5ea80d9173a07145078417000a00e40074017978a2f9400a8bb108322cf200ac00d002d)) (q (ReplayFast.packedGroup 2 0x105c12e8001000a00fc004806709fa2d4c542801317450016007825d011e00140058067157d001601c89d08003003c0478075001a0584007825d16ae07d45c28a890002003c20b808f000a15b46548bb8800b002c27e800513ed00460018007800e00345994007801a00440038b228023003453c4007803a) (q (ReplayFast.packedGroup 1 0x2d745e482a5040a2a2a002c1a30002003c0088573023a000c003800b08262eac5e48bc1140604d41ac8a8a8007105c0034001800e000c007800b011e) (ReplayFast.packedGroup 0 0x708320004003800b000600142098bc11756))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18577 : (runProg 6 (evenMask 217) (s18577,get4 s18577 0) p18577).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6511 := (m.poolC false [24, 51] [63] 0 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h53 h57 h67 h73 h74 h85 h115 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u75 := (R u74 (R u73 (R u65 Z434 65) 73) 74)
  have u77 := (R u74 (R u73 (R u65 Z437 65) 73) 74)
  have u89 := (R u74 (R u73 (R u65 Z440 65) 73) 74)
  have u105 := (R u74 (R u73 (R u65 Z441 65) 73) 74)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u53 (R u49 Z2500 49) 53)
  have u17 := (R u53 (R u49 Z2501 49) 53)
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u54 := (R u53 (R u49 (R u21 Z2688 21) 49) 53)
  have u55 := (R u53 (R u49 (R u21 Z2694 21) 49) 53)
  have u61 := (R u53 (R u49 (R u21 Z2699 21) 49) 53)
  have u37 := (R u53 (R u49 (R u21 Z2700 21) 49) 53)
  have good : Claims4 f s18577 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5397,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u32 Z1523 32),(R Z7010 u37 37),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2477 112),Z3877⟩,⟨⟨Z379,Z5852,Z379,Z379⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R Z7354 u37 37) u75 75),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,(R u115 Z3033 115),Z4914⟩,⟨⟨(R (R Z908 u17 17) u50 50),(R Z6494 u89 89),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z2004,(R (R (R Z7542 u37 37) u55 55) u119 119),Z2004,Z2004⟩,Z3328,Z5082⟩,⟨⟨(R u32 Z1210 32),(R Z6829 u89 89),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2279 112),(R (R Z7731 u61 61) u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3617,Z5234⟩⟩,⟨⟨⟨Z160,Z5547,Z160,Z160⟩,⟨(R u32 Z1575 32),(R (R Z7091 u55 55) u119 119),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2647,Z4744⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z6006,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1822,(R Z7395 u75 75),Z1822,Z1822⟩,Z3100,Z4950⟩,⟨⟨Z993,(R (R Z6586 u55 55) u119 119),Z993,Z993⟩,⟨(R u112 Z2061 112),(R (R Z7583 u54 54) u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3399,Z5131⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z6856 u37 37) u105 105),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2351 48),(R (R Z7763 u55 55) u119 119),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3675,Z5262⟩⟩,⟨⟨⟨Z247,Z5685,Z247,Z247⟩,⟨(R u32 Z1628 32),(R Z7140 u54 54),(R u32 Z1628 32),(R u32 Z1628 32)⟩,Z2780,Z4778⟩,⟨⟨Z634,(R Z6110 u77 77),Z634,Z634⟩,⟨Z1866,(R (R Z7456 u54 54) u77 77),Z1866,Z1866⟩,Z3189,Z5015⟩,⟨⟨Z1040,Z6717,Z1040,Z1040⟩,⟨Z2176,(R (R Z7626 u54 54) u61 61),Z2176,Z2176⟩,Z3455,Z5152⟩,⟨⟨Z1381,(R (R Z6879 u55 55) u119 119),Z1381,Z1381⟩,⟨(R u48 Z2402 48),(R (R (R Z7804 u37 37) u55 55) u119 119),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3759,Z5293⟩⟩,⟨⟨⟨Z300,Z5761,Z300,Z300⟩,⟨(R u96 Z1649 96),(R Z7165 u54 54),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2985,Z4862⟩,⟨⟨Z749,(R (R Z6324 u77 77) u105 105),Z749,Z749⟩,⟨Z1957,Z7499,Z1957,Z1957⟩,(R u48 (R u32 Z3280 32) 48),Z5058⟩,⟨⟨(R Z1143 u85 85),(R Z6776 u75 75),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R (R Z2238 u75 75) u105 105),(R (R Z7710 u37 37) u89 89),(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,Z3515,Z5185⟩,⟨⟨(R u96 Z1444 96),(R Z6986 u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2437 112),(R (R (R Z7843 u54 54) u55 55) u119 119),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3854,Z5339⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5404,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u32 Z1534 32),(R Z7022 u54 54),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2483 112),Z3881⟩,⟨⟨Z405,Z5943,Z405,Z405⟩,⟨Z1770,(R (R (R Z7366 u55 55) u75 75) u119 119),Z1770,Z1770⟩,(R u115 Z3043 115),Z4921⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R Z6511 u89 89),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z2018,(R (R (R Z7548 u55 55) u105 105) u119 119),Z2018,Z2018⟩,Z3337,Z5091⟩,⟨⟨(R u32 Z1221 32),(R (R Z6834 u54 54) u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2287 112),Z7739,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3632,Z5248⟩⟩,⟨⟨⟨Z187,Z5565,Z187,Z187⟩,⟨(R u32 Z1579 32),(R (R Z7120 u37 37) u89 89),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u115 Z2660 115),Z4752⟩,⟨⟨(R Z588 u10 10),(R Z6026 u61 61),(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1843,(R Z7405 u77 77),Z1843,Z1843⟩,Z3147,Z4973⟩,⟨⟨Z1014,(R Z6630 u105 105),Z1014,Z1014⟩,⟨(R u112 Z2070 112),(R Z7606 u37 37),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3430,Z5138⟩,⟨⟨(R Z1333 u10 10),(R Z6861 u37 37),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2361 48),(R (R Z7771 u37 37) u54 54),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3699,Z5266⟩⟩,⟨⟨⟨Z261,Z5692,Z261,Z261⟩,⟨(R u32 Z1633 32),(R (R Z7147 u37 37) u54 54),(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R (R Z2785 u114 114) u117 117),Z4791⟩,⟨⟨(R Z644 u9 9),Z6146,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R (R Z1918 u97 97) u117 117),(R (R Z7474 u54 54) u77 77),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,Z3208,Z5032⟩,⟨⟨(R u53 (R u21 Z1057 21) 53),(R (R Z6727 u55 55) u119 119),(R u53 (R u21 Z1057 21) 53),(R u53 (R u21 Z1057 21) 53)⟩,⟨(R u74 Z2180 74),Z7630,(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3465,Z5160⟩,⟨⟨(R (R Z1409 u75 75) u89 89),(R Z6923 u75 75),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R u48 Z2407 48),(R (R (R Z7813 u37 37) u55 55) u119 119),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3763,Z5299⟩⟩,⟨⟨⟨Z320,Z5770,Z320,Z320⟩,⟨(R u96 Z1653 96),(R (R (R Z7169 u55 55) u61 61) u119 119),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R (R Z2994 u114 114) u121 121),Z4876⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6342 u77 77),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1962,(R (R (R Z7518 u55 55) u89 89) u119 119),Z1962,Z1962⟩,(R u112 (R u96 Z3306 96) 112),Z5066⟩,⟨⟨Z1147,(R (R Z6788 u54 54) u77 77),Z1147,Z1147⟩,⟨Z2242,(R (R (R (R Z7714 u55 55) u89 89) u105 105) u119 119),Z2242,Z2242⟩,Z3555,Z5197⟩,⟨⟨(R u96 Z1457 96),(R Z6990 u89 89),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2460 48),Z3858,Z5361⟩⟩⟩,⟨⟨⟨⟨Z141,Z5414,Z141,Z141⟩,⟨(R u96 Z1549 96),(R Z7029 u54 54),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u115 (R u113 Z2604 113) 115),Z3885⟩,⟨⟨(R u74 (R u73 Z495 73) 74),(R Z5970 u77 77),(R u74 (R u73 Z495 73) 74),(R u74 (R u73 Z495 73) 74)⟩,⟨Z1796,(R (R (R (R Z7379 u55 55) u75 75) u105 105) u119 119),Z1796,Z1796⟩,Z3052,Z4929⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z6542 u105 105),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u48 Z2035 48),(R (R (R Z7557 u54 54) u55 55) u119 119),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3352,Z5108⟩,⟨⟨(R u96 Z1236 96),(R Z6840 u37 37),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2308,(R Z7748 u105 105),Z2308,Z2308⟩,Z3644,Z5253⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5575,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1599 96),(R (R (R Z7124 u55 55) u89 89) u119 119),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u115 Z2664 115),Z4762⟩,⟨⟨(R Z616 u75 75),(R Z6058 u89 89),(R Z616 u75 75),(R Z616 u75 75)⟩,⟨Z1853,(R (R (R Z7419 u55 55) u77 77) u119 119),Z1853,Z1853⟩,(R (R Z3156 u117 117) u121 121),Z4996⟩,⟨⟨Z1019,(R (R Z6650 u61 61) u105 105),Z1019,Z1019⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7610 u37 37),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3436,Z5143⟩,⟨⟨(R u74 Z1353 74),(R (R (R Z6865 u55 55) u105 105) u119 119),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u112 Z2375 112),(R (R (R Z7787 u54 54) u55 55) u119 119),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3707,Z5271⟩⟩,⟨⟨⟨Z270,Z5704,Z270,Z270⟩,⟨(R u32 Z1640 32),(R Z7152 u105 105),(R u32 Z1640 32),(R u32 Z1640 32)⟩,Z2879,Z4819⟩,⟨⟨(R u74 Z715 74),(R Z6254 u75 75),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1924,(R (R Z7480 u54 54) u77 77),Z1924,Z1924⟩,(R Z3236 u55 55),Z5038⟩,⟨⟨Z1095,(R Z6740 u37 37),Z1095,Z1095⟩,⟨Z2189,(R (R Z7690 u89 89) u105 105),Z2189,Z2189⟩,Z3493,Z5172⟩,⟨⟨(R u32 Z1414 32),(R (R (R Z6942 u55 55) u77 77) u119 119),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2411 48),(R (R Z7818 u54 54) u105 105),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3823,Z5305⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5817,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1727,(R (R (R Z7302 u54 54) u75 75) u77 77),Z1727,Z1727⟩,Z3005,Z4889⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z6386 u55 55) u119 119),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1972,Z7525,Z1972,Z1972⟩,Z3318,Z5070⟩,⟨⟨Z1191,Z6797,Z1191,Z1191⟩,⟨(R u48 Z2253 48),(R (R (R Z7719 u55 55) u89 89) u119 119),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3566,Z5203⟩,⟨⟨Z1478,(R (R Z6997 u55 55) u119 119),Z1478,Z1478⟩,(R u48 Z2468 48),Z3863,Z5376⟩⟩⟩,⟨⟨⟨⟨Z155,Z5526,Z155,Z155⟩,⟨(R u96 Z1560 96),(R (R (R Z7064 u55 55) u75 75) u119 119),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u115 (R u113 Z2617 113) 115),Z4737⟩,⟨⟨Z518,Z5990,Z518,Z518⟩,⟨Z1818,(R (R Z7390 u54 54) u75 75),Z1818,Z1818⟩,Z3078,Z4933⟩,⟨⟨(R (R Z983 u67 67) u81 81),(R Z6570 u37 37),(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u48 Z2047 48),(R (R (R Z7563 u55 55) u61 61) u119 119),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3393,Z5116⟩,⟨⟨(R u96 Z1245 96),(R (R Z6844 u55 55) u119 119),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2343 u77 77) u105 105),(R Z7754 u54 54),(R (R Z2343 u77 77) u105 105),(R (R Z2343 u77 77) u105 105)⟩,Z3651,Z5258⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z5603,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u96 Z1605 96),Z7131,(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2674,Z4773⟩,⟨⟨Z627,(R Z6076 u105 105),Z627,Z627⟩,⟨Z1859,(R (R (R Z7439 u54 54) u77 77) u89 89),Z1859,Z1859⟩,(R (R Z3180 u54 54) u61 61),Z5001⟩,⟨⟨Z1030,(R (R Z6686 u54 54) u61 61),Z1030,Z1030⟩,⟨Z2141,Z7621,Z2141,Z2141⟩,Z3446,Z5147⟩,⟨⟨Z1374,Z6872,Z1374,Z1374⟩,⟨(R u112 Z2388 112),(R (R Z7792 u55 55) u119 119),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3716,Z5280⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5743,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1645 96),(R (R Z7157 u61 61) u105 105),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2946,Z4847⟩,⟨⟨Z737,(R (R Z6307 u77 77) u89 89),Z737,Z737⟩,⟨Z1953,(R (R (R (R Z7485 u55 55) u61 61) u77 77) u119 119),Z1953,Z1953⟩,Z3260,Z5046⟩,⟨⟨Z1139,(R Z6747 u61 61),Z1139,Z1139⟩,⟨Z2209,(R (R (R Z7705 u37 37) u89 89) u105 105),Z2209,Z2209⟩,Z3503,Z5178⟩,⟨⟨(R u32 Z1430 32),Z6965,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2431 112),(R (R (R Z7827 u55 55) u105 105) u119 119),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3831,Z5328⟩⟩,⟨⟨⟨Z354,Z5839,Z354,Z354⟩,⟨(R (R Z1737 u33 33) u50 50),(R (R (R Z7328 u55 55) u75 75) u119 119),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,(R (R Z3025 u51 51) u57 57),Z4907⟩,⟨⟨Z883,(R Z6418 u37 37),Z883,Z883⟩,⟨Z1995,Z7533,Z1995,Z1995⟩,Z3323,Z5077⟩,⟨⟨(R Z1199 u119 119),Z6809,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u112 Z2269 112),(R (R Z7725 u54 54) u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3613,Z5217⟩,⟨⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z7003,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,(R u112 Z2473 112),Z3873,Z5391⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),Z5399,(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33)⟩,⟨(R u32 Z1531 32),(R (R (R Z7012 u37 37) u55 55) u119 119),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2478 112),Z3878⟩,⟨⟨Z380,Z5858,Z380,Z380⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R Z7355 u75 75) u105 105),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,(R u115 Z3034 115),Z4915⟩,⟨⟨Z920,(R Z6498 u89 89),Z920,Z920⟩,⟨Z2007,(R Z7544 u37 37),Z2007,Z2007⟩,Z3331,Z5083⟩,⟨⟨(R u32 Z1215 32),(R (R Z6831 u37 37) u89 89),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2280 112),Z7735,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3618,Z5236⟩⟩,⟨⟨⟨Z161,Z5549,Z161,Z161⟩,⟨(R u32 Z1576 32),Z7101,(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R (R Z2651 u50 50) u51 51),Z4745⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R (R Z6014 u55 55) u119 119),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1826,(R Z7398 u77 77),Z1826,Z1826⟩,Z3101,Z4951⟩,⟨⟨Z998,Z6594,Z998,Z998⟩,⟨(R u112 Z2064 112),(R (R (R Z7584 u55 55) u89 89) u119 119),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3424,Z5132⟩,⟨⟨Z1307,(R Z6857 u37 37),Z1307,Z1307⟩,⟨(R u48 Z2352 48),(R (R Z7764 u55 55) u119 119),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3680,Z5263⟩⟩,⟨⟨⟨Z249,Z5686,Z249,Z249⟩,⟨(R u32 Z1629 32),(R (R Z7141 u55 55) u119 119),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R (R Z2781 u114 114) u117 117),Z4779⟩,⟨⟨Z638,Z6130,Z638,Z638⟩,⟨Z1869,(R (R (R Z7457 u55 55) u77 77) u119 119),Z1869,Z1869⟩,Z3192,Z5017⟩,⟨⟨Z1041,Z6721,Z1041,Z1041⟩,⟨(R u74 Z2177 74),(R (R Z7627 u55 55) u119 119),(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3456,Z5153⟩,⟨⟨Z1385,(R (R (R Z6880 u55 55) u61 61) u119 119),Z1385,Z1385⟩,⟨(R u48 Z2404 48),(R Z7806 u37 37),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3760,Z5294⟩⟩,⟨⟨⟨Z308,Z5764,Z308,Z308⟩,⟨(R u96 Z1650 96),(R (R Z7166 u54 54) u61 61),(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2988,Z4863⟩,⟨⟨Z770,(R Z6326 u77 77),Z770,Z770⟩,⟨Z1958,(R Z7500 u61 61),Z1958,Z1958⟩,(R u48 (R u32 Z3283 32) 48),Z5061⟩,⟨⟨(R Z1144 u85 85),(R Z6777 u75 75),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R Z2239 u75 75) u105 105),(R (R (R Z7711 u37 37) u61 61) u89 89),(R (R Z2239 u75 75) u105 105),(R (R Z2239 u75 75) u105 105)⟩,Z3524,Z5186⟩,⟨⟨(R u96 Z1446 96),(R (R Z6987 u54 54) u89 89),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2453,(R (R (R Z7844 u54 54) u55 55) u119 119),Z2453,Z2453⟩,Z3855,Z5353⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5406,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u32 Z1535 32),(R (R Z7023 u55 55) u119 119),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2485 112),Z3882⟩,⟨⟨(R u74 (R u73 Z486 73) 74),(R Z5951 u61 61),(R u74 (R u73 Z486 73) 74),(R u74 (R u73 Z486 73) 74)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R (R Z7373 u37 37) u55 55) u75 75) u119 119),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z3044,Z4923⟩,⟨⟨Z936,(R Z6526 u89 89),Z936,Z936⟩,⟨Z2025,(R (R Z7553 u55 55) u119 119),Z2025,Z2025⟩,Z3339,Z5097⟩,⟨⟨(R u96 Z1229 96),(R (R (R Z6835 u55 55) u89 89) u119 119),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2292,(R (R Z7743 u37 37) u54 54),Z2292,Z2292⟩,Z3639,Z5249⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5566,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1580 32),(R (R Z7121 u89 89) u105 105),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u115 Z2661 115),Z4756⟩,⟨⟨Z590,(R Z6042 u77 77),Z590,Z590⟩,⟨Z1845,(R (R (R Z7407 u55 55) u77 77) u119 119),Z1845,Z1845⟩,(R (R Z3152 u117 117) u121 121),Z4975⟩,⟨⟨Z1015,(R (R Z6634 u54 54) u105 105),Z1015,Z1015⟩,⟨(R u112 Z2071 112),(R (R Z7607 u37 37) u54 54),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3432,Z5139⟩,⟨⟨(R u74 Z1347 74),(R (R Z6862 u37 37) u61 61),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u48 Z2362 48),(R (R (R Z7772 u37 37) u55 55) u119 119),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3703,Z5267⟩⟩,⟨⟨⟨Z262,Z5694,Z262,Z262⟩,⟨(R u32 Z1636 32),(R (R (R Z7148 u37 37) u55 55) u119 119),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R (R Z2864 u54 54) u55 55),Z4793⟩,⟨⟨Z679,(R (R Z6154 u55 55) u119 119),Z679,Z679⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z7475 u55 55) u77 77) u119 119),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,Z3210,Z5034⟩,⟨⟨(R u53 (R u21 Z1058 21) 53),(R Z6730 u61 61),(R u53 (R u21 Z1058 21) 53),(R u53 (R u21 Z1058 21) 53)⟩,⟨(R u74 Z2181 74),(R Z7631 u61 61),(R u74 Z2181 74),(R u74 Z2181 74)⟩,Z3467,Z5166⟩,⟨⟨(R (R Z1410 u75 75) u89 89),(R (R (R Z6928 u55 55) u75 75) u119 119),(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨(R u48 Z2408 48),(R (R (R (R Z7814 u37 37) u55 55) u61 61) u119 119),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3764,Z5300⟩⟩,⟨⟨⟨(R Z326 u3 3),Z5772,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u96 Z1655 96),Z7170,(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R (R Z2996 u114 114) u121 121),Z4881⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6362,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1966,(R Z7519 u89 89),Z1966,Z1966⟩,(R u112 (R u96 Z3309 96) 112),Z5067⟩,⟨⟨Z1148,(R (R (R Z6789 u55 55) u77 77) u119 119),Z1148,Z1148⟩,⟨(R u48 Z2243 48),(R (R Z7716 u89 89) u105 105),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3559,Z5200⟩,⟨⟨(R u96 Z1458 96),(R (R Z6991 u61 61) u89 89),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2461 48),Z3859,Z5362⟩⟩⟩,⟨⟨⟨⟨Z152,Z5417,Z152,Z152⟩,⟨(R u96 Z1556 96),(R (R Z7031 u55 55) u119 119),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u115 (R u113 Z2605 113) 115),Z3886⟩,⟨⟨(R u74 Z498 74),Z5974,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u115 Z1799 115),(R (R (R Z7384 u55 55) u75 75) u119 119),(R u115 Z1799 115),(R u115 Z1799 115)⟩,Z3054,Z4930⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z6550 u54 54),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u48 Z2038 48),(R (R Z7560 u54 54) u61 61),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3375,Z5109⟩,⟨⟨(R u96 Z1238 96),(R Z6841 u105 105),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2316 u37 37) u61 61),(R (R (R Z7750 u55 55) u105 105) u119 119),(R (R Z2316 u37 37) u61 61),(R (R Z2316 u37 37) u61 61)⟩,Z3645,Z5254⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5582,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1600 96),(R Z7126 u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2671,Z4763⟩,⟨⟨Z621,Z6062,Z621,Z621⟩,⟨Z1856,(R Z7421 u77 77),Z1856,Z1856⟩,(R (R Z3157 u117 117) u121 121),Z4998⟩,⟨⟨Z1025,(R (R Z6658 u55 55) u119 119),Z1025,Z1025⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z7614 u55 55) u105 105) u119 119),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3437,Z5144⟩,⟨⟨Z1360,(R Z6866 u105 105),Z1360,Z1360⟩,⟨(R u112 Z2376 112),(R Z7788 u54 54),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3708,Z5272⟩⟩,⟨⟨⟨Z289,Z5712,Z289,Z289⟩,⟨(R u32 Z1642 32),(R (R Z7153 u54 54) u105 105),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R Z2890 u119 119),Z4824⟩,⟨⟨(R Z721 u77 77),(R (R Z6274 u54 54) u75 75),(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R (R Z1948 u37 37) u54 54),(R (R Z7481 u54 54) u77 77),(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,Z3249,Z5040⟩,⟨⟨(R u21 Z1101 21),(R Z6741 u105 105),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2203,(R (R (R Z7693 u55 55) u89 89) u119 119),Z2203,Z2203⟩,Z3495,Z5173⟩,⟨⟨(R u32 Z1418 32),Z6949,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2428 112),(R (R (R Z7819 u55 55) u105 105) u119 119),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3826,Z5306⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5819,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R (R (R Z7303 u55 55) u75 75) u77 77) u119 119),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,Z3018,Z4892⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6394,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1976,(R Z7526 u54 54),Z1976,Z1976⟩,Z3319,Z5071⟩,⟨⟨(R (R Z1196 u85 85) u119 119),Z6800,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u48 Z2255 48),(R (R Z7722 u61 61) u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3572,Z5206⟩,⟨⟨(R u21 Z1480 21),(R Z7000 u61 61),(R u21 Z1480 21),(R u21 Z1480 21)⟩,(R u48 Z2469 48),Z3864,Z5378⟩⟩⟩,⟨⟨⟨⟨Z156,Z5537,Z156,Z156⟩,⟨(R u96 Z1561 96),(R (R Z7075 u77 77) u105 105),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R (R u115 Z2626 115) u119 119),Z4739⟩,⟨⟨Z519,Z5994,Z519,Z519⟩,⟨Z1819,(R (R (R Z7392 u55 55) u75 75) u119 119),Z1819,Z1819⟩,Z3080,Z4935⟩,⟨⟨Z989,(R Z6574 u105 105),Z989,Z989⟩,⟨(R u48 Z2048 48),(R Z7566 u61 61),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3394,Z5122⟩,⟨⟨Z1255,Z6846,Z1255,Z1255⟩,⟨(R (R Z2344 u77 77) u105 105),(R (R Z7755 u55 55) u119 119),(R (R Z2344 u77 77) u105 105),(R (R Z2344 u77 77) u105 105)⟩,Z3658,Z5259⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5658,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1606 96),(R (R Z7133 u55 55) u119 119),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2774,Z4774⟩,⟨⟨Z628,Z6078,Z628,Z628⟩,⟨Z1860,(R (R (R (R Z7440 u55 55) u77 77) u89 89) u119 119),Z1860,Z1860⟩,(R Z3181 u61 61),Z5007⟩,⟨⟨Z1031,(R (R Z6694 u55 55) u119 119),Z1031,Z1031⟩,⟨Z2144,(R Z7622 u61 61),Z2144,Z2144⟩,Z3447,Z5149⟩,⟨⟨Z1375,(R (R (R Z6874 u54 54) u55 55) u119 119),Z1375,Z1375⟩,⟨(R u112 Z2389 112),(R (R (R Z7793 u55 55) u61 61) u119 119),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3733,Z5285⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5744,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1646 96),(R (R Z7159 u55 55) u119 119),(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2959,Z4854⟩,⟨⟨Z738,(R Z6310 u77 77),Z738,Z738⟩,⟨Z1954,(R Z7490 u89 89),Z1954,Z1954⟩,(R Z3261 u119 119),Z5052⟩,⟨⟨Z1140,(R Z6765 u75 75),Z1140,Z1140⟩,⟨Z2214,(R (R Z7706 u37 37) u89 89),Z2214,Z2214⟩,Z3505,Z5179⟩,⟨⟨(R u32 Z1431 32),(R (R Z6967 u55 55) u119 119),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2432 112),(R (R (R Z7828 u55 55) u105 105) u119 119),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3832,Z5333⟩⟩,⟨⟨⟨Z372,Z5841,Z372,Z372⟩,⟨Z1749,(R (R (R Z7346 u75 75) u89 89) u105 105),Z1749,Z1749⟩,(R u115 Z3030 115),Z4909⟩,⟨⟨Z897,(R Z6422 u105 105),Z897,Z897⟩,⟨(R Z1999 u37 37),(R Z7534 u54 54),(R Z1999 u37 37),(R Z1999 u37 37)⟩,Z3325,Z5078⟩,⟨⟨(R (R Z1200 u85 85) u119 119),Z6812,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u112 Z2273 112),(R (R (R Z7726 u54 54) u61 61) u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3614,Z5224⟩,⟨⟨(R u32 Z1520 32),(R (R Z7005 u55 55) u119 119),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u112 Z2474 112),Z3874,Z5393⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z5401,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u32 Z1532 32),(R (R Z7017 u54 54) u105 105),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2480 112),Z3879⟩,⟨⟨Z392,Z5871,Z392,Z392⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z7358 u55 55) u75 75) u119 119),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,Z3035,Z4916⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R (R Z6506 u89 89) u105 105),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z2014,(R (R Z7545 u37 37) u61 61),Z2014,Z2014⟩,Z3333,Z5086⟩,⟨⟨(R u32 Z1218 32),(R (R Z6832 u89 89) u105 105),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2285 112),(R (R Z7737 u55 55) u119 119),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3619,Z5242⟩⟩,⟨⟨⟨(R Z163 u3 3),Z5559,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R u32 Z1577 32),(R (R Z7103 u55 55) u119 119),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R (R Z2652 u50 50) u51 51),Z4749⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z6018,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1828,(R Z7401 u77 77),Z1828,Z1828⟩,Z3103,Z4971⟩,⟨⟨Z999,(R Z6606 u37 37),Z999,Z999⟩,⟨(R u112 Z2065 112),(R (R Z7593 u55 55) u119 119),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3427,Z5133⟩,⟨⟨Z1309,(R (R Z6858 u37 37) u54 54),Z1309,Z1309⟩,⟨(R u48 Z2359 48),(R (R (R Z7765 u55 55) u61 61) u119 119),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3684,Z5264⟩⟩,⟨⟨⟨Z258,Z5687,Z258,Z258⟩,⟨(R u32 Z1630 32),(R (R Z7145 u37 37) u105 105),(R u32 Z1630 32),(R u32 Z1630 32)⟩,(R (R Z2782 u114 114) u117 117),Z4787⟩,⟨⟨(R Z639 u9 9),Z6134,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨Z1870,(R (R (R (R Z7464 u37 37) u55 55) u77 77) u119 119),Z1870,Z1870⟩,Z3193,Z5019⟩,⟨⟨(R u53 (R u21 Z1046 21) 53),(R Z6723 u37 37),(R u53 (R u21 Z1046 21) 53),(R u53 (R u21 Z1046 21) 53)⟩,⟨(R u74 Z2178 74),(R (R Z7628 u55 55) u119 119),(R u74 Z2178 74),(R u74 Z2178 74)⟩,Z3460,Z5155⟩,⟨⟨(R (R Z1407 u75 75) u89 89),Z6891,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R u48 Z2405 48),(R (R (R (R Z7808 u37 37) u54 54) u55 55) u119 119),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3761,Z5296⟩⟩,⟨⟨⟨Z309,Z5766,Z309,Z309⟩,⟨(R u96 Z1651 96),(R (R Z7167 u55 55) u119 119),(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z2991,Z4864⟩,⟨⟨(R (R Z773 u75 75) u77 77),(R (R Z6330 u54 54) u77 77),(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨Z1959,(R Z7512 u89 89),Z1959,Z1959⟩,(R u48 (R u32 Z3284 32) 48),Z5062⟩,⟨⟨(R Z1145 u85 85),(R Z6780 u77 77),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R Z2240 u75 75),(R (R Z7712 u89 89) u105 105),(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3543,Z5188⟩,⟨⟨(R u96 Z1450 96),(R (R (R Z6988 u55 55) u89 89) u119 119),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2456 48),(R (R (R (R Z7845 u54 54) u55 55) u61 61) u119 119),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3856,Z5356⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5407,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u96 Z1546 96),Z7025,(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2487 112),Z3883⟩,⟨⟨(R u74 (R u73 Z488 73) 74),Z5954,(R u74 (R u73 Z488 73) 74),(R u74 (R u73 Z488 73) 74)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z7377 u75 75) u105 105),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R u115 Z3045 115),Z4926⟩,⟨⟨Z941,Z6534,Z941,Z941⟩,⟨(R Z2028 u119 119),Z7555,(R Z2028 u119 119),(R Z2028 u119 119)⟩,Z3341,Z5100⟩,⟨⟨(R u96 Z1232 96),(R Z6836 u89 89),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2295,(R (R (R Z7744 u37 37) u55 55) u119 119),Z2295,Z2295⟩,Z3641,Z5251⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5570,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1581 32),(R Z7122 u89 89),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u115 Z2662 115),Z4757⟩,⟨⟨(R Z591 u10 10),Z6046,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1846,(R (R Z7412 u77 77) u89 89),Z1846,Z1846⟩,(R (R Z3153 u117 117) u121 121),Z4994⟩,⟨⟨Z1017,(R (R (R Z6638 u55 55) u105 105) u119 119),Z1017,Z1017⟩,⟨(R u112 Z2073 112),(R (R (R Z7608 u37 37) u55 55) u119 119),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3433,Z5141⟩,⟨⟨(R u74 Z1350 74),(R Z6863 u105 105),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u48 Z2363 48),(R Z7773 u37 37),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3704,Z5269⟩⟩,⟨⟨⟨Z263,Z5695,Z263,Z263⟩,⟨(R u32 Z1638 32),(R Z7149 u37 37),(R u32 Z1638 32),(R u32 Z1638 32)⟩,(R Z2865 u55 55),Z4797⟩,⟨⟨Z680,Z6162,Z680,Z680⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R Z7477 u77 77),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,Z3211,Z5035⟩,⟨⟨(R u53 (R u21 Z1062 21) 53),(R Z6737 u89 89),(R u53 (R u21 Z1062 21) 53),(R u53 (R u21 Z1062 21) 53)⟩,⟨(R u74 Z2182 74),(R Z7632 u61 61),(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3488,Z5167⟩,⟨⟨(R Z1411 u75 75),(R Z6937 u77 77),(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u48 Z2409 48),(R Z7815 u37 37),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3793,Z5303⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5775,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1658 96),(R Z7172 u61 61),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R (R Z2997 u114 114) u121 121),Z4885⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6366,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1969,(R (R Z7521 u61 61) u89 89),Z1969,Z1969⟩,(R u112 (R u96 Z3310 96) 112),Z5068⟩,⟨⟨(R u21 Z1160 21),(R Z6795 u89 89),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u48 Z2247 48),(R (R (R Z7717 u61 61) u89 89) u105 105),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3560,Z5201⟩,⟨⟨Z1466,Z6992,Z1466,Z1466⟩,(R u48 Z2462 48),Z3860,Z5368⟩⟩⟩,⟨⟨⟨⟨Z153,Z5459,Z153,Z153⟩,⟨(R u96 Z1558 96),(R (R Z7032 u55 55) u119 119),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u115 (R u113 Z2615 113) 115),Z4733⟩,⟨⟨(R u74 Z501 74),Z5978,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u115 Z1808 115),(R Z7386 u75 75),(R u115 Z1808 115),(R u115 Z1808 115)⟩,Z3075,Z4931⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z6562,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u48 Z2039 48),(R (R Z7561 u55 55) u119 119),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3385,Z5110⟩,⟨⟨(R u96 Z1241 96),Z6842,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2329,(R Z7752 u105 105),Z2329,Z2329⟩,Z3647,Z5255⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5583,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1601 96),(R Z7129 u37 37),(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2672,Z4764⟩,⟨⟨Z622,Z6066,Z622,Z622⟩,⟨Z1857,(R (R (R Z7436 u37 37) u77 77) u89 89),Z1857,Z1857⟩,Z3158,Z4999⟩,⟨⟨Z1027,Z6666,Z1027,Z1027⟩,⟨Z2136,(R Z7616 u105 105),Z2136,Z2136⟩,Z3439,Z5145⟩,⟨⟨Z1363,(R Z6867 u105 105),Z1363,Z1363⟩,⟨(R u112 Z2378 112),(R Z7789 u54 54),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3712,Z5273⟩⟩,⟨⟨⟨Z293,Z5720,Z293,Z293⟩,⟨(R u96 Z1643 96),(R (R (R Z7154 u55 55) u105 105) u119 119),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R Z2891 u119 119),Z4842⟩,⟨⟨Z735,(R (R (R Z6278 u55 55) u75 75) u119 119),Z735,Z735⟩,⟨(R Z1950 u54 54),(R (R (R Z7483 u55 55) u77 77) u119 119),(R Z1950 u54 54),(R Z1950 u54 54)⟩,Z3250,Z5041⟩,⟨⟨Z1134,Z6742,Z1134,Z1134⟩,⟨Z2204,(R Z7695 u89 89),Z2204,Z2204⟩,Z3498,Z5174⟩,⟨⟨(R u32 Z1419 32),(R Z6958 u61 61),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2429 112),(R (R (R (R Z7823 u54 54) u55 55) u105 105) u119 119),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3829,Z5308⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5827,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z7310 u75 75),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,(R (R Z3020 u51 51) u57 57),Z4899⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6410,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1977,(R (R Z7527 u55 55) u119 119),Z1977,Z1977⟩,Z3320,Z5072⟩,⟨⟨(R (R Z1197 u85 85) u119 119),(R Z6807 u89 89),(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u48 Z2260 48),(R (R (R (R Z7723 u54 54) u55 55) u89 89) u119 119),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3575,Z5211⟩,⟨⟨(R u21 Z1483 21),(R Z7001 u37 37),(R u21 Z1483 21),(R u21 Z1483 21)⟩,(R u48 Z2471 48),Z3866,Z5380⟩⟩⟩,⟨⟨⟨⟨Z158,Z5543,Z158,Z158⟩,⟨Z1572,(R (R Z7077 u54 54) u77 77),Z1572,Z1572⟩,Z2628,Z4741⟩,⟨⟨Z522,(R Z5998 u37 37),Z522,Z522⟩,⟨Z1820,(R (R (R Z7393 u55 55) u75 75) u119 119),Z1820,Z1820⟩,Z3081,Z4940⟩,⟨⟨Z990,Z6578,Z990,Z990⟩,⟨(R u48 Z2050 48),(R (R Z7580 u37 37) u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3395,Z5127⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z6848 u37 37),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2349 48),(R (R (R Z7759 u54 54) u55 55) u119 119),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3660,Z5260⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z5666,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u96 Z1607 96),Z7134,(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2775,Z4775⟩,⟨⟨Z632,(R (R Z6086 u55 55) u119 119),Z632,Z632⟩,⟨Z1864,(R (R Z7442 u77 77) u89 89),Z1864,Z1864⟩,(R (R Z3182 u54 54) u61 61),Z5013⟩,⟨⟨Z1036,(R (R (R Z6700 u55 55) u61 61) u119 119),Z1036,Z1036⟩,⟨(R Z2159 u10 10),(R (R (R Z7623 u54 54) u55 55) u119 119),(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3452,Z5150⟩,⟨⟨Z1376,(R (R Z6877 u54 54) u61 61),Z1376,Z1376⟩,⟨(R u112 Z2390 112),(R (R (R (R Z7799 u37 37) u55 55) u105 105) u119 119),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3756,Z5291⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5745,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1647 96),(R (R (R Z7163 u54 54) u55 55) u119 119),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R (R Z2971 u50 50) u57 57),Z4860⟩,⟨⟨Z739,(R Z6314 u77 77),Z739,Z739⟩,⟨Z1955,Z7491,Z1955,Z1955⟩,(R Z3262 u119 119),Z5053⟩,⟨⟨Z1141,(R (R Z6774 u54 54) u75 75),Z1141,Z1141⟩,⟨(R Z2236 u105 105),(R (R (R (R Z7708 u37 37) u55 55) u89 89) u119 119),(R Z2236 u105 105),(R Z2236 u105 105)⟩,Z3506,Z5183⟩,⟨⟨(R u32 Z1432 32),Z6969,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2433 112),(R (R (R (R Z7829 u55 55) u61 61) u105 105) u119 119),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3842,Z5334⟩⟩,⟨⟨⟨Z377,Z5848,Z377,Z377⟩,⟨(R (R Z1759 u97 97) u114 114),(R (R (R (R Z7349 u55 55) u75 75) u89 89) u119 119),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,Z3031,Z4910⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R (R Z6434 u55 55) u119 119),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R (R Z2001 u37 37) u55 55),(R (R Z7535 u55 55) u119 119),(R (R Z2001 u37 37) u55 55),(R (R Z2001 u37 37) u55 55)⟩,Z3326,Z5080⟩,⟨⟨(R u32 Z1206 32),(R (R Z6814 u55 55) u119 119),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2274 112),(R (R (R Z7727 u55 55) u89 89) u119 119),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3615,Z5225⟩,⟨⟨(R u32 Z1521 32),Z7006,(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2475 112),Z3875,Z5395⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z5402,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u32 Z1533 32),(R (R (R Z7018 u55 55) u105 105) u119 119),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2481 112),Z3880⟩,⟨⟨Z403,Z5879,Z403,Z403⟩,⟨Z1765,(R Z7360 u75 75),Z1765,Z1765⟩,(R u115 Z3042 115),Z4920⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R Z6510 u89 89),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z2016,(R (R Z7547 u54 54) u105 105),Z2016,Z2016⟩,Z3335,Z5087⟩,⟨⟨(R u32 Z1219 32),(R Z6833 u89 89),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2286 112),Z7738,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3620,Z5247⟩⟩,⟨⟨⟨(R Z164 u3 3),Z5564,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u32 Z1578 32),(R Z7118 u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u115 Z2659 115),Z4751⟩,⟨⟨Z565,Z6022,Z565,Z565⟩,⟨Z1834,(R Z7402 u77 77),Z1834,Z1834⟩,Z3104,Z4972⟩,⟨⟨Z1005,(R (R (R Z6614 u37 37) u55 55) u119 119),Z1005,Z1005⟩,⟨(R u112 Z2067 112),(R (R Z7601 u55 55) u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3428,Z5137⟩,⟨⟨Z1316,(R (R (R Z6859 u37 37) u55 55) u119 119),Z1316,Z1316⟩,⟨(R u48 Z2360 48),(R Z7768 u61 61),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3697,Z5265⟩⟩,⟨⟨⟨Z260,Z5691,Z260,Z260⟩,⟨(R u32 Z1632 32),(R Z7146 u37 37),(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R (R Z2783 u114 114) u117 117),Z4789⟩,⟨⟨(R Z640 u9 9),(R Z6142 u105 105),(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1899,(R (R (R (R Z7470 u55 55) u77 77) u105 105) u119 119),Z1899,Z1899⟩,Z3207,Z5029⟩,⟨⟨(R u53 (R u21 Z1052 21) 53),Z6725,(R u53 (R u21 Z1052 21) 53),(R u53 (R u21 Z1052 21) 53)⟩,⟨Z2179,(R (R (R Z7629 u55 55) u61 61) u119 119),Z2179,Z2179⟩,Z3463,Z5156⟩,⟨⟨(R Z1408 u89 89),(R (R Z6897 u55 55) u119 119),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u48 Z2406 48),(R (R (R Z7812 u37 37) u55 55) u119 119),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3762,Z5298⟩⟩,⟨⟨⟨Z310,Z5768,Z310,Z310⟩,⟨(R u96 Z1652 96),(R (R Z7168 u55 55) u119 119),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R (R Z2993 u114 114) u121 121),Z4866⟩,⟨⟨Z777,(R (R (R Z6334 u55 55) u77 77) u119 119),Z777,Z777⟩,⟨Z1960,(R (R Z7514 u37 37) u89 89),Z1960,Z1960⟩,(R u112 (R u96 Z3300 96) 112),Z5064⟩,⟨⟨(R Z1146 u85 85),(R Z6787 u77 77),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R (R Z2241 u75 75) u105 105),(R (R (R Z7713 u54 54) u89 89) u105 105),(R (R Z2241 u75 75) u105 105),(R (R Z2241 u75 75) u105 105)⟩,Z3553,Z5196⟩,⟨⟨(R u96 Z1452 96),(R Z6989 u89 89),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2457 48),(R (R Z7849 u55 55) u119 119),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3857,Z5357⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5413,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u96 Z1547 96),(R (R (R Z7027 u54 54) u55 55) u119 119),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u115 (R u113 Z2603 113) 115),Z3884⟩,⟨⟨(R u74 (R u73 Z491 73) 74),Z5958,(R u74 (R u73 Z491 73) 74),(R u74 (R u73 Z491 73) 74)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z7378 u54 54) u75 75) u105 105),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R Z3048 u121 121),Z4927⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R Z6538 u37 37),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z2030,(R Z7556 u61 61),Z2030,Z2030⟩,Z3351,Z5104⟩,⟨⟨(R u96 Z1235 96),(R (R Z6838 u61 61) u89 89),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2302,(R (R Z7747 u37 37) u61 61),Z2302,Z2302⟩,Z3642,Z5252⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5571,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1582 32),(R (R Z7123 u54 54) u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u115 Z2663 115),Z4758⟩,⟨⟨(R u74 Z606 74),Z6050,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨Z1848,(R Z7417 u77 77),Z1848,Z1848⟩,(R Z3155 u117 117),Z4995⟩,⟨⟨Z1018,(R Z6646 u105 105),Z1018,Z1018⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7609 u37 37),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3434,Z5142⟩,⟨⟨(R u74 Z1352 74),(R (R Z6864 u54 54) u105 105),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u48 Z2364 48),(R (R (R Z7778 u55 55) u105 105) u119 119),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3706,Z5270⟩⟩,⟨⟨⟨Z265,Z5703,Z265,Z265⟩,⟨(R u32 Z1639 32),(R (R Z7151 u37 37) u61 61),(R u32 Z1639 32),(R u32 Z1639 32)⟩,(R Z2866 u54 54),Z4816⟩,⟨⟨(R Z697 u10 10),(R (R Z6234 u75 75) u77 77),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R (R Z7479 u54 54) u55 55) u77 77) u119 119),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,(R (R Z3235 u55 55) u61 61),Z5036⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z6738,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R Z2183 u105 105),(R (R Z7689 u37 37) u89 89),(R Z2183 u105 105),(R Z2183 u105 105)⟩,Z3489,Z5168⟩,⟨⟨(R (R Z1412 u75 75) u89 89),(R (R Z6941 u54 54) u77 77),(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨(R u48 Z2410 48),(R (R Z7817 u37 37) u61 61),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3799,Z5304⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5784,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1712,(R (R Z7293 u75 75) u77 77),Z1712,Z1712⟩,Z2999,Z4888⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6370 u37 37),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1970,Z7522,Z1970,Z1970⟩,Z3317,Z5069⟩,⟨⟨(R Z1173 u55 55),Z6796,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u48 Z2249 48),(R (R Z7718 u54 54) u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3561,Z5202⟩,⟨⟨Z1472,(R Z6993 u37 37),Z1472,Z1472⟩,(R u48 Z2466 48),Z3861,Z5374⟩⟩⟩,⟨⟨⟨⟨Z154,Z5525,Z154,Z154⟩,⟨(R u96 Z1559 96),(R (R Z7060 u37 37) u75 75),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u115 (R u113 Z2616 113) 115),Z4734⟩,⟨⟨(R u74 (R Z511 u66 66) 74),(R Z5986 u89 89),(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R (R Z1813 u67 67) u97 97),(R (R (R (R Z7388 u54 54) u55 55) u75 75) u119 119),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,Z3077,Z4932⟩,⟨⟨Z967,(R Z6566 u61 61),Z967,Z967⟩,⟨(R u48 Z2045 48),(R (R Z7562 u55 55) u119 119),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3392,Z5114⟩,⟨⟨(R u96 Z1242 96),(R Z6843 u54 54),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2335,(R (R Z7753 u61 61) u105 105),Z2335,Z2335⟩,Z3649,Z5257⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5586,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1602 96),(R Z7130 u105 105),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2673,Z4768⟩,⟨⟨Z626,(R Z6074 u105 105),Z626,Z626⟩,⟨Z1858,(R (R Z7438 u77 77) u89 89),Z1858,Z1858⟩,(R (R Z3179 u54 54) u61 61),Z5000⟩,⟨⟨Z1029,(R Z6682 u54 54),Z1029,Z1029⟩,⟨Z2138,(R (R Z7619 u55 55) u119 119),Z2138,Z2138⟩,Z3445,Z5146⟩,⟨⟨Z1370,(R (R Z6870 u55 55) u119 119),Z1370,Z1370⟩,⟨(R u112 Z2385 112),(R (R Z7791 u55 55) u119 119),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3715,Z5279⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5733,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1644 96),(R Z7155 u105 105),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2892,Z4843⟩,⟨⟨Z736,(R (R Z6305 u77 77) u89 89),Z736,Z736⟩,⟨Z1951,(R (R (R Z7484 u55 55) u77 77) u119 119),Z1951,Z1951⟩,Z3253,Z5043⟩,⟨⟨Z1137,Z6746,Z1137,Z1137⟩,⟨Z2205,(R (R (R Z7701 u55 55) u89 89) u119 119),Z2205,Z2205⟩,Z3500,Z5177⟩,⟨⟨(R u32 Z1425 32),(R Z6960 u89 89),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2430 112),(R (R Z7825 u54 54) u105 105),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3830,Z5309⟩⟩,⟨⟨⟨Z353,Z5833,Z353,Z353⟩,⟨(R (R Z1736 u33 33) u50 50),(R (R (R Z7316 u55 55) u75 75) u119 119),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,(R (R Z3023 u51 51) u57 57),Z4904⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6414,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1984,(R Z7532 u105 105),Z1984,Z1984⟩,Z3321,Z5076⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z6808,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u48 Z2261 48),(R (R Z7724 u54 54) u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3591,Z5216⟩,⟨⟨(R Z1489 u61 61),(R Z7002 u105 105),(R Z1489 u61 61),(R Z1489 u61 61)⟩,(R u112 Z2472 112),Z3868,Z5390⟩⟩⟩,⟨⟨⟨⟨Z159,Z5544,Z159,Z159⟩,⟨(R u32 Z1573 32),(R (R (R Z7078 u55 55) u77 77) u119 119),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2646,Z4743⟩,⟨⟨Z531,(R Z6002 u105 105),Z531,Z531⟩,⟨Z1821,(R (R (R (R Z7394 u55 55) u61 61) u75 75) u119 119),Z1821,Z1821⟩,Z3092,Z4946⟩,⟨⟨Z992,(R Z6582 u54 54),Z992,Z992⟩,⟨(R u112 Z2058 112),(R Z7582 u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3397,Z5128⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z6852 u55 55) u119 119),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2350 48),(R (R Z7762 u54 54) u61 61),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3672,Z5261⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z5680,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u96 Z1608 96),(R Z7136 u61 61),(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2776,Z4777⟩,⟨⟨Z633,Z6094,Z633,Z633⟩,⟨Z1865,(R (R (R Z7449 u55 55) u77 77) u119 119),Z1865,Z1865⟩,(R Z3184 u54 54),Z5014⟩,⟨⟨Z1037,Z6713,Z1037,Z1037⟩,⟨(R Z2162 u10 10),(R Z7625 u54 54),(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3454,Z5151⟩,⟨⟨Z1380,(R (R Z6878 u55 55) u119 119),Z1380,Z1380⟩,⟨Z2401,(R (R (R Z7802 u37 37) u61 61) u105 105),Z2401,Z2401⟩,Z3758,Z5292⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5746,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1648 96),(R Z7164 u54 54),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2984,Z4861⟩,⟨⟨Z740,(R (R Z6322 u77 77) u105 105),Z740,Z740⟩,⟨Z1956,(R (R Z7497 u55 55) u119 119),Z1956,Z1956⟩,(R u48 (R u32 Z3274 32) 48),Z5056⟩,⟨⟨(R Z1142 u85 85),(R (R (R Z6775 u55 55) u75 75) u119 119),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R Z2237 u75 75) u105 105),(R (R Z7709 u37 37) u89 89),(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,Z3512,Z5184⟩,⟨⟨(R u96 Z1440 96),(R Z6970 u61 61),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2435 112),(R (R (R Z7833 u54 54) u55 55) u119 119),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3852,Z5338⟩⟩,⟨⟨⟨Z378,Z5849,Z378,Z378⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z7353 u75 75),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,Z3032,Z4913⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z6442,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R Z2002 u55 55),(R Z7540 u37 37),(R Z2002 u55 55),(R Z2002 u55 55)⟩,Z3327,Z5081⟩,⟨⟨(R u32 Z1209 32),Z6816,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2275 112),(R (R (R Z7728 u55 55) u89 89) u119 119),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3616,Z5228⟩,⟨⟨(R u32 Z1522 32),Z7007,(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2476 112),Z3876,Z5396⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18577 ok18577)

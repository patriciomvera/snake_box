import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s39057 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3473723) (lf 108864805060676) (lf 1138821)) (node (lf 3288703019) (lf 8043699245025388494892) (lf 3288703019) (lf 3288703019)) (node (lf 112713566560397) (lf 141303619682346) (lf 112713566560397) (lf 112713566560397)) (node (lf 1108016365787725990) (lf 7305658328797149446158) (lf 1108016365787725990) (lf 1108016365787725990))) (node (node (lf 7527046286980775231620) (lf 3178857) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 93091568025198314593222676) (lf 7527172404258653405242) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 50033618231379) (lf 6124949611188743929864) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986913395) (lf 13153894420) (lf 7986913395) (lf 7986913395))) (node (node (lf 117659959279768) (lf 8043555114444149587984) (lf 117659959279768) (lf 117659959279768)) (node (lf 16980091067) (lf 630578723279699976) (lf 16980091067) (lf 16980091067)) (node (lf 5973401673) (lf 7305793433487435923464) (lf 5973401673) (lf 5973401673)) (node (lf 68727732002907) (lf 8781596019677272358938) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 1319069) (lf 7895990182247599030312) (lf 1319069) (lf 1319069)) (node (lf 1468220762757857351) (lf 141300532297748) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14832853149) (lf 9076545758776975998988) (lf 14832853149) (lf 14832853149)) (node (lf 3178761) (lf 134151559610406) (lf 3178761) (lf 3178761)))) (node (node (node (lf 84122371432581) (lf 3342661) (lf 127556905664586) (lf 84122371432581)) (node (lf 846773498580074636) (lf 7896026214343152943150) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 61029271330891) (lf 15972810785) (lf 61029271330891) (lf 61029271330891)) (node (lf 909419) (lf 127552879132686) (lf 909419) (lf 909419))) (node (node (lf 96217938911371) (lf 3441009) (lf 96217938911371) (lf 96217938911371)) (node (lf 3825655861) (lf 9298276008120105762874) (lf 3825655861) (lf 3825655861)) (node (lf 1744981) (lf 8559928836122088685576) (lf 1744981) (lf 1744981)) (node (lf 13724936101522781667380) (lf 1108000964973576212) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 3959660571) (lf 9371765728147973521432) (lf 3959660571) (lf 3959660571)) (node (lf 12819325103) (lf 1157560353292206088) (lf 12819325103) (lf 12819325103)) (node (lf 16711885001) (lf 5682236762817187397644) (lf 16711885001) (lf 16711885001)) (node (lf 139654890217658) (lf 891802890870800420) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 30239724216359) (lf 9371846801737359360040) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259970569) (lf 1157552657918656538) (lf 57729259970569) (lf 57729259970569)) (node (lf 6375989279) (lf 134149814779916) (lf 6375989279) (lf 6375989279)) (node (lf 3522833) (lf 8781559997477323096102) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10403029131) (lf 3391821) (lf 137454926381166) (lf 10403029131)) (node (lf 131404458745999) (lf 7896134300734210031662) (lf 131404458745999) (lf 131404458745999)) (node (lf 131405532717199) (lf 1157560357318737988) (lf 131405532717199) (lf 131405532717199)) (node (lf 7583932461) (lf 8781596013080202592270) (lf 7583932461) (lf 7583932461))) (node (node (lf 82209907356971112272592904) (lf 3506553) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16711622837) (lf 9372062992111659581512) (lf 16711622837) (lf 16711622837)) (node (lf 134704738771141) (lf 90169080578056) (lf 134704738771141) (lf 134704738771141)) (node (lf 65428660084791) (lf 8781397861293667696666) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1286173) (lf 8855220867485170778140) (lf 1286173) (lf 1286173)) (node (lf 1564849) (lf 1157555955514064908) (lf 1564849) (lf 1564849)) (node (lf 138003542139091) (lf 945832893064839180) (lf 138003542139091) (lf 138003542139091)) (node (lf 69827243729007) (lf 7305793448880598712356) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 57727112241161) (lf 7527055302971760164908) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595131529) (lf 1157536165915082788) (lf 128106595131529) (lf 128106595131529)) (node (lf 761937) (lf 9076842996352382992396) (lf 761937) (lf 761937)) (node (lf 3473695) (lf 13556596778) (lf 3473695) (lf 3473695)))) (node (node (node (lf 95118293049483) (lf 3490139) (lf 9224480030123436720196) (lf 95118293049483)) (node (lf 11879702701) (lf 9371765743541136310324) (lf 11879702701) (lf 11879702701)) (node (lf 7583965261) (lf 1071972168693039186) (lf 7583965261) (lf 7583965261)) (node (lf 13503584176538449985582) (lf 945846087204503572) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 679963) (lf 3473791) (lf 679963) (lf 679963)) (node (lf 1126004373065261210) (lf 9372062995410194464846) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 119311441748167) (lf 882780298319052808) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955258445145505848) (lf 127553684439066) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10551960966121102983182) (lf 8855220868584682405918) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 1459212463857270853) (lf 891801246435426318) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 9224371956933029609626) (lf 90169349013516) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056881) (lf 9076843009546522525732) (lf 1056881) (lf 1056881))) (node (node (lf 97318121808009) (lf 9297969755648862617644) (lf 97318121808009) (lf 97318121808009)) (node (lf 113263389532298) (lf 1157552658723962918) (lf 113263389532298) (lf 113263389532298)) (node (lf 1777825) (lf 8559982882616152113166) (lf 1777825) (lf 1777825)) (node (lf 3522857) (lf 945866977925742634) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 13221568645) (lf 3375425) (lf 130855037943876) (lf 13221568645)) (node (lf 33538124898317) (lf 8855364991469339918380) (lf 33538124898317) (lf 33538124898317)) (node (lf 990906280989769924) (lf 13154656324) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 62129453998121) (lf 9002758783581515202574) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 43432789811215) (lf 3342697) (lf 43432789811215) (lf 43432789811215)) (node (lf 134153036562613) (lf 8043699252721969889338) (lf 134153036562613) (lf 134153036562613)) (node (lf 6107603027) (lf 7748263089678137262088) (lf 6107603027) (lf 6107603027)) (node (lf 7986896979) (lf 15570108436) (lf 7986896979) (lf 7986896979))) (node (node (lf 10330573015638421438472) (lf 7379481334988652527632) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12684992669) (lf 141296371138568) (lf 12684992669) (lf 12684992669)) (node (lf 8120901717) (lf 9002893888271801679880) (lf 8120901717) (lf 8120901717)) (node (lf 69827243696187) (lf 9076897047244492931098) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 1315079681447624741) (lf 9371729708147047514152) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 118211393167559) (lf 141303216979988) (lf 118211393167559) (lf 118211393167559)) (node (lf 16980353229) (lf 891789696731267084) (lf 16980353229) (lf 16980353229)) (node (lf 3178765) (lf 7748515307749944885286) (lf 3178765) (lf 3178765)))) (node (node (node (lf 110511187370117) (lf 3293511) (lf 137452510462026) (lf 110511187370117)) (node (lf 26941189316623) (lf 7600896323561772761134) (lf 26941189316623) (lf 26941189316623)) (node (lf 61028197523471) (lf 16510099574) (lf 61028197523471) (lf 61028197523471)) (node (lf 8255299691) (lf 137448483930126) (lf 8255299691) (lf 8255299691))) (node (node (lf 783713206245908618) (lf 3539313) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 3825639449) (lf 8855355999663247949896) (lf 3825639449) (lf 3825639449)) (node (lf 46734814781461) (lf 747672307484491784) (lf 46734814781461) (lf 46734814781461)) (node (lf 138555110105300) (lf 6125057707475405668378) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 6107160603) (lf 6346391615862070296604) (lf 6107160603) (lf 6107160603)) (node (lf 12819292319) (lf 1157509776025010188) (lf 12819292319) (lf 12819292319)) (node (lf 1794139) (lf 78074720927756) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 1098968476816850980) (lf 2072701) (lf 2072701))) (node (node (lf 100617059377319) (lf 9150512894450206359592) (lf 100617059377319) (lf 100617059377319)) (node (lf 99135754527527676485861384) (lf 1157562553523453978) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 17114587355) (lf 7748515293456293724172) (lf 17114587355) (lf 17114587355)) (node (lf 3473689) (lf 8560235097389424853030) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13624369291) (lf 3293523) (lf 7748524331441874059332) (lf 13624369291)) (node (lf 1071961176731410574) (lf 9298086850338686091310) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8781650092566125297862) (lf 1157555959406379078) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1639371844128178220) (lf 9224443971639603740686) (lf 1639371844128178220) (lf 1639371844128178220))) (node (node (lf 79724190736521) (lf 3277179) (lf 79724190736521) (lf 79724190736521)) (node (lf 1531963) (lf 9150566957436944203852) (lf 1531963) (lf 1531963)) (node (lf 1098999269854716114) (lf 9002749773083725561864) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 13798732086116386258998) (lf 10335109146) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 85837127663781805736280084) (lf 9371765730346996776988) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1548465) (lf 141296773791758) (lf 1548465) (lf 1548465)) (node (lf 122610245066955) (lf 1125976880844013580) (lf 122610245066955) (lf 122610245066955)) (node (lf 115457138711704186097745982) (lf 7453376408669798318116) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 57727112224777) (lf 9297942734051098345516) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262142083443753096) (lf 1157555957124677668) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 106390194915959185433296928) (lf 78068144308238) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3195173) (lf 16375513130) (lf 3195173) (lf 3195173)))) (node (node (node (lf 112709673787525) (lf 3408225) (lf 9003056054142271029322) (lf 112709673787525)) (node (lf 11879686289) (lf 9150539922645040398388) (lf 11879686289) (lf 11879686289)) (node (lf 7583965201) (lf 1157555961688080488) (lf 7583965201) (lf 7583965201)) (node (lf 17114718383) (lf 882796790993436692) (lf 17114718383) (lf 17114718383))) (node (node (lf 5704491029) (lf 6420169578360718196752) (lf 5704491029) (lf 5704491029)) (node (lf 4094124085) (lf 9150666042126304673878) (lf 4094124085) (lf 4094124085)) (node (lf 16577667287) (lf 1098953083654062088) (lf 16577667287) (lf 16577667287)) (node (lf 136905775456473) (lf 137449289236506) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10671579279) (lf 8043618172535514284062) (lf 10671579279) (lf 10671579279)) (node (lf 117111747322053) (lf 945833995731091470) (lf 117111747322053) (lf 117111747322053)) (node (lf 6241869909) (lf 7748371178268217606156) (lf 6241869909) (lf 6241869909)) (node (lf 2105585) (lf 891803990382428198) (lf 2105585) (lf 2105585))) (node (node (lf 6789194545579406164104) (lf 7527109346167288709164) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5436448843) (lf 1157560355305472038) (lf 5436448843) (lf 5436448843)) (node (lf 942187) (lf 9224065669270903930894) (lf 942187) (lf 942187)) (node (lf 3309867) (lf 1107996566926999594) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 882795696314450053) (lf 3506497) (lf 111063962566726) (lf 882795696314450053)) (node (lf 90671650296583557193433100) (lf 8855419034664868462636) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 990904631520952460) (lf 13557309514) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1621357445551554600) (lf 1044913185855193102) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 1216014783430656015) (lf 3342701) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 1499191) (lf 9298086856935755857978) (lf 1499191) (lf 1499191)) (node (lf 7718232147) (lf 9076428662987640897544) (lf 7718232147) (lf 7718232147)) (node (lf 68727329415253) (lf 16778215444) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12416393353) (lf 7527172381168909221904) (lf 12416393353) (lf 12416393353)) (node (lf 4228341807) (lf 17248092168) (lf 4228341807) (lf 4228341807)) (node (lf 8120901657) (lf 9002920909869565952008) (lf 8120901657) (lf 8120901657)) (node (lf 67627683373115) (lf 7231871364596804927524) (lf 67627683373115) (lf 67627683373115))) (node (node (lf 99517413531813) (lf 7379535391378320605224) (lf 99517413531813) (lf 99517413531813)) (node (lf 117661570236615) (lf 141297579278362) (lf 117661570236615) (lf 117661570236615)) (node (lf 6376087639) (lf 1107962482066276364) (lf 6376087639) (lf 6376087639)) (node (lf 3211535) (lf 9076680881059448520742) (lf 3211535) (lf 3211535)))) (node (node (node (lf 110512261177481) (lf 3457353) (lf 135254024044626) (lf 110512261177481)) (node (lf 61027123585067) (lf 9297996778346138517550) (lf 61027123585067) (lf 61027123585067)) (node (lf 131405666967755) (lf 891820487016497220) (lf 131405666967755) (lf 131405666967755)) (node (lf 8255266859) (lf 8781532962685419290638) (lf 8255266859) (lf 8255266859))) (node (node (lf 927837191354310794) (lf 3342709) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 8120639513) (lf 9150512912042392404040) (lf 8120639513) (lf 8120639513)) (node (lf 102762089264516544363790356) (lf 84671522357256) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 138554908508340) (lf 7748371185964799000602) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 120407194820747) (lf 8043492070646436053020) (lf 120407194820747) (lf 120407194820747)) (node (lf 516153) (lf 1157516373094875148) (lf 516153) (lf 516153)) (node (lf 67626341195851) (lf 8781289767206029213708) (lf 67626341195851) (lf 67626341195851)) (node (lf 139105067245757) (lf 108862657576996) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 100067236446375) (lf 9150666016837537234984) (lf 100067236446375) (lf 100067236446375)) (node (lf 110514274869385) (lf 11006148641) (lf 110514274869385) (lf 110514274869385)) (node (lf 14967038111) (lf 8560181039900245147660) (lf 14967038111) (lf 14967038111)) (node (lf 3391773) (lf 9076843010646034153510) (lf 3391773) (lf 3391773)))) (node (node (node (lf 42333143965709) (lf 3490133) (lf 8781596042767016542276) (lf 42333143965709)) (node (lf 3288719401) (lf 9371909855430677545006) (lf 3288719401) (lf 3288719401)) (node (lf 8781650092566125265038) (lf 1157540566511796298) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856929871) (lf 909811792090447892) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 114908697059465) (lf 3416479) (lf 114908697059465) (lf 114908697059465)) (node (lf 67624193450027) (lf 8855401038958056620110) (lf 67624193450027) (lf 67624193450027)) (node (lf 65426915254355) (lf 7231871349203642138632) (lf 65426915254355) (lf 65426915254355)) (node (lf 1144050661371592886) (lf 1071941381091835930) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 121506572230797) (lf 9372080982320913285148) (lf 121506572230797) (lf 121506572230797)) (node (lf 1515681) (lf 738678859104550926) (lf 1515681) (lf 1515681)) (node (lf 122610245001371) (lf 84671790792716) (lf 122610245001371) (lf 122610245001371)) (node (lf 140204578824383) (lf 9002902910864219226148) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 89464347826477860678582280) (lf 7379508371979579588652) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1486246157188956235) (lf 141298384584742) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 2105567) (lf 909805195020632078) (lf 2105567) (lf 2105567)) (node (lf 3162407) (lf 909834881834975274) (lf 3162407) (lf 3162407)))) (node (node (node (lf 95118293049477) (lf 3514795) (lf 9224444004624952574026) (lf 95118293049477)) (node (lf 16174686353) (lf 9150485880549023481910) (lf 16174686353) (lf 16174686353)) (node (lf 14027448465) (lf 1157560360137310318) (lf 14027448465) (lf 14027448465)) (node (lf 1974385) (lf 1098969576328445972) (lf 1974385) (lf 1974385))) (node (node (lf 46732801155093) (lf 7379409277394614468624) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094074909) (lf 9372026973210245202010) (lf 4094074909) (lf 4094074909)) (node (lf 135804116164807) (lf 108860778528776) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445854497302006923448) (lf 8781532969282489057306) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 14966579343) (lf 9371927861033094037534) (lf 14966579343) (lf 14966579343)) (node (lf 116561924391109) (lf 1098966829294845966) (lf 116561924391109) (lf 116561924391109)) (node (lf 8389369941) (lf 747674506776330252) (lf 8389369941) (lf 8389369941)) (node (lf 3318163) (lf 1098969576328478758) (lf 3318163) (lf 3318163))) (node (node (lf 8560118009301034123400) (lf 9297996777246626889772) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 6241755211) (lf 1056810) (lf 6241755211) (lf 6241755211)) (node (lf 1908935) (lf 7231862345302922264590) (lf 1908935) (lf 1908935)) (node (lf 3457327) (lf 1071984262045827114) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 40134926016521) (lf 3195205) (lf 134153707094086) (lf 40134926016521)) (node (lf 103365905588388) (lf 9298276000423524368428) (lf 103365905588388) (lf 103365905588388)) (node (lf 44535523106831) (lf 15570108449) (lf 44535523106831) (lf 44535523106831)) (node (lf 15638012073) (lf 107761669537806) (lf 15638012073) (lf 15638012073))) (node (node (lf 113809185431691) (lf 3309935) (lf 113809185431691) (lf 113809185431691)) (node (lf 12416639143) (lf 9371927876426256826426) (lf 12416639143) (lf 12416639143)) (node (lf 119861130461395) (lf 78074452492296) (lf 119861130461395) (lf 119861130461395)) (node (lf 68727329169461) (lf 945866977925742612) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1269787) (lf 9372080975723843518480) (lf 1269787) (lf 1269787)) (node (lf 4228309023) (lf 1157552656710696968) (lf 4228309023) (lf 4228309023)) (node (lf 14564384921) (lf 8781596009781667708936) (lf 14564384921) (lf 14564384921)) (node (lf 114248065300118170422165562) (lf 9076545771971115532324) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 94569275629700) (lf 9371783751342576058408) (lf 94569275629700) (lf 94569275629700)) (node (lf 57729259987013) (lf 1157532866709061658) (lf 57729259987013) (lf 57729259987013)) (node (lf 6376054863) (lf 111060070252556) (lf 6376054863) (lf 6376054863)) (node (lf 3408145) (lf 9002902911963730853926) (lf 3408145) (lf 3408145)))) (node (node (node (lf 900812294115631236) (lf 3195211) (lf 135255500439656) (lf 900812294115631236)) (node (lf 91277957943850287122137102) (lf 9150485876150976970798) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 122609439695047) (lf 945863684692525124) (lf 122609439695047) (lf 122609439695047)) (node (lf 8389484589) (lf 9002902898769591320590) (lf 8389484589) (lf 8389484589))) (node (node (lf 44531361898509) (lf 3408249) (lf 44531361898509) (lf 44531361898509)) (node (lf 12416639129) (lf 9150566955237920948296) (lf 12416639129) (lf 12416639129)) (node (lf 134704738771155) (lf 8781343808202534502408) (lf 134704738771155) (lf 134704738771155)) (node (lf 69827109511223) (lf 7231871359099246788634) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 981871590655615114) (lf 7527046286976412385308) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1056817) (lf 9396297740) (lf 1056817) (lf 1056817)) (node (lf 67626072629275) (lf 9395404812) (lf 67626072629275) (lf 67626072629275)) (node (lf 1153060609606975676) (lf 130852890460196) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 22542605918217) (lf 9372062974519473537064) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035269) (lf 882795691481792545) (lf 128107132035269) (lf 128107132035269)) (node (lf 778333) (lf 8781596011980690964492) (lf 778333) (lf 778333)) (node (lf 3522845) (lf 9224471006431507546150) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1207006484530069517) (lf 3539287) (lf 9224416979728653418564) (lf 1207006484530069517)) (node (lf 3288702993) (lf 9298239972726016966702) (lf 3288702993) (lf 3288702993)) (node (lf 5436465225) (lf 1157560357721391178) (lf 5436465225) (lf 5436465225)) (node (lf 69826438094895) (lf 90162772344852) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7674638256168252850312) (lf 3359103) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 138001528610971) (lf 9371927887421373104206) (lf 138001528610971) (lf 138001528610971)) (node (lf 65427317907527) (lf 8560036922513145774088) (lf 65427317907527) (lf 65427317907527)) (node (lf 66528440295481) (lf 107762474844186) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 990895282853224588) (lf 8043555122140730982430) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 2105505) (lf 9529729038) (lf 2105505) (lf 2105505)) (node (lf 138003407790235) (lf 8781343810401557757964) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105473) (lf 9224281854147646013476) (lf 2105473) (lf 2105473))) (node (node (lf 92919941079177) (lf 7896017206044386557996) (lf 92919941079177) (lf 92919941079177)) (node (lf 120410282221707) (lf 1157533967026012198) (lf 120410282221707) (lf 120410282221707)) (node (lf 2105565) (lf 6125012664882062114830) (lf 2105565) (lf 2105565)) (node (lf 3326247) (lf 1107993268392067114) (lf 3326247) (lf 3326247)))) (node (node (node (lf 6346382602072256233604) (lf 3228003) (lf 9076870056433054236754) (lf 6346382602072256233604)) (node (lf 64324987297813) (lf 9150666024534118629430) (lf 64324987297813) (lf 64324987297813)) (node (lf 16174948553) (lf 1157562559697469558) (lf 16174948553) (lf 16174948553)) (node (lf 111225898279995991730552880) (lf 108856349114388) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 14429905049) (lf 7379472327789397770256) (lf 14429905049) (lf 14429905049)) (node (lf 8389107741) (lf 9372063014101892137072) (lf 8389107741) (lf 8389107741)) (node (lf 16577650887) (lf 130851011411976) (lf 16577650887) (lf 16577650887)) (node (lf 69827377979499) (lf 9002902905366661087258) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 270365) (lf 8855211866882985787432) (lf 270365) (lf 270365)) (node (lf 116561924366468) (lf 270356) (lf 116561924366468) (lf 116561924366468)) (node (lf 8389369885) (lf 7748380185467472363532) (lf 8389369885) (lf 8389369885)) (node (lf 3482023) (lf 111061815083046) (lf 3482023) (lf 3482023))) (node (node (lf 1342130966965354539) (lf 8043681230626878980140) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 100344237589254090412032012) (lf 141300800765994) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1958055) (lf 8781388847497343172622) (lf 1958055) (lf 1958055)) (node (lf 3309881) (lf 1108016358136594474) (lf 3309881) (lf 3309881)))))) (node (node (node (node (node (lf 1130628) (lf 3506491) (lf 111063828348996) (lf 1130628)) (node (lf 33538124898341) (lf 8855355984270085161004) (lf 33538124898341) (lf 33538124898341)) (node (lf 121509793849485) (lf 141303753916458) (lf 121509793849485) (lf 121509793849485)) (node (lf 1908841) (lf 7748380186566983991310) (lf 1908841) (lf 1908841))) (node (node (lf 7527046286980976582788) (lf 3211625) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 134702591025317) (lf 8855337977568157040698) (lf 134702591025317) (lf 134702591025317)) (node (lf 63227757764691) (lf 76974940848136) (lf 63227757764691) (lf 63227757764691)) (node (lf 8255348851) (lf 13288128532) (lf 8255348851) (lf 8255348851))) (node (node (lf 14362787992) (lf 8855211853688846254096) (lf 14362787992) (lf 14362787992)) (node (lf 12685058221) (lf 1157502079175065608) (lf 12685058221) (lf 12685058221)) (node (lf 8120901719) (lf 7748515291257270468616) (lf 8120901719) (lf 8120901719)) (node (lf 68727732002875) (lf 9076743924857162055706) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 1319065) (lf 8043564134837543878696) (lf 1319065) (lf 1319065)) (node (lf 179225630408775) (lf 141300800765972) (lf 179225630408775) (lf 179225630408775)) (node (lf 14832804045) (lf 9224119711366920847372) (lf 14832804045) (lf 14832804045)) (node (lf 3211529) (lf 135251071254566) (lf 3211529) (lf 3211529)))) (node (node (node (lf 92918464454789) (lf 3162439) (lf 130855440597066) (lf 92918464454789)) (node (lf 1433647) (lf 8855256906177794457646) (lf 1433647) (lf 1433647)) (node (lf 61028197556239) (lf 15972966510) (lf 61028197556239) (lf 61028197556239)) (node (lf 1007723) (lf 130851414065166) (lf 1007723) (lf 1007723))) (node (node (lf 113810124955787) (lf 3457393) (lf 113810124955787) (lf 113810124955787)) (node (lf 3825655849) (lf 9372062984415078187066) (lf 3825655849) (lf 3825655849)) (node (lf 48933972369477) (lf 8781289765007005958152) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104933028053) (lf 1126015363751493652) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 6107144219) (lf 9371864807339775852568) (lf 6107144219) (lf 6107144219)) (node (lf 12819325087) (lf 1157503178955145228) (lf 12819325087) (lf 12819325087)) (node (lf 14564270233) (lf 6051171644292049518604) (lf 14564270233) (lf 14564270233)) (node (lf 1144052860663316666) (lf 909817289648717860) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 161631296618535) (lf 9371864816135868874792) (lf 161631296618535) (lf 161631296618535)) (node (lf 57730333745161) (lf 1157555956453589018) (lf 57730333745161) (lf 57730333745161)) (node (lf 8523603999) (lf 135249326424076) (lf 8523603999) (lf 8523603999)) (node (lf 3358995) (lf 9002920926362240368678) (lf 3358995) (lf 3358995)))) (node (node (node (lf 13624254603) (lf 3457357) (lf 135256305746036) (lf 13624254603)) (node (lf 855780697969049742) (lf 8043708253324154880046) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 122609439662223) (lf 1157562556342026308) (lf 122609439662223) (lf 122609439662223)) (node (lf 8389238829) (lf 9076743918260092289038) (lf 8389238829) (lf 8389238829))) (node (node (lf 82209907429036952849072140) (lf 3187075) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416524441) (lf 9372081006510169096264) (lf 12416524441) (lf 12416524441)) (node (lf 134705007206597) (lf 7231862342004387381256) (lf 134705007206597) (lf 134705007206597)) (node (lf 69826975031351) (lf 9002758790178584969242) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 15944730714125) (lf 9371729701549977747484) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564833) (lf 1098955282677243916) (lf 1564833) (lf 1564833)) (node (lf 121510733439131) (lf 1044912086343385100) (lf 121510733439131) (lf 121510733439131)) (node (lf 69826975227999) (lf 7748515306650433257508) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 26940786647049) (lf 7600842279266732589100) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560262142083443769540) (lf 1044925280483049505) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1056861) (lf 9003083041655174840332) (lf 1056861) (lf 1056861)) (node (lf 3490079) (lf 14093533226) (lf 3490079) (lf 3490079)))) (node (node (node (lf 112710479093899) (lf 3539291) (lf 8560235114981610897478) (lf 112710479093899)) (node (lf 11879702697) (lf 8043618184630142189620) (lf 11879702697) (lf 11879702697)) (node (lf 5436448785) (lf 1157555960211685458) (lf 5436448785) (lf 5436448785)) (node (lf 17114734831) (lf 1071946878649925652) (lf 17114734831) (lf 17114734831))) (node (node (lf 150638596145172) (lf 3506559) (lf 150638596145172) (lf 150638596145172)) (node (lf 137451571470490) (lf 9372081009808703979598) (lf 137451571470490) (lf 137451571470490)) (node (lf 135804250415315) (lf 909801896485928968) (lf 135804250415315) (lf 135804250415315)) (node (lf 113643749955257345633878072) (lf 130852219371546) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10551960982613844549658) (lf 6862999530218191224862) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 178125984563269) (lf 1157533965415399438) (lf 178125984563269) (lf 178125984563269)) (node (lf 9224362949183415074970) (lf 7231862344203410636812) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2105599) (lf 9003083054849314373668) (lf 2105599) (lf 2105599))) (node (node (lf 101716168319113) (lf 9371756731943835041836) (lf 101716168319113) (lf 101716168319113)) (node (lf 119860459298954) (lf 1071947978161569825) (lf 119860459298954) (lf 119860459298954)) (node (lf 2105553) (lf 8781343811501069385742) (lf 2105553) (lf 2105553)) (node (lf 3162411) (lf 1044946171204288554) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 11074117765) (lf 3408193) (lf 134153572876356) (lf 11074117765)) (node (lf 4094009387) (lf 9371873825534146887724) (lf 4094009387) (lf 4094009387)) (node (lf 8117504253868195217548) (lf 13288128545) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 66527500509225) (lf 9529802766) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 43433863553039) (lf 3178861) (lf 43433863553039) (lf 43433863553039)) (node (lf 134152768102564) (lf 9298077849736501100602) (lf 134152768102564) (lf 134152768102564)) (node (lf 7718215763) (lf 8559919828922833928200) (lf 7718215763) (lf 7718215763)) (node (lf 8255332435) (lf 15972810772) (lf 8255332435) (lf 8255332435))) (node (node (lf 10330573028833030774804) (lf 7600842263873569800208) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 16980091053) (lf 1157509775756574728) (lf 16980091053) (lf 16980091053)) (node (lf 5973385241) (lf 9076680864566774104072) (lf 5973385241) (lf 5973385241)) (node (lf 69827243630683) (lf 9224480007033692536858) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 160531650773029) (lf 7379517376979811090472) (lf 160531650773029) (lf 160531650773029)) (node (lf 13893181639) (lf 141303619682324) (lf 13893181639) (lf 13893181639)) (node (lf 14832738461) (lf 909804095509184524) (lf 14832738461) (lf 14832738461)) (node (lf 3244301) (lf 8560172046994641551398) (lf 3244301) (lf 3244301)))) (node (node (node (lf 110512261111941) (lf 3342663) (lf 127557442535506) (lf 110512261111941)) (node (lf 34637770743847) (lf 8043618181331607306286) (lf 34637770743847) (lf 34637770743847)) (node (lf 100949364644900102929465414) (lf 17248993398) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449960523) (lf 7305793436785970806798) (lf 7449960523) (lf 7449960523))) (node (node (lf 927828394321764490) (lf 3178869) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8120639541) (lf 9298077857433082495048) (lf 8120639541) (lf 8120639541)) (node (lf 64327135158293) (lf 9126969352) (lf 64327135158293) (lf 64327135158293)) (node (lf 138555110105268) (lf 738675004102967322) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 50031738740763) (lf 6641539521041959993372) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114325175) (lf 738667307118895116) (lf 17114325175) (lf 17114325175)) (node (lf 51133398278219) (lf 7305550241306580729868) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615733) (lf 1107975676205809700) (lf 8389615733) (lf 8389615733))) (node (node (lf 11745435815) (lf 8855401018067335692328) (lf 11745435815) (lf 11745435815)) (node (lf 114912455614661) (lf 747687708901818404) (lf 114912455614661) (lf 114912455614661)) (node (lf 14967070879) (lf 8560172032700990390284) (lf 14967070879) (lf 14967070879)) (node (lf 3490073) (lf 8781596026274342125606) (lf 3490073) (lf 3490073)))) (node (node (node (lf 909811796654784651) (lf 3391829) (lf 8560181070686570725444) (lf 909811796654784651)) (node (lf 8781505959783715618958) (lf 9371873826633658515502) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8191291231262545068174) (lf 1157559257941311558) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1639378441197944876) (lf 747682203089190932) (lf 1639378441197944876) (lf 1639378441197944876))) (node (node (lf 97316511015053) (lf 3309947) (lf 97316511015053) (lf 97316511015053)) (node (lf 33539064422427) (lf 9372026965513663807564) (lf 33539064422427) (lf 33539064422427)) (node (lf 1098997070630109380) (lf 9076536749378697986056) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 140204444672215) (lf 891797393312661530) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 85837127663781805736280076) (lf 8043618171436002656284) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1548449) (lf 693632410155433998) (lf 1548449) (lf 1548449)) (node (lf 138003676356819) (lf 6051225687487578062860) (lf 138003676356819) (lf 138003676356819)) (node (lf 115457138711701987074490430) (lf 7748524313849688014884) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 57728185999369) (lf 9371729710346070769708) (lf 57728185999369) (lf 57728185999369)) (node (lf 1663051) (lf 1157559255659610148) (lf 1663051) (lf 1663051)) (node (lf 1827037) (lf 9529622542) (lf 1827037) (lf 1827037)) (node (lf 3227941) (lf 16509747242) (lf 3227941) (lf 3227941)))) (node (node (node (lf 95118293082253) (lf 3440993) (lf 9076843030437243453514) (lf 95118293082253)) (node (lf 16174686381) (lf 9372026952319524274228) (lf 16174686381) (lf 16174686381)) (node (lf 14027448525) (lf 1157559260223012968) (lf 14027448525) (lf 14027448525)) (node (lf 16040714415) (lf 891803990382395412) (lf 16040714415) (lf 16040714415))) (node (node (lf 5704687637) (lf 7600761199080276983824) (lf 5704687637) (lf 5704687637)) (node (lf 4094124077) (lf 9372026971011221946454) (lf 4094124077) (lf 4094124077)) (node (lf 122609976631495) (lf 1107960283043020808) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905641238745) (lf 7305793443383040573466) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14966579355) (lf 7600959365160463040542) (lf 14966579355) (lf 14966579355)) (node (lf 112713432342661) (lf 1157552657113350158) (lf 112713432342661) (lf 112713432342661)) (node (lf 6241869901) (lf 8560027917512914272268) (lf 6241869901) (lf 6241869901)) (node (lf 3187075) (lf 909818389160345638) (lf 3187075) (lf 3187075))) (node (node (lf 8560118009301034123428) (lf 7600896322462261133356) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 51132458688581) (lf 1157562554328760358) (lf 51132458688581) (lf 51132458688581)) (node (lf 23757471850) (lf 6125057700878335901710) (lf 23757471850) (lf 23757471850)) (node (lf 3326251) (lf 1126010965704917034) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1122313) (lf 3522881) (lf 115462009143366) (lf 1122313)) (node (lf 97318390243469) (lf 9298140892434703007788) (lf 97318390243469) (lf 97318390243469)) (node (lf 990906280989720716) (lf 13557047370) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1621361843598065704) (lf 1071934784022069262) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 1216014783430770703) (lf 3211631) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 65424767508519) (lf 9371873833230728282170) (lf 65424767508519) (lf 65424767508519)) (node (lf 7718264915) (lf 639585915219591176) (lf 7718264915) (lf 7718264915)) (node (lf 68727597867093) (lf 1071964470836232212) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14563877001) (lf 7600959357463881646096) (lf 14563877001) (lf 14563877001)) (node (lf 4228341791) (lf 1157532865501102088) (lf 4228341791) (lf 4228341791)) (node (lf 14564384981) (lf 9076707886164538376200) (lf 14564384981) (lf 14564384981)) (node (lf 67627146502203) (lf 7305658340891777351716) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 99517145063557) (lf 8855274917277769089064) (lf 99517145063557) (lf 99517145063557)) (node (lf 1646665) (lf 10805788698) (lf 1646665) (lf 1646665)) (node (lf 6376087631) (lf 1125976880844193804) (lf 6376087631) (lf 6376087631)) (node (lf 3244303) (lf 7748524314949199642662) (lf 3244303) (lf 3244303)))) (node (node (node (lf 110512261243017) (lf 3490121) (lf 137453047332946) (lf 110512261243017)) (node (lf 61026049810447) (lf 9371783754641110941742) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912858300559) (lf 1157533969039278148) (lf 114912858300559) (lf 114912858300559)) (node (lf 7181262891) (lf 7748524301755060109326) (lf 7181262891) (lf 7181262891))) (node (node (lf 1187857) (lf 3211639) (lf 1187857) (lf 1187857)) (node (lf 94300641405253634983526424) (lf 9371873840927309676616) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 102762974726248130400632852) (lf 7231817306008113594376) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023543) (lf 8560027925209495666714) (lf 2023543) (lf 2023543))) (node (node (lf 120409073901723) (lf 6420241642551826022428) (lf 120409073901723) (lf 120409073901723)) (node (lf 516145) (lf 141296639754252) (lf 516145) (lf 516145)) (node (lf 52232909840411) (lf 693631310173995020) (lf 52232909840411) (lf 52232909840411)) (node (lf 139105067049149) (lf 111061680865316) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1384489) (lf 9298239969427482083368) (lf 1384489) (lf 1384489)) (node (lf 114912455614601) (lf 11007172644) (lf 114912455614601) (lf 114912455614601)) (node (lf 17114587343) (lf 8781541968785162420236) (lf 17114587343) (lf 17114587343)) (node (lf 3440925) (lf 9003083055948826001446) (lf 3440925) (lf 3440925)))) (node (node (node (lf 42334217707533) (lf 3539285) (lf 8781695121958818873412) (lf 42334217707533)) (node (lf 3288719377) (lf 8855419035764380090414) (lf 3288719377) (lf 3288719377)) (node (lf 8781650092016033906830) (lf 1157552661139882058) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826572574799) (lf 1071941381091704852) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 6493974569610265067656) (lf 3441021) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 67623924883483) (lf 9150548944137946316878) (lf 67623924883483) (lf 67623924883483)) (node (lf 65426915254343) (lf 7305658325498614562824) (lf 65426915254343) (lf 65426915254343)) (node (lf 2039929) (lf 1098962979258712090) (lf 2039929) (lf 2039929))) (node (node (lf 990879889489084556) (lf 6420241643651337650206) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 2105529) (lf 1157515273717448718) (lf 2105529) (lf 2105529)) (node (lf 138003407855819) (lf 7231817308207136849932) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445881521099733975230) (lf 8560199067492894195748) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 89464347826477860678565896) (lf 7527082324569524437036) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1486246157188972619) (lf 11140382753) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1826977) (lf 1044913185855012878) (lf 1826977) (lf 1826977)) (node (lf 3211559) (lf 1044942872669356074) (lf 3211559) (lf 3211559)))) (node (node (node (lf 112710479093893) (lf 3539297) (lf 8781695129655400267858) (lf 112710479093893)) (node (lf 8855234388183685070992) (lf 9371846809433940754486) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14027432137) (lf 1157562559160598638) (lf 14027432137) (lf 14027432137)) (node (lf 7584211049) (lf 1107976775717404692) (lf 7584211049) (lf 7584211049))) (node (node (lf 46732801187861) (lf 6420241635954756255760) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107765) (lf 9298276025712291807322) (lf 8389107765) (lf 8389107765)) (node (lf 14430134471) (lf 111059801817096) (lf 14430134471) (lf 14430134471)) (node (lf 9445854496202495295672) (lf 7453376403172240179226) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14966841503) (lf 9372026940224896368670) (lf 14966841503) (lf 14966841503)) (node (lf 954875284611965060) (lf 1157560353694859278) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 6241820701) (lf 91268860657676) (lf 6241820701) (lf 6241820701)) (node (lf 3350935) (lf 1107976775717437478) (lf 3350935) (lf 3350935))) (node (node (lf 8560118009301034107016) (lf 9371783753541599313964) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 5167996941) (lf 2105386) (lf 5167996941) (lf 5167996941)) (node (lf 1908903) (lf 7305649321597894688782) (lf 1908903) (lf 1908903)) (node (lf 3391797) (lf 1108013059601661994) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 40134926082057) (lf 3227973) (lf 135253218738246) (lf 40134926082057)) (node (lf 96768634421388) (lf 9372080991117006307372) (lf 96768634421388) (lf 96768634421388)) (node (lf 52232104534087) (lf 15570575464) (lf 52232104534087) (lf 52232104534087)) (node (lf 136905372803273) (lf 108861181181966) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 96217938927759) (lf 3342703) (lf 96217938927759) (lf 96217938927759)) (node (lf 12819292327) (lf 9150666026733141884986) (lf 12819292327) (lf 12819292327)) (node (lf 14363033811) (lf 7231763262812585050120) (lf 14363033811) (lf 14363033811)) (node (lf 13724936103172250681428) (lf 1044946171204288532) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 2080612379) (lf 6641602569237720039448) (lf 2080612379) (lf 2080612379)) (node (lf 4228243487) (lf 1157555955245629448) (lf 4228243487) (lf 4228243487)) (node (lf 14564368585) (lf 8781695088973470040072) (lf 14564368585) (lf 14564368585)) (node (lf 114248139087094465260372026) (lf 9224119724561060380708) (lf 114248139087094465260372026) (lf 114248139087094465260372026))) (node (node (lf 98967322140804) (lf 7600959370658021179432) (lf 98967322140804) (lf 98967322140804)) (node (lf 40136939708425) (lf 1157533966220705818) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523604055) (lf 115458116829196) (lf 8523604055) (lf 8523604055)) (node (lf 3440913) (lf 9076689888258703278118) (lf 3440913) (lf 3440913)))) (node (node (node (lf 900812294652502148) (lf 3244363) (lf 137454523727976) (lf 900812294652502148)) (node (lf 97318524477583) (lf 7600977388355065577518) (lf 97318524477583) (lf 97318524477583)) (node (lf 113813078204559) (lf 945863682545041476) (lf 113813078204559) (lf 113813078204559)) (node (lf 7181279277) (lf 7748542316153569624078) (lf 7181279277) (lf 7181279277))) (node (node (lf 26939175854089) (lf 3424633) (lf 26939175854089) (lf 26939175854089)) (node (lf 16711622839) (lf 9298239987019668127816) (lf 16711622839) (lf 16711622839)) (node (lf 121510330785989) (lf 9002704737087451774984) (lf 121510330785989) (lf 121510330785989)) (node (lf 66528440148023) (lf 7305658335394219212826) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 981886983952629915) (lf 9371720694350722990108) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 96718788214909369626001440) (lf 882782501436162060) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 104576584825608357357961242) (lf 882782497342128140) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609606779068) (lf 134151425392676) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 57727112241189) (lf 9372080988917983051816) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455598217) (lf 882795695575695396) (lf 114912455598217) (lf 114912455598217)) (node (lf 778329) (lf 9002956940865608237068) (lf 778329) (lf 778329)) (node (lf 3359007) (lf 9224480013630762303526) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1207006484530167821) (lf 3359067) (lf 9003083072441500418116) (lf 1207006484530167821)) (node (lf 3288670225) (lf 9372026949020989390894) (lf 3288670225) (lf 3288670225)) (node (lf 7583965263) (lf 1157562556744679498) (lf 7583965263) (lf 7583965263)) (node (lf 13503584177088541573198) (lf 11006148628) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 7674638256168252833928) (lf 3383707) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 104466222637210) (lf 9150666037728258162766) (lf 104466222637210) (lf 104466222637210)) (node (lf 12617996333166656897094) (lf 8781397851398063046664) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 113643749955258445950943320) (lf 108861986488346) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1302559) (lf 9371720695450234617886) (lf 1302559) (lf 1302559)) (node (lf 9445588753034933305504) (lf 10805690382) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 9224371956933029675210) (lf 9002704739286475030540) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056895) (lf 8560235096289913225252) (lf 1056895) (lf 1056895))) (node (node (lf 128104447402149) (lf 8043591158634331406380) (lf 128104447402149) (lf 128104447402149)) (node (lf 120410416439435) (lf 1157536166049300518) (lf 120410416439435) (lf 120410416439435)) (node (lf 1810593) (lf 84671925010446) (lf 1810593) (lf 1810593)) (node (lf 3424553) (lf 1126007667169984554) (lf 3424553) (lf 3424553)))) (node (node (node (lf 7526974222789667537028) (lf 3260771) (lf 9224444009022999085138) (lf 7526974222789667537028)) (node (lf 11363464596172608667668) (lf 9372026953419035902006) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 14027399313) (lf 630578715964833800) (lf 14027399313) (lf 14027399313)) (node (lf 1153054011731804368) (lf 115454224187412) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 14429905055) (lf 7527046280379342618640) (lf 14429905055) (lf 14429905055)) (node (lf 12685107381) (lf 9372081028500401651824) (lf 12685107381) (lf 12685107381)) (node (lf 9076798002144061571270) (lf 134149546344456) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69827377979483) (lf 9076689881661633511450) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 270361) (lf 6862972514117985091624) (lf 270361) (lf 270361)) (node (lf 1630279) (lf 1318932) (lf 1630279) (lf 1630279)) (node (lf 14832853205) (lf 8560036924712169029644) (lf 14832853205) (lf 14832853205)) (node (lf 3514795) (lf 115459861659686) (lf 3514795) (lf 3514795))) (node (node (lf 1342130966965370923) (lf 8855337969871575646252) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 114912724082885) (lf 141301337702442) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023623) (lf 9002749776382260445198) (lf 2023623) (lf 2023623)) (node (lf 3359035) (lf 1126030756914511914) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 9463472261) (lf 3522875) (lf 115461874925636) (lf 9463472261)) (node (lf 24741897609229) (lf 9371864818334892130348) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724033677) (lf 141304022384682) (lf 114912724033677) (lf 114912724033677)) (node (lf 66528037642313) (lf 8560036925811680657422) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1171471) (lf 3228009) (lf 1171471) (lf 1171471)) (node (lf 134702859460773) (lf 9150485882748046737466) (lf 134702859460773) (lf 134702859460773)) (node (lf 5839167571) (lf 7231754255613330292744) (lf 5839167571) (lf 5839167571)) (node (lf 7852679251) (lf 13556596756) (lf 7852679251) (lf 7852679251))) (node (node (lf 14362787998) (lf 9150359758868735950864) (lf 14362787998) (lf 14362787998)) (node (lf 12685058205) (lf 1157503178686709768) (lf 12685058205) (lf 12685058205)) (node (lf 5973401625) (lf 8560172030501967134728) (lf 5973401625) (lf 5973401625)) (node (lf 68727731871803) (lf 8781695098869074690074) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1319057) (lf 8855220874082240544808) (lf 1319057) (lf 1319057)) (node (lf 179226167279687) (lf 141301337702420) (lf 179226167279687) (lf 179226167279687)) (node (lf 16980353237) (lf 9395585036) (lf 16980353237) (lf 16980353237)) (node (lf 3293449) (lf 137450094542886) (lf 3293449) (lf 3293449)))) (node (node (node (lf 110510650499205) (lf 3211591) (lf 134153975529546) (lf 110510650499205)) (node (lf 26941189349415) (lf 9150404811357684154414) (lf 26941189349415) (lf 26941189349415)) (node (lf 61029271330887) (lf 17248927854) (lf 61029271330887) (lf 61029271330887)) (node (lf 876619) (lf 134149948997646) (lf 876619) (lf 876619))) (node (node (lf 113811198697611) (lf 3482023) (lf 113811198697611) (lf 113811198697611)) (node (lf 8120639543) (lf 9372080998813587701818) (lf 8120639543) (lf 8120639543)) (node (lf 51132995625029) (lf 9002650693891923230728) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905641074869) (lf 1071984262045827092) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 50031738724379) (lf 9372026936926361485336) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325179) (lf 76974471151628) (lf 17114325179) (lf 17114325179)) (node (lf 16711884953) (lf 6124958620587021942796) (lf 16711884953) (lf 16711884953)) (node (lf 138555311210682) (lf 1044925280483098660) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 161631833489447) (lf 7896134297435675148328) (lf 161631833489447) (lf 161631833489447)) (node (lf 99135164195684672269221896) (lf 1157559254988521498) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 14967070935) (lf 137448349712396) (lf 14967070935) (lf 14967070935)) (node (lf 3408153) (lf 9076707902657212792870) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10403045515) (lf 3539277) (lf 137455329034356) (lf 10403045515)) (node (lf 1071961176731410598) (lf 8855364992568851546158) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 131405532684431) (lf 1157536168196784198) (lf 131405532684431) (lf 131405532684431)) (node (lf 1639378441600843852) (lf 8781695092272004923406) (lf 1639378441600843852) (lf 1639378441600843852))) (node (node (lf 82209907429036952849072136) (lf 3219847) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16711622825) (lf 8855365009061525962828) (lf 16711622825) (lf 16711622825)) (node (lf 9003002018649834406084) (lf 7305649318299359805448) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13798732086666477846614) (lf 9076545766473557393434) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 33537051025421) (lf 6862999529118679597084) (lf 33537051025421) (lf 33537051025421)) (node (lf 2105535) (lf 1157559254048997388) (lf 2105535) (lf 2105535)) (node (lf 138003542139083) (lf 1071933684510261260) (lf 138003542139083) (lf 138003542139083)) (node (lf 69826975227967) (lf 8560172045895129923620) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 57727649128485) (lf 8043564137036567134252) (lf 57727649128485) (lf 57727649128485)) (node (lf 7969930299079227113608) (lf 1157552658589745188) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 729169) (lf 9076870017950147264524) (lf 729169) (lf 729169)) (node (lf 3522847) (lf 15570108458) (lf 3522847) (lf 3522847)))) (node (node (node (lf 112711552835723) (lf 3318163) (lf 8781596043866528170054) (lf 112711552835723)) (node (lf 11879702673) (lf 9371864822732938641460) (lf 11879702673) (lf 11879702673)) (node (lf 7583965257) (lf 1157560358258262098) (lf 7583965257) (lf 7583965257)) (node (lf 140203907735727) (lf 91262283989012) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1946361877) (lf 3539327) (lf 1946361877) (lf 1946361877)) (node (lf 137451705688218) (lf 9372026969911710318676) (lf 137451705688218) (lf 137451705688218)) (node (lf 14564384979) (lf 1044909887320309768) (lf 14564384979) (lf 14564384979)) (node (lf 136905775554793) (lf 134150754304026) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 86441664369572614550798350) (lf 8043591150937750011934) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 178126521434181) (lf 1157536164438687758) (lf 178126521434181) (lf 178126521434181)) (node (lf 9224371956382669815962) (lf 7305649320498383061004) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105597) (lf 11140415526) (lf 2105597) (lf 2105597))) (node (node (lf 128105521160357) (lf 9371765739143089799212) (lf 128105521160357) (lf 128105521160357)) (node (lf 119860593516682) (lf 1071947979437228070) (lf 119860593516682) (lf 119860593516682)) (node (lf 1712289) (lf 9002704740385986658318) (lf 1712289) (lf 1712289)) (node (lf 3195179) (lf 1071967769371164714) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 13221601413) (lf 3440961) (lf 135253084520516) (lf 13221601413)) (node (lf 3020251149) (lf 9150539918246993887276) (lf 3020251149) (lf 3020251149)) (node (lf 936861435992506508) (lf 13288874054) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1621361844068098120) (lf 882783596853936142) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 43433863667727) (lf 3244397) (lf 43433863667727) (lf 43433863667727)) (node (lf 134153036538020) (lf 8043708259921224646714) (lf 134153036538020) (lf 134153036538020)) (node (lf 63228026216531) (lf 8781280757807751200776) (lf 63228026216531) (lf 63228026216531)) (node (lf 2007157) (lf 16375513108) (lf 2007157) (lf 2007157))) (node (node (lf 10330573028833030774792) (lf 8855220860888101011472) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 16980091037) (lf 1157516372826439688) (lf 16980091037) (lf 16980091037)) (node (lf 8120901705) (lf 7748524298456525225992) (lf 8120901705) (lf 8120901705)) (node (lf 69827243630651) (lf 747687700915863588) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 160532187643941) (lf 8855256902879259574312) (lf 160532187643941) (lf 160532187643941)) (node (lf 14430052551) (lf 141303753916436) (lf 14430052551) (lf 14430052551)) (node (lf 16980353181) (lf 945832893065019404) (lf 16980353181) (lf 16980353181)) (node (lf 3293453) (lf 8781532975879558823974) (lf 3293453) (lf 3293453)))) (node (node (node (lf 92919001391241) (lf 3375433) (lf 130855977467986) (lf 92919001391241)) (node (lf 25841409253391) (lf 8855274920576303972398) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644900102929432590) (lf 17249026170) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449960491) (lf 7748515294555805351950) (lf 7449960491) (lf 7449960491))) (node (node (lf 927837190414786698) (lf 3277173) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 3825541145) (lf 9371864833728054919240) (lf 3825541145) (lf 3825541145)) (node (lf 64327672045637) (lf 1071931485487005704) (lf 64327672045637) (lf 64327672045637)) (node (lf 1135043461982617780) (lf 90170288537626) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 6107389979) (lf 6862900449926877265948) (lf 6107389979) (lf 6107389979)) (node (lf 12819226783) (lf 738678858970333196) (lf 12819226783) (lf 12819226783)) (node (lf 52232909905995) (lf 7748272099076415275020) (lf 52232909905995) (lf 52232909905995)) (node (lf 8389566525) (lf 1125990074983727140) (lf 8389566525) (lf 8389566525))) (node (node (lf 12282306727) (lf 9150548923247225389096) (lf 12282306727) (lf 12282306727)) (node (lf 119310502125765) (lf 1157516374705487908) (lf 119310502125765) (lf 119310502125765)) (node (lf 14967038159) (lf 8781532961585907662860) (lf 14967038159) (lf 14967038159)) (node (lf 3522841) (lf 9002956955159259398182) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1155085) (lf 3424597) (lf 8781541999571487998020) (lf 1155085)) (node (lf 1071961176664227982) (lf 8855401021365870575662) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8781587041621250719886) (lf 1157560357452955718) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1957999) (lf 10334978068) (lf 1957999) (lf 1957999))) (node (node (lf 114908697059469) (lf 3342715) (lf 114908697059469) (lf 114908697059469)) (node (lf 67624059232299) (lf 9372062994310682837068) (lf 67624059232299) (lf 67624059232299)) (node (lf 1098999269854716100) (lf 747672307753074696) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 140204310192311) (lf 945840589646413850) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 85837127663781805736230924) (lf 9371864809538799108124) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 2105533) (lf 693632416597884942) (lf 2105533) (lf 2105533)) (node (lf 122610245066907) (lf 6125012663782550487052) (lf 122610245066907) (lf 122610245066907)) (node (lf 140204578889967) (lf 8560181053094384680996) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 89462576903014139050622984) (lf 6715425585324827770924) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 50033081294923) (lf 1157560355171254308) (lf 50033081294923) (lf 50033081294923)) (node (lf 1827033) (lf 882783596853755918) (lf 1827033) (lf 1827033)) (node (lf 3309861) (lf 16778215466) (lf 3309861) (lf 3309861)))) (node (node (node (lf 112710479126669) (lf 3473761) (lf 9003083075740035301450) (lf 112710479126669)) (node (lf 11879653521) (lf 9372080995515052818484) (lf 11879653521) (lf 11879653521)) (node (lf 14027448521) (lf 1157560359734657128) (lf 14027448521) (lf 14027448521)) (node (lf 140203773255855) (lf 1044926379994693652) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 29139004497941) (lf 9371648630159615164432) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094124061) (lf 9372081014206750490710) (lf 4094124061) (lf 4094124061)) (node (lf 135804653068499) (lf 1125974681820938248) (lf 135804653068499) (lf 135804653068499)) (node (lf 136905641107641) (lf 7748515301152875118618) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 122606218076303) (lf 8855364983772758523934) (lf 122606218076303) (lf 122606218076303)) (node (lf 117111478853765) (lf 1157555955648282638) (lf 117111478853765) (lf 117111478853765)) (node (lf 8389369947) (lf 8781388846397831544844) (lf 8389369947) (lf 8389369947)) (node (lf 3219847) (lf 1044926379994726438) (lf 3219847) (lf 3219847))) (node (node (lf 8560081976655523119240) (lf 8043618180232095678508) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 5167996997) (lf 344097) (lf 5167996997) (lf 5167996997)) (node (lf 1958121) (lf 738668407033200654) (lf 1958121) (lf 1958121)) (node (lf 3391789) (lf 1071972167417741354) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 22541666230281) (lf 3547567) (lf 127556637229126) (lf 22541666230281)) (node (lf 103915460010125) (lf 9371927868729675431980) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695823) (lf 17248632906) (lf 1695823) (lf 1695823)) (node (lf 16712081641) (lf 1107963581577904142) (lf 16712081641) (lf 16712081641))) (node (node (lf 87420906365067) (lf 3244399) (lf 87420906365067) (lf 87420906365067)) (node (lf 65425170161703) (lf 8855419042361449857082) (lf 65425170161703) (lf 65425170161703)) (node (lf 12470512453668972429395) (lf 6124958618387998687240) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 68727597867061) (lf 1107993268392067092) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14564139161) (lf 9371864802941729341456) (lf 14564139161) (lf 14564139161)) (node (lf 8523341883) (lf 1157533965012746248) (lf 8523341883) (lf 8523341883)) (node (lf 14564384969) (lf 9224281838754483224584) (lf 14564384969) (lf 14564384969)) (node (lf 114248139091603013227069530) (lf 7453232293481722200100) (lf 114248139091603013227069530) (lf 114248139091603013227069530))) (node (node (lf 99517413499013) (lf 9150422822457658785832) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453701) (lf 17248239642) (lf 44535120453701) (lf 44535120453701)) (node (lf 8523604059) (lf 107761535320076) (lf 8523604059) (lf 8523604059)) (node (lf 3293455) (lf 8560181054193896308774) (lf 3293455) (lf 3293455)))) (node (node (node (lf 756688309946753156) (lf 3539273) (lf 130857453863016) (lf 756688309946753156)) (node (lf 34637770711055) (lf 7600959373956556062766) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858267791) (lf 1157536168062566468) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584178253) (lf 8560181040999756775438) (lf 7584178253) (lf 7584178253))) (node (node (lf 9346855575561) (lf 3252619) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416639157) (lf 8855401035659521736776) (lf 12416639157) (lf 12416639157)) (node (lf 102762974726248130400518164) (lf 7305604282303086018568) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 66528440377431) (lf 747682203357724698) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 120409073868939) (lf 6641602571436743295004) (lf 120409073868939) (lf 120409073868939)) (node (lf 466993) (lf 9395511308) (lf 466993) (lf 466993)) (node (lf 67626072694859) (lf 747674506507747340) (lf 67626072694859) (lf 67626072694859)) (node (lf 139104664395965) (lf 115459727441956) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 26940786663461) (lf 9372026945722454507560) (lf 26940786663461) (lf 26940786663461)) (node (lf 119310502125705) (lf 11006910500) (lf 119310502125705) (lf 119310502125705)) (node (lf 14966972575) (lf 9002902897670079692812) (lf 14966972575) (lf 14966972575)) (node (lf 3473693) (lf 9224443984833743274022) (lf 3473693) (lf 3473693)))) (node (node (node (lf 42334217805837) (lf 3359063) (lf 9003056050843736145988) (lf 42334217805837)) (node (lf 7583703087) (lf 9371927869829187059758) (lf 7583703087) (lf 7583703087)) (node (lf 1712209) (lf 1157555959674814538) (lf 1712209) (lf 1712209)) (node (lf 69826572574767) (lf 1107970178647539732) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7674566190327676371080) (lf 3506557) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11585104751533025091610) (lf 9371909873022863589454) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 65427317907539) (lf 7453232278088559411208) (lf 65427317907539) (lf 65427317907539)) (node (lf 66528440393833) (lf 1107970178647670810) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 990895282853224602) (lf 6641602572536254922782) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1450145) (lf 1157516373229092878) (lf 1450145) (lf 1450145)) (node (lf 120410684874907) (lf 7305604284502109274124) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445881521099197104318) (lf 8781559996377811468324) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 97318121824421) (lf 7600869300864496861228) (lf 97318121824421) (lf 97318121824421)) (node (lf 120410416455883) (lf 11141390374) (lf 120410416455883) (lf 120410416455883)) (node (lf 1810649) (lf 1071934784021889038) (lf 1810649) (lf 1810649)) (node (lf 3227943) (lf 1071964470836232234) (lf 3227943) (lf 3227943)))) (node (node (node (lf 112711552835717) (lf 3162467) (lf 9076843034835289964626) (lf 112711552835717)) (node (lf 1482805) (lf 9371864823832450269238) (lf 1482805) (lf 1482805)) (node (lf 16174948557) (lf 1157560360539963508) (lf 16174948557) (lf 16174948557)) (node (lf 7584211025) (lf 1125991174495322132) (lf 7584211025) (lf 7584211025))) (node (node (lf 12282224793) (lf 6641602564839673528336) (lf 12282224793) (lf 12282224793)) (node (lf 4094009373) (lf 9372081016405773746266) (lf 4094009373) (lf 4094009373)) (node (lf 16577650899) (lf 115457848393736) (lf 16577650899) (lf 16577650899)) (node (lf 2056315) (lf 8560181047596826542106) (lf 2056315) (lf 2056315))) (node (node (lf 8191210140627843104910) (lf 9372080983420424912926) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 112163609419908) (lf 1157562552718147598) (lf 112163609419908) (lf 112163609419908)) (node (lf 8389369933) (lf 7231871351402665394188) (lf 8389369933) (lf 8389369933)) (node (lf 3416479) (lf 107763280150566) (lf 3416479) (lf 3416479))) (node (node (lf 32438747504683) (lf 7527172396562072010796) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436448781) (lf 141300398063658) (lf 5436448781) (lf 5436448781)) (node (lf 2023663) (lf 7748371179367729233934) (lf 2023663) (lf 2023663)) (node (lf 3424565) (lf 1126027458379579434) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1188989886728896521) (lf 3260741) (lf 137452242026566) (lf 1188989886728896521)) (node (lf 103365905588364) (lf 6863008546213539004462) (lf 103365905588364) (lf 103365905588364)) (node (lf 61028197556295) (lf 15570313320) (lf 61028197556295) (lf 61028197556295)) (node (lf 136905372803241) (lf 111060204470286) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 113810124972175) (lf 3375473) (lf 113810124972175) (lf 113810124972175)) (node (lf 16577388711) (lf 9298239979323086733370) (lf 16577388711) (lf 16577388711)) (node (lf 14631469267) (lf 7305550239107557474312) (lf 14631469267) (lf 14631469267)) (node (lf 13724936103172250681396) (lf 1071967769371164692) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 32437673631771) (lf 7822194189957278826520) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341855) (lf 1098953083653988360) (lf 8523341855) (lf 8523341855)) (node (lf 16711885013) (lf 9003083039456151584776) (lf 16711885013) (lf 16711885013)) (node (lf 140204713140443) (lf 11006197796) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 98967590576260) (lf 7896107275837910876200) (lf 98967590576260) (lf 98967590576260)) (node (lf 57730333745223) (lf 1157536165243994138) (lf 57730333745223) (lf 57730333745223)) (node (lf 6376054815) (lf 127552744914956) (lf 6376054815) (lf 6376054815)) (node (lf 3457297) (lf 9224263840848648126502) (lf 3457297) (lf 3457297)))) (node (node (node (lf 900812294652559497) (lf 3293515) (lf 134156391448686) (lf 900812294652559497)) (node (lf 105015105872015) (lf 8855355985369596788782) (lf 105015105872015) (lf 105015105872015)) (node (lf 131406606491851) (lf 1157552660737228868) (lf 131406606491851) (lf 131406606491851)) (node (lf 8389533773) (lf 9224281842053018107918) (lf 8389533773) (lf 8389533773))) (node (node (lf 26939175837705) (lf 3449251) (lf 26939175837705) (lf 26939175837705)) (node (lf 12416622761) (lf 9372026963314640552008) (lf 12416622761) (lf 12416622761)) (node (lf 134705007206611) (lf 9076491713382424199176) (lf 134705007206611) (lf 134705007206611)) (node (lf 69826975260759) (lf 7748380193164053757978) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 981886983818403978) (lf 7600842270470639566876) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1564861) (lf 1157536164304470028) (lf 1564861) (lf 1564861)) (node (lf 104576584825608357357895706) (lf 891789696731086860) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153060609204125884) (lf 135250937036836) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 26940786663433) (lf 6641611587432091074604) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107668906181) (lf 891802890870751265) (lf 128107668906181) (lf 128107668906181)) (node (lf 1056863) (lf 8781695091172493295628) (lf 1056863) (lf 1056863)) (node (lf 3408159) (lf 13153894442) (lf 3408159) (lf 3408159)))) (node (node (node (lf 95117487743115) (lf 3391835) (lf 9076897070334237114436) (lf 95117487743115)) (node (lf 7583703081) (lf 9372062977818008420398) (lf 7583703081) (lf 7583703081)) (node (lf 5436465169) (lf 1157552661676752978) (lf 5436465169) (lf 5436465169)) (node (lf 13503584177088541573166) (lf 891802890870751252) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 221205) (lf 3408255) (lf 221205) (lf 221205)) (node (lf 137451705696443) (lf 9298239990318203011150) (lf 137451705696443) (lf 137451705696443)) (node (lf 12618104422856315822162) (lf 9076545756577952743432) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 113643749955258445950943288) (lf 111061009776666) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 52228882915343) (lf 7379481342685233922078) (lf 52228882915343) (lf 52228882915343)) (node (lf 1613893) (lf 9530515470) (lf 1613893) (lf 1613893)) (node (lf 8191345281055680184474) (lf 9076491715581447454732) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056893) (lf 8781596025174830497828) (lf 1056893) (lf 1056893))) (node (node (lf 101716168335497) (lf 8855247897879028072492) (lf 101716168335497) (lf 101716168335497)) (node (lf 119860593524939) (lf 945847192018108454) (lf 119860593524939) (lf 119860593524939)) (node (lf 1777873) (lf 7231817309306648477710) (lf 1777873) (lf 1777873)) (node (lf 3457321) (lf 1044943972181000234) (lf 3457321) (lf 3457321)))) (node (node (node (lf 7527046280383705464964) (lf 3309923) (lf 9003083092232709718120) (lf 7527046280383705464964)) (node (lf 11363716799950966136868) (lf 9372062982216054931510) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16174948497) (lf 5682227753418909384712) (lf 16174948497) (lf 16174948497)) (node (lf 1153054011731607728) (lf 130849266024468) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 12215107736) (lf 7600833256674315042832) (lf 12215107736) (lf 12215107736)) (node (lf 12685107373) (lf 9372081032898448162936) (lf 12685107373) (lf 12685107373)) (node (lf 1777753) (lf 135249057988616) (lf 1777753) (lf 1777753)) (node (lf 69827377979451) (lf 9224263834251578359834) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 270353) (lf 7379481348182792060968) (lf 270353) (lf 270353)) (node (lf 47834058006599) (lf 1056788) (lf 47834058006599) (lf 47834058006599)) (node (lf 14832853197) (lf 8781397853597086302220) (lf 14832853197) (lf 14832853197)) (node (lf 3547567) (lf 127554489745446) (lf 3547567) (lf 3547567))) (node (node (lf 1417261) (lf 9150485875051465343020) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 141302814277674) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023591) (lf 91268994875406) (lf 2023591) (lf 2023591)) (node (lf 3391803) (lf 1108019656671526954) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 11074084997) (lf 3350935) (lf 127556503011396) (lf 11074084997)) (node (lf 3020251173) (lf 8043708252224643252268) (lf 3020251173) (lf 3020251173)) (node (lf 121509793800333) (lf 13153894433) (lf 121509793800333) (lf 121509793800333)) (node (lf 66528037642281) (lf 8781397854696597929998) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 25840603766799) (lf 3309929) (lf 25840603766799) (lf 25840603766799)) (node (lf 103366442524836) (lf 9298059835337991585850) (lf 103366442524836) (lf 103366442524836)) (node (lf 63228026200147) (lf 7305541231908302716936) (lf 63228026200147) (lf 63228026200147)) (node (lf 8255365235) (lf 14093533204) (lf 8255365235) (lf 8255365235))) (node (node (lf 1253401) (lf 9371720687753653223440) (lf 1253401) (lf 1253401)) (node (lf 16980091061) (lf 74775447896072) (lf 16980091061) (lf 16980091061)) (node (lf 5973385289) (lf 8781532959386884407304) (lf 5973385289) (lf 5973385289)) (node (lf 69827243696219) (lf 9076870025646728658970) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 1351717) (lf 9150368779262130241576) (lf 1351717) (lf 1351717)) (node (lf 179226167328839) (lf 141302814277652) (lf 179226167328839) (lf 179226167328839)) (node (lf 14832803997) (lf 882782497342308364) (lf 14832803997) (lf 14832803997)) (node (lf 3326217) (lf 7305793449980110340134) (lf 3326217) (lf 3326217)))) (node (node (node (lf 92919001325701) (lf 3227975) (lf 135253487173706) (lf 92919001325701)) (node (lf 61026184060971) (lf 7527109347266800336942) (lf 61026184060971) (lf 61026184060971)) (node (lf 52232104501263) (lf 17248977012) (lf 52232104501263) (lf 52232104501263)) (node (lf 876587) (lf 135249460641806) (lf 876587) (lf 876587))) (node (node (lf 113811198828687) (lf 3506545) (lf 113811198828687) (lf 113811198828687)) (node (lf 3825639465) (lf 7600977402648716738632) (lf 3825639465) (lf 3825639465)) (node (lf 64327135158341) (lf 693629111150739464) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664330421) (lf 1099009158747635732) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 3959676955) (lf 9372080980121890029592) (lf 3959676955) (lf 3959676955)) (node (lf 12819292335) (lf 141296639574028) (lf 12819292335) (lf 12819292335)) (node (lf 9150562459341049888920) (lf 639588115719241740) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 139654822838458) (lf 1071946878649974820) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 161631833538599) (lf 8855364989270316662824) (lf 161631833538599) (lf 161631833538599)) (node (lf 99135754527527676485877768) (lf 1157560354500165658) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 14967070927) (lf 7305793435686459179020) (lf 14967070927) (lf 14967070927)) (node (lf 3424537) (lf 9224281855247157641254) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13624270987) (lf 3457359) (lf 137455463252086) (lf 13624270987)) (node (lf 1071953480082833550) (lf 9150512897748741242926) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 131406606491791) (lf 1157552660871446598) (lf 131406606491791) (lf 131406606491791)) (node (lf 1639378441600843820) (lf 9003083042754686468110) (lf 1639378441600843820) (lf 1639378441600843820))) (node (node (lf 82209907429036952849055752) (lf 3244411) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16711622809) (lf 9298086866831360507980) (lf 16711622809) (lf 16711622809)) (node (lf 990910679573217476) (lf 7453223270889304653832) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 13798705064518622036022) (lf 9224119719063502241818) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 85835946946058649289785356) (lf 8043591149838238384156) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1548473) (lf 1157562552583929868) (lf 1548473) (lf 1548473)) (node (lf 121510733373595) (lf 1098955282677137420) (lf 121510733373595) (lf 121510733373595)) (node (lf 115457138711704186634616894) (lf 8781532974780047196196) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 31338833158153) (lf 8855220876281263800364) (lf 31338833158153) (lf 31338833158153)) (node (lf 8560262142083443769480) (lf 1071946882073083940) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 729121) (lf 693632409685622798) (lf 729121) (lf 729121)) (node (lf 3178789) (lf 15972810794) (lf 3178789) (lf 3178789)))) (node (node (node (lf 86321394720901) (lf 3375457) (lf 8781695123058330501190) (lf 86321394720901)) (node (lf 11879686313) (lf 8855364995867386429492) (lf 11879686313) (lf 11879686313)) (node (lf 5436416017) (lf 1157562557281550418) (lf 5436416017) (lf 5436416017)) (node (lf 17114718415) (lf 11140382740) (lf 17114718415) (lf 17114718415))) (node (node (lf 3557007381) (lf 5829873768000938803216) (lf 3557007381) (lf 3557007381)) (node (lf 1548349) (lf 9372081013107238862932) (lf 1548349) (lf 1548349)) (node (lf 14564384967) (lf 1071931485487185928) (lf 14564384967) (lf 14564384967)) (node (lf 136905775554777) (lf 135250265948186) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10551960982613844549646) (lf 9371765731446508404766) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 178126521466949) (lf 945833992576573454) (lf 178126521466949) (lf 178126521466949)) (node (lf 1810525) (lf 7453223273088327909388) (lf 1810525) (lf 1810525)) (node (lf 2105593) (lf 882796790993469478) (lf 2105593) (lf 2105593))) (node (node (lf 128104447385737) (lf 7379535393577343860780) (lf 128104447385737) (lf 128104447385737)) (node (lf 1679437) (lf 1157555957258895398) (lf 1679437) (lf 1679437)) (node (lf 9445732885817342951584) (lf 9076491716680959082510) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3244331) (lf 1098989367538040874) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 13221798021) (lf 3473729) (lf 137452107808836) (lf 13221798021)) (node (lf 3020201997) (lf 9298113870836938735660) (lf 3020201997) (lf 3020201997)) (node (lf 990906280989769868) (lf 13556596769) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1621361844068098088) (lf 891790796242894862) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 1215997190170869775) (lf 3309933) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 1098981675520925860) (lf 8855364999165921312826) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 6107619411) (lf 9002641686692668473352) (lf 6107619411) (lf 6107619411)) (node (lf 66528306159669) (lf 16509747220) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 84628054252200188107194376) (lf 9371765723749927010320) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4228341815) (lf 10805641224) (lf 4228341815) (lf 4228341815)) (node (lf 5973286937) (lf 8781541966586139164680) (lf 5973286937) (lf 5973286937)) (node (lf 69827243499579) (lf 91270471270436) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 160532187676709) (lf 9150404808059149271080) (lf 160532187676709) (lf 160532187676709)) (node (lf 14430101703) (lf 1157516374034399258) (lf 14430101703) (lf 14430101703)) (node (lf 1826911) (lf 1098955282677317644) (lf 1826911) (lf 1826911)) (node (lf 3326221) (lf 9002893904764476096550) (lf 3326221) (lf 3326221)))) (node (node (node (lf 110511187435657) (lf 3424585) (lf 134154512400466) (lf 110511187435657)) (node (lf 61026049810471) (lf 9150422825756193669166) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912858300615) (lf 891820483057057825) (lf 114912858300615) (lf 114912858300615)) (node (lf 8255266891) (lf 8560172033800502018062) (lf 8255266891) (lf 8255266891))) (node (node (lf 927837191354318991) (lf 3309941) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8120639529) (lf 8855365006862502707272) (lf 8120639529) (lf 8120639529)) (node (lf 64327135043605) (lf 6125012661583527231496) (lf 64327135043605) (lf 64327135043605)) (node (lf 136355885252788) (lf 7305649328194964455450) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 102815008776331) (lf 7600770212876601507868) (lf 102815008776331) (lf 102815008776331)) (node (lf 17114325151) (lf 1157515273583230988) (lf 17114325151) (lf 17114325151)) (node (lf 67626341195859) (lf 8559928838321111941132) (lf 67626341195859) (lf 67626341195859)) (node (lf 114852675792889672658288700) (lf 107763145932836) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12282355879) (lf 9150566937645734903848) (lf 12282355879) (lf 12282355879)) (node (lf 128106595147973) (lf 141298250367012) (lf 128106595147973) (lf 128106595147973)) (node (lf 17114587351) (lf 7748524300655548481548) (lf 17114587351) (lf 17114587351)) (node (lf 3375389) (lf 8781695105466144456742) (lf 3375389) (lf 3375389)))) (node (node (node (lf 24740957921293) (lf 3473749) (lf 8560235113882099269700) (lf 24740957921293)) (node (lf 3288719405) (lf 9150548926545760272430) (lf 3288719405) (lf 3288719405)) (node (lf 8781650092566125297806) (lf 1157562556476244038) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826572574827) (lf 882790193923571732) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 97316511015049) (lf 3391869) (lf 97316511015049) (lf 97316511015049)) (node (lf 34638576050203) (lf 9372081008709192351820) (lf 34638576050203) (lf 34638576050203)) (node (lf 1761367) (lf 91268592222216) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 1044919782924959770) (lf 16577650871) (lf 16577650871))) (node (node (lf 103914386186381) (lf 9372026939125384740892) (lf 103914386186381) (lf 103914386186381)) (node (lf 1515697) (lf 1157509776159227918) (lf 1515697) (lf 1515697)) (node (lf 138003676356811) (lf 693631311247785996) (lf 138003676356811) (lf 138003676356811)) (node (lf 140204578824415) (lf 8781541981979301953572) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 89464347790445215167578120) (lf 6862999537914772619308) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 1486246156383649867) (lf 91270269976614) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1827025) (lf 891790796242714638) (lf 1827025) (lf 1827025)) (node (lf 3326245) (lf 891820483057057834) (lf 3326245) (lf 3326245)))) (node (node (node (lf 112711552868493) (lf 3490145) (lf 9076870052035007725642) (lf 112711552868493)) (node (lf 16174686377) (lf 8855337975369133785142) (lf 16174686377) (lf 16174686377)) (node (lf 16174948559) (lf 1157562558757945448) (lf 16174948559) (lf 16174948559)) (node (lf 1144046262788145326) (lf 1071947978161569812) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 46731190542357) (lf 6346391609265000529936) (lf 46731190542357) (lf 46731190542357)) (node (lf 8389107771) (lf 9150666044325327929434) (lf 8389107771) (lf 8389107771)) (node (lf 14967038163) (lf 107761266884616) (lf 14967038163) (lf 14967038163)) (node (lf 9445854497302812229816) (lf 8560172040397571784730) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12819095695) (lf 9371873817837565493278) (lf 12819095695) (lf 12819095695)) (node (lf 117111747289221) (lf 1098956382188871694) (lf 117111747289221) (lf 117111747289221)) (node (lf 6241869853) (lf 9002749775282748817420) (lf 6241869853) (lf 6241869853)) (node (lf 3252619) (lf 1071947978161602598) (lf 3252619) (lf 3252619))) (node (node (lf 8560118005452542083208) (lf 8855274919476792344620) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 42336231399437) (lf 1318954) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023657) (lf 90169483231246) (lf 2023657) (lf 2023657)) (node (lf 3359023) (lf 1126015363751493674) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 40133852274697) (lf 3178821) (lf 130855172161606) (lf 40133852274697)) (node (lf 846773498580074636) (lf 9372026947921477763116) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 44535523139655) (lf 14094180434) (lf 44535523139655) (lf 44535523139655)) (node (lf 16712016073) (lf 1125977980355821582) (lf 16712016073) (lf 16712016073))) (node (node (lf 96216999387275) (lf 3285391) (lf 96216999387275) (lf 96216999387275)) (node (lf 1396180759832092710) (lf 9298140900131284402234) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 120410953392339) (lf 639585916695986184) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528305913909) (lf 1071965570347876372) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 972878685320454280) (lf 9372026932528314974224) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4228309039) (lf 1157536164036034568) (lf 4228309039) (lf 4228309039)) (node (lf 16711885015) (lf 8560235080896750436360) (lf 16711885015) (lf 16711885015)) (node (lf 114248139091603013227069498) (lf 8781397866791225835556) (lf 114248139091603013227069498) (lf 114248139091603013227069498))) (node (node (lf 98967590600869) (lf 9297996775047603634216) (lf 98967590600869) (lf 98967590600869)) (node (lf 48933166964805) (lf 882790198017556506) (lf 48933166964805) (lf 48933166964805)) (node (lf 6376087583) (lf 108861046964236) (lf 6376087583) (lf 6376087583)) (node (lf 3326223) (lf 8781541983078813581350) (lf 3326223) (lf 3326223)))) (node (node (node (lf 900803498022609028) (lf 3162443) (lf 134155988795496) (lf 900803498022609028)) (node (lf 61026049777679) (lf 8855337970971087274030) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405666967695) (lf 945863679390810145) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389484621) (lf 8781541969884674048014) (lf 8389484621) (lf 8389484621))) (node (node (lf 26939175854093) (lf 3375481) (lf 26939175854093) (lf 26939175854093)) (node (lf 12416639145) (lf 9150548940839411433544) (lf 12416639145) (lf 12416639145)) (node (lf 119311307530437) (lf 8559982879317617229832) (lf 119311307530437) (lf 119311307530437)) (node (lf 69827109511255) (lf 91269800181786) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 837756402579759242) (lf 6862963500321660567580) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1056825) (lf 10805673996) (lf 1056825) (lf 1056825)) (node (lf 50033349713947) (lf 76968632680460) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153060609606975708) (lf 127554355527716) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 31338833174565) (lf 9298275998224501112872) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595147913) (lf 17248321572) (lf 128106595147913) (lf 128106595147913)) (node (lf 17114587295) (lf 8560235083095773691916) (lf 17114587295) (lf 17114587295)) (node (lf 3490077) (lf 9076897053841562697766) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1206988891270283277) (lf 3424599) (lf 9076843027138708570180) (lf 1206988891270283277)) (node (lf 3288703017) (lf 9150666020136072118318) (lf 3288703017) (lf 3288703017)) (node (lf 5436465229) (lf 1157559258209747018) (lf 5436465229) (lf 5436465229)) (node (lf 62129856700463) (lf 747687700647411732) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7674638256168252850316) (lf 3539325) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 138001394393243) (lf 9298140911126400680014) (lf 138001394393243) (lf 138001394393243)) (node (lf 65426781003847) (lf 7748380183268449107976) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528440295513) (lf 1125984577425588250) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 8117414157133615939724) (lf 6862963501421172195358) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 2105521) (lf 141296773971982) (lf 2105521) (lf 2105521)) (node (lf 138003407855771) (lf 8559982881516640485388) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445881518900173848766) (lf 9076707901557701165092) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 101716168335525) (lf 7822230229749414133804) (lf 101716168335525) (lf 101716168335525)) (node (lf 113813212455051) (lf 17248337958) (lf 113813212455051) (lf 113813212455051)) (node (lf 1810641) (lf 1107963581577723918) (lf 1810641) (lf 1810641)) (node (lf 3309863) (lf 1098986069003108394) (lf 3309863) (lf 3309863)))) (node (node (node (lf 112711552966797) (lf 3195235) (lf 9224416987425234813010) (lf 112711552966797)) (node (lf 64325524299813) (lf 7896134305132256542774) (lf 64325524299813) (lf 64325524299813)) (node (lf 14027432081) (lf 1157562559563251828) (lf 14027432081) (lf 14027432081)) (node (lf 7584210993) (lf 344084) (lf 7584210993) (lf 7584210993))) (node (node (lf 14429708441) (lf 6862963493724590800912) (lf 14429708441) (lf 14429708441)) (node (lf 8389107757) (lf 9298276037806919712880) (lf 8389107757) (lf 8389107757)) (node (lf 14967038151) (lf 127552476479496) (lf 14967038151) (lf 14967038151)) (node (lf 69827377979507) (lf 8781541976481743814682) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 270367) (lf 6641602578033813061672) (lf 270367) (lf 270367)) (node (lf 116561655931012) (lf 84671052595220) (lf 116561655931012) (lf 116561655931012)) (node (lf 6241755165) (lf 7305658327697637818380) (lf 6241755165) (lf 6241755165)) (node (lf 3449251) (lf 108862791794726) (lf 3449251) (lf 3449251))) (node (node (lf 1342130966160048171) (lf 7896107278036934131756) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 5167947789) (lf 141300532297770) (lf 5167947789) (lf 5167947789)) (node (lf 1958087) (lf 8560027918612425900046) (lf 1958087) (lf 1958087)) (node (lf 3359031) (lf 1099009158747635754) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1188989886728962057) (lf 3293509) (lf 115462277578826) (lf 1188989886728962057)) (node (lf 103365704188044) (lf 7600878309163263246382) (lf 103365704188044) (lf 103365704188044)) (node (lf 43435743043599) (lf 17248878696) (lf 43435743043599) (lf 43435743043599)) (node (lf 1117024664621220008) (lf 115458251046926) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 113811198713999) (lf 3408241) (lf 113811198713999) (lf 113811198713999)) (node (lf 1107989974287311014) (lf 9372026955618059157562) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14631485651) (lf 7748272096877392019464) (lf 14631485651) (lf 14631485651)) (node (lf 13724918087124272185396) (lf 1071972167417741332) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 50029859676187) (lf 7600842268271616311320) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819325111) (lf 1157559253780561928) (lf 12819325111) (lf 12819325111)) (node (lf 14564368537) (lf 639588114242846732) (lf 14564368537) (lf 14564368537)) (node (lf 139654890217690) (lf 882795691481841700) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 1368103) (lf 8043681228427855724584) (lf 1368103) (lf 1368103)) (node (lf 57729259986953) (lf 1157540563290570778) (lf 57729259986953) (lf 57729259986953)) (node (lf 8523604047) (lf 130851279847436) (lf 8523604047) (lf 8523604047)) (node (lf 3490065) (lf 8560199068592405823526) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9597722763) (lf 3342667) (lf 135255903092846) (lf 9597722763)) (node (lf 131403384938639) (lf 9371864819434403758126) (lf 131403384938639) (lf 131403384938639)) (node (lf 122609439694991) (lf 1157559257807093828) (lf 122609439694991) (lf 122609439694991)) (node (lf 8389533741) (lf 8560235084195285319694) (lf 8389533741) (lf 8389533741))) (node (node (lf 44531361882121) (lf 3473785) (lf 44531361882121) (lf 44531361882121)) (node (lf 12416622745) (lf 9298276015816687157320) (lf 12416622745) (lf 12416622745)) (node (lf 134704470319301) (lf 738665108498317320) (lf 134704470319301) (lf 134704470319301)) (node (lf 69826975260727) (lf 8560036932408750424090) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 981886983952621706) (lf 8043564128240474112028) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1564857) (lf 1157552656979132428) (lf 1564857) (lf 1564857)) (node (lf 121510733439179) (lf 909804095509004300) (lf 121510733439179) (lf 121510733439179)) (node (lf 2089087) (lf 137449960325156) (lf 2089087) (lf 2089087))) (node (node (lf 31338833174537) (lf 6862972516317008347180) (lf 31338833174537) (lf 31338833174537)) (node (lf 119310502109321) (lf 891802894830452772) (lf 119310502109321) (lf 119310502109321)) (node (lf 761945) (lf 9003056020057410568204) (lf 761945) (lf 761945)) (node (lf 3440927) (lf 13288128554) (lf 3440927) (lf 3440927)))) (node (node (node (lf 112709673787531) (lf 3473755) (lf 9224471022924181962820) (lf 112709673787531)) (node (lf 7583703057) (lf 9372080992216517935150) (lf 7583703057) (lf 7583703057)) (node (lf 5436448841) (lf 1071972167417741345) (lf 5436448841) (lf 5436448841)) (node (lf 13503521126143666798638) (lf 909817289648668692) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 679957) (lf 3441023) (lf 679957) (lf 679957)) (node (lf 1126004373065261210) (lf 9372026966613175435342) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 12618104422856315822150) (lf 9127149576) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 113643749955258445950812216) (lf 115459056353306) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10551816850933027127310) (lf 7600842271570151194654) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 46734412161093) (lf 17248141326) (lf 46734412161093) (lf 46734412161093)) (node (lf 9224371956933029675162) (lf 6125057699778824273932) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056889) (lf 9003056033251550101540) (lf 1056889) (lf 1056889))) (node (node (lf 128104447402121) (lf 9150395803058917769260) (lf 128104447402121) (lf 128104447402121)) (node (lf 981897982156300426) (lf 1157540564095877158) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2105561) (lf 7305604285601620901902) (lf 2105561) (lf 2105561)) (node (lf 3506473) (lf 1071965570347876394) (lf 3506473) (lf 3506473)))) (node (node (node (lf 7527046286980976582794) (lf 3342691) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11363716799950966136852) (lf 9372080996614564446262) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1728595) (lf 6051162634893771505672) (lf 1728595) (lf 1728595)) (node (lf 1153054011328954544) (lf 137447141097492) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 14362591384) (lf 7895981161854204739600) (lf 14362591384) (lf 14362591384)) (node (lf 12685107357) (lf 141302814277665) (lf 12685107357) (lf 12685107357)) (node (lf 5973401685) (lf 137448081276936) (lf 5973401685) (lf 5973401685)) (node (lf 68727732068411) (lf 8560235090792355086362) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 1319071) (lf 7600842277067709333544) (lf 1319071) (lf 1319071)) (node (lf 1468220762757857351) (lf 2105364) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16980353243) (lf 9002758782482003574796) (lf 16980353243) (lf 16980353243)) (node (lf 3383707) (lf 130853024677926) (lf 3383707) (lf 3383707))) (node (node (lf 26941055131685) (lf 7600977387255553949740) (lf 26941055131685) (lf 26941055131685)) (node (lf 121509793849541) (lf 141303216980010) (lf 121509793849541) (lf 121509793849541)) (node (lf 1630375) (lf 7231871352502177021966) (lf 1630375) (lf 1630375)) (node (lf 3440955) (lf 1126035154961088554) (lf 3440955) (lf 3440955)))))))
set_option maxRecDepth 524288 in
private def p39057 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e9253dc779114529d608b892294e70d5c1a68a73032a00141104a7386ae0d340018a61032200e402e821c94c30d5c1a6821893cb1da43b38c6b1796079c30f4967962a2c4c1cc8b1892931b8c1d488bf10632294418492186ae0d4c487c1eb03e21dde003800280ef1df43f0406580ca298461340658ec61da453d876514fe1d9c53e896714e6181431e8a750c7e2794346850d0bbe0d641a991d3009a01bc03b8065121e25243bb82b11241474e3b1876914f61d9453f863f13ca47061ab834d043924864908703022d259e3b1876914f61d9453f8967238147463b387650d51473e89680d892cf1d8c3b48a7b0eca29fc2f185d90c7e27948e784090826010c03a80028eef1d943b18a7f05f215e43b48a7b08d2097c0be876714fa1d641ac86e3117222ec3ba87770f621e6c435814b0186172408c815d010a46144b351cf8eca1d8c53f836b0ed229ec31f89e506ae0d348e4821ca39b012400151cb818e1e6c3bb87a7021947260328002a38f0e148e2c365238742fc41151c18c7a29d28dfc7a50215233e46888ce94c31d943b1876714fa29fc1a9834d0d1a1a54530508da11a07e28dec367104246ee3e7818ea37344bc0d251b78f9a207e432881ea36b193412448d3917a234a8d9c77d0f5946c61b486a8971b2e3436a8b86a35f04943828ba8a35b1a5461351ab8bd6205c8d4c8c310e929861448a60a34f18ac8d2c6870bd52bbe627841d18e52b263b48767159218f457751a3808a04fa8d0c1690271467e0208002a1b70fbc86d519d8bc6177c0068005079123ee1f78205016a23ea8cdc1a3003a1f443c0c8c30f0146660338158a32f1d943b1871f0aae43da88dc7d922360e128cac0450005464e13c818e97132e2406f8c62a3231d8c2d985e6825f0c8c0978174a31f15bc2c8914ea31b099c0c881e8a3171d7c28185910b914626281875f054a0c5c35d918786761b848b2880ca29f453c0a65185868a17440ba51838b9245048b08866a303126c2ae517f8a3613228b5c46d0b4e45e48b585e707aa146c1bc467f8ed211e433f517d86d2160c205517b8ed219fa8bcc57b0afa0de28bbc80b0675422e2f5908b03ed45d6339865ea2d711b48b585e6a2e708541ad496b87aa103a4aec96b011602244ae496b92d6021c51a517183d217cc0f9516f832207ca8b6c7b705aa1dec401516b875a112a8b4c503229d459e3be8872a2cb1ddc45d514f8b921ec44688868828f453c0a3516391a2212a437c77b10de17228b0c8db11b1457e46887f2a2bb0cec3f988d11015456e29086f0a2b30d0419e821ca2af099c181819122ab2cbc596835aa2a7099c1818191042d45460a682810f661fd645e87f4a29f1edc19d877b102145365f98bef06b52f3e5e78bd106b5452e1e790d7a1ae07e23c8c791118a20e2465c865119543fe2f590ff034545260498793104d451e8418838a28b024c3ea8793916a1e4a3fdc8db0ff5450e1e683f88e971d6c2cf874aa2831d6c3a5513f91a21ec2407c7610cf20cec45188a5101d44f63ae87610c8d44ee45a88c6932b172442d88db10cd215646d885493271f8c445c8c311151dae3b5888b0c8926463b487650ec62b8c32a8adc8e2708bc11b8b568e1b1da43b2876314be296c31e8a3e8e07178c2ec80030012001420947018eca1d8c38087030e1a1c4c57a470b8ed21d9c4ca89910c0a264a380c7650ec61c2c54c870115491c2e38586f9152d445688a838290532194414509b90f21dbe3b7909aa27308b40fd5137a2260e0a89ac6bb2267182c1c2513183460634897d0ef0fa144b601f90f8a25718941e94ae98ed21d9c57447738ee61faa894c7eb06c61dcc41051278c6644961e990d703f5448e8638382a243069c88fc7730fb144763ec838722371dcc4155119918a1e425e6c4f302092c860d981c103762c845e69117800e0662887c41f221d445641488650fad444e1cc839f188244445904a798ed21d9c304860b14f12ba6304860b15d144460048002a21f189486fd0df0bd5443645a883a8f9f1dcc3e7510b85b61c82884c00d08020de2883c207031e441687787e2909321944245103845e07da880c5eb21ff1f4c4628876a1fb08dc0d350fb98e2107462650f9801a000a87bcb9521eb03745bf50f381e22e2a878c4bf0d5143be46187c6a1db1d9c3b28353069a0a1c35550b3a1662e8a3c4c8c30f1143ae31290e98ee20f42873d0891075439601f80aca1c717bc63850e18d86297286fc87d216f43541e949c98ed21d9485b89c8a1bb21e485150db87a243668608362a1af1fa486ac8651079434e5e081bb18a543461f683d08ee320f42f5877110f9433e06483c6a19b1074865c3d321930e1c863d09d107143161f690c387a20d9c860c837217f230c40b50bd807e032405650bb8366068a85cc291034d42de3b487650c82190c52c49c9939218f44e350b5883a197a859c0dd17111db63f2876d0fa6068a858c7690ec6294c52a865307a542be10783f3215b050c02d50ab840e2f22854c005214f00fc00150a587da0d9a851c6810bd542862f58387213f21dc84ec8c51049426e3f381f8a13317ac84581faa12f22d43f35095a10e07ea849c76f212321e42f5508f89e6127a846c5eb21171f9c844c8b510f1421e0d390858fca420e46287d2a10308bc31681faa0ff119412e86090cf1) (ReplayFast.packedGroup 6 0x1d943b1876915f60be40bc81cd0ece2be43ac85e306b20d5c155877f124a05842dd850315d603dc07c897300ca0c6419d8167010a035c48b80bb0ed21d8c19980b702ce03dc4b940bb8ec61da43b38af902c2143455e850315d616ec3d2877f124a0aac40587bd0eca2bec17c8179039a1d6407b80f912e6019418c833b02ce096c05d89b500662c0a0b0c7630ed21d9c57c87a50efe2494155876515f61a5413a88b90f3205e43ac85df06b20d4c3718aad01e6045c572801314ea000c0b08b8d122e478461380c6a3c307343b4876308c6119c8ee8abd06d247c2613c013039a1da43b18357069a0d1412d825904a626d450b8a5b00662af410b846723c203040428242971b00b401789a082c30d643b187690ece2be43d2877f124a2ab4155876515f61a543ac88b90dbe202c3de82f902f207342f18357028602e457580f701f225cc032831902be0cec04280b7171902e643487bd0eca1d8c3b48afb0af205e40e6876715f21d642f1835906ae1aec03280f512e616742e48161010a02e45c6c0d7122d2ab63b187670ed22be43b28afb0d2a09d448a8b8a94eb00a401389a08eff0aac0bc851101da042a0e6c7650ec61da457d876715f201343bf892502f6144415881cd14d647e42ec8359069a0554556919e849f2e345c541cda3ea17cc3b48763049e479c61389b514ea061c8fa819f0ec61d9c3b48af90efe2494158851102f647f448b801504b604340e687a9114a1f728fec5e306b20d5c8e751e7849e2ab43bf8353069a00d4143824f155a479a613c24f184e2ab43bf85e30bbe0d4c1a683c9006a0a1c8f3c05d033143c60bd91e6984f2ab43bf803b1599093e3b18769184e1dfc1a9834d050e061c0c88a17049e03f217bc7670eca43c2127c7650ec61da457d82f7155a309c4b991f50ece2be43bf8925056205ec0268759069a0d140d48a5b0636093c19d880b0eea1fb410881f5153e467c16d4c4b8676043440687a7917a1e9a556c7630ed21dfc4928353069a002c0068aad050e2452556c7650ec61da457d876715f2177c2ec8353069a2ab2613d1df0ed21d8c3b28afb0ece2be41a9834d0006002c1438a6b0d2a24546134b1f963e312a8fcc94f0af203b48798a7d0215477e1ac803f23bd47d68fa91f7a3c6000a8fac77f0bc6177c1ab83530016001400681e9159a46742f883c4955b13341478ae5155a29aa8f1c04121ed21463b4876306ae0d14042822d0486296a3bdc77b10a11dfe8f9804d0ed21d8c1ac834d068a000c01f80410086478c8c2894f12e647d48fc806501f22bac2ce91f70efd47ee1198be68eff1d943b1876915f60be42bc81790eb20d341a2814b0f5e1edc3bf877b0f7623540b1872f06261bd41708a9ea3f31d943b1876915f60be42bc81790eb217642e8831923f2052c3d787b70efe1dec3dd88d502c61cbc2cb86f50ac22bc28fcc7630ed20d341a291f68fef236c3fb51f7823a0b6c54f51f58ec61da43b28afb0ece2be41a9834d0d1a1a541448a6aa3e7177c1ac8353000a045a8f1c5d906b20d348f151f18ed21d8c2f185d906b20d5c1a6840b07b2011c02483d715e2035c0ab918515be245c4a789730112047c5a74c3f918221c43d54b1f963e0e6c61f51d9808e000a8ebc60923ad43ce17c814c92cf43cc4b38c33073e30f24d0c7690ec6268430291d893431da43b189a1157945be1ab835322dd268e30389a2a3df47ac433479d8f4e22f443547798ef21e728f6c77d10c547ae46d87ba91a7234c42651e98b92219c3bf87bb02c5479e0878a7d0299479646288b2a3c307640cd51df808246128a8c353068a17ec14f405d80ba000a879c967074243ca565c7690eca1d8c565915115f5476e0218002a3b3182c4da49a18c0e26828ebc019163146fe3b287630ece2bf43b48afb0bc6177c1e48ac30c0a005c58c51518c82286a565c7690ec62b2a879c39b188d2b363b487670c3e1d8c57c8925136a2af4305801b16312b2e31e8643142d2ab634a90f28d6b1ad42f54a7586a60d341434a6587820dd2530d1b7031928fe3be87a09347005458c406b80d629848ed4923800a000a035c76300d6268c1ab8353068a248c2f985ed0bde091414f8a3f00ca06845eb4a05a13e17aa491c7670ec62b343b48acb00d6268c3038c1e80d7061c3b18767159a1d94567876915961d640358aad0a1a181431f8a050322299434a82f305561b8c45c87750fe609f248ac7670eca1aaa035c7630eca2b3c3b48acb00d64764532406b8ec601ac0198923006224543b38acd0eca2b3c34a91be80d7477400587630ece2b343b28acf0bb20d641a6806b0d2a29940c891df129b178c1ac83570106020401f80d880d74774005804d030e1d9c3b18acd0eca2b3c2f185df06b20d5c1a991e1122a036401f806b129a02042bc82f903222994155915101da29d28a8c17922a101ae8ee87630eca2b3c3b48acb00d6475a8f0d1dd001617641ac834d016647840c8808300fa478e0208154a3c31d8c2ef835906a6299453a91bf8ec6477400585d906b20d348df80ed129a477e8cf8154a37f1d9c3b18acd0a220aac3b28acf05e605f40c382810fe61dd48df51dd86ae0d3410e91db8ec61da4565876523ae2b3a8ecc19123af18fc50251d58e4231ba8e9c5030dc5439e2f590e7079d2f2e1b18b13a36e062a53ec7b111a2)) (q (ReplayFast.packedGroup 6 0x2e0250bc17900a2472a50ac0a108d2097c3b287630ece2bf428881791176230445e88710f361eac063810f00a203bc567836915cd272e3b287630ece2bf436e89270a22004c4dac1790d1a26663ac89738dc6230443887ab02191b761d8801305ee05e434687650ec61d9c57e80a10eb200bc01989191376097c234860718ba311c4b886dd11761aa445e83690f362b3c02880c692e31d943b185df0ba21acc26b84fb15d9252623286050a1a25224adc7670eca09d4355494f8eca1d8c05089438c822b3a483cb87187a12a462e43338eca1d8c1ac85d90ba20d341a2804707b2012416d817502ae2a941998950832b475c56140bb832a02ec48380b8927713cc07f4907920e1ab63b3876506a60d34001836f001e0a1c356492581421d943b1863f009e254248bc00907620dd2483c5e311db1764209419581760d5c1a68195042d23560bd82b10a22042c61f86e290a323543dbc8710f6d212e2f883c8832b000c0ca8914902f17fc2f885f717ce19cc5f0480b974619cc5d047f3967e2e840a18b868fdb0da420947b1972a30b41698bf281770d5c1a6821d01751e960958ba88efb1df43e243338ec60ccc5ca40bb8f4a011c2ec85e301751e960988357068a470402580b907b20f5c2fb82490bb20d341ac815701421d943b187a512a218fc49d47a586b246142f1835701ae02843b287630f4a18fc48c8a5f15c6013c0458b228f4b02843b18a0b1396256c50a8657023e2e8a3bac0a10ece1d8c551860713310cce092811d12e10aae3b182ab12850c6e16981f885571d943b18a5f14aa46bc5194281824a2ea20e6c1cd11da015448341cd80a2014c49d40a18ed21d8c2ec8359069a07340508159129d09f61d8803684b32e741f98b2882c305e40b042118a1205e415880ef02c3043c53e814882bf205c1b340a5869a0d5c10b80b8814302840e687690ec60d5c1a9834d068a088450b80a522aa02de1038b32814b1d8c3b481cd069a0d5c0508221142e08341078bae814302dc052800701421dd442587650ec61da457d8579039a1d9c57c85e30bb20d5c1a6815f08260d741b48ae50d26142425a80ef124a00cc10e819882bf01ac0e68357069a087456541318bc617641ab834d009204be10e80bb881e02e6565806a816f061c05087750fe61d943b1876915f60be43b38af9016e02ec05c8a6b0d2a0aac13e40bb814a001c0e687690ec61d9c57c85e306b20d5c4d0861f167e050c01c8ba1232a035a05cc0a5000e061c05087750fda1d8c3b481cd0322076450b80bb1596477405c800281771d943b1876915f60be40e685e306b20d5c06b8917009e0964598821110a22c8a05cc1cd0bc61764023840e816f02942f1835706b207343b187690eca2bec2bc817901421dd43d890f30ece2be417c87f3030e02e453580b7122e035c53980a5000e07342f185d9159647748ec840e816f1da43b180b3009e02dc50b40b98d2a0aac14040b7800e064401c40a58ed21d8c0508775016e2b942f1835706b2073406d89170f62177c1a980bb022e24940768a6b017202941e4836900d601445658b03032200544da40b98ec61da41ac83530bbe045c49280ed14d6178c1ab81cd01b6245c55e8acd017206440278a1681771d8c3b485e306ae0d640e680db122e1d9457d857902f21764879805123ba104c1b48abd0ec61da42f1835706b2073406d89170bbe0d4c08b8b09002e249205bc7630ed2178c1ab8359039a036c48b884b0f621d9457d857902f21d9c57c85d90d26142405b90f3096a01441ae841323b902de3b487630bbe0d641a980ef016d02e63b187690bc60d5c1ac81cd01b6245c2ef83531606005c05bc117124902963b187690bc60d5c1ac81cd01b6245c05087750f621d9457d82f90af205e4052836900d6014487a814a814b17cc2f185df078a177c2ec835906a6045c26384f322a2040a050c7650ec61da457d8179039a1d9c57c87590bc6177c2ec835906ae1e9445c80b714d60284492851105620434085801301de036c5728917002a005c4da8abd0172064450b80bb0792029426640bb86d2190c03540b98eb20d5c1a9834d051e07cc052c68d0c061b8a050c8b9039a1d8c3b3876915f21d642f1835906ae02ec57585030142245c06d8b8d005a00bc4da861f055e2cfc5c386e1028602e2050c7630ece1da457c80bb15d602dc535816101420abc09889b481431d8c3b480b714d602ec575880b02f21d943b1876915f60be43ac88b90ece2be42818161067621a42ef835906a60d3408b81310142001c53a828f0d1a1b8a050c35906a6177c08b80b30072000c3b187670ed22be4281876515f615e40bc81cd0eb2178c2e880a112e6167418d85c914b6118c22e91dd15be47c405283d70762112a050c7690ec617441ac80f500ca0c3c18b8a9f14b60284097413186b20d4c2ef811700261d8c3b3876915f2140c43487990eca2bec2bc81790eb200cc0138abd08ce17248c580c50b3a2bc40428973230a04c400140bb8ec61da4405876515f60be40bc876715f21d6407b80f912e60194152831906761d8c3b480b714d61ef40bc81cd0ece2be42f185df06b20d5c1a981170176058448b802d01ae2e3430f8085170e2cfc0a1815e82c307343b4876304b609644da9153142d02ee3b48763005e00cc48b825b136902de40587bd0f4a) (q (ReplayFast.packedGroup 6 0x1b8c1d4835d0326187c0f3833380461d943b1876715fa177c2ec8353069a0a3c2668a6d0d2e2b9a0c9c7650ec61d9c57e875905622b0c286801302f604343d5887111821b8435980a108ca1eb440a8835074e21cc1ac85e30bbe17441a28b6b03261724199842709b225d45718aed02ea112c27d80490aaa1c0c1f1433396d61d943b185e30bbe17442d0859d0b2e05745718aed15ea2e8422581e98aaa13ea0c9c0a10eca1d8c561846500261d9c57e850d02f60ac408687ad102a20d41d4835d0eb21eac43888c10dc6008c2ef85d9095a03e62668ae68187114412587650ec62b8c0508a5f0cae1d943b18ae30ed2297c337808b16d902ee45380b790e21e7a052c25f08d2030a014c17b0219008e07c86030d1a1d943b1876715fa1d641ac85d9069a02ec00980a502b225440bc8023124e0ac4288897280471d943b1834d0bb20d64052815912a205e407c80bb00520f0401180130c061d9c57e85e3005e00cc48c89bb0d520abc00180b700a22b3c199917c816f0284234825f0bc617641ab834d018e1e7c43887df03a6061c11084130171029607c80bb0052008c2f980130c061d943b1876715fa02843ac8357068a01340528927005e00cc48c89bb02fa097c23482af018e1e7c0018871007e1f7c453824303a219e43898a5e814b1d943b1876715fa144415880bb002605ec34680f90c062662014c02301f202ec2f986030d1a1d943b1876715fa02843b487590bc617441ab83451586187c232850d0be217b401480a5124e00dc15880c90dc6114412588bb15c6297c45e865704aa228433c40a58eca1d8c05085e30ba20d5c1a28003005a010c8ef803f12321124121897515c6297c043865716d900a61a680f901761da43b3861f03ce1d943b183590bb20d5c0ac89510052249c0168919042e1d943b18a1b009e02dc597402981f202ec3b487670c3e079c3b287631586008c009868d15fa02843ac83590bc617641ab8107056200dc4a480d706ba000c023840b0149008e05d801301f2180c34687650ec61d9c57e80a10ed21d641ac85d9069a001448a815912a205e40148ac30c3e119428680270046249c48c82b104be1b8c45d88bd0f36031c0278a73143500a63b28763069a17641ac800502b225440bc8007002603e4301868d0ece2bf4050875906ae00a4012892712320ac4288825f08d21b8c45d88bd0f36031c0278221143502ee07c86030d1a1d943b1876715fa1d641ac85e30bbe0d4c1a68117124e064c46a81e9122a0f1405d853300160a1a299c7630eca249c1ac85df0bb20d348cf815512a203bc57384c709e6000c8ef80fe83d31d943b1876715fa0d641a985df022e249c28882b10d1a03e430187590dc6230443887ab02f604340c988bb117a21ac45c88d11082178c2ec8357069a0d7417b81e90d5a0da4567853302b2036c4a889190efe005453689bb22a602e2299c0a108c21d943b1875906b217642e8834d009a467c0aa89510aee17241fc83cb0aba2bd42968533173d1ab63b28763032607a43ac868d01f2180c1ac83530bbe045c493876715fa23542ec834d15ce0de4077895102b2018c35641e986da47420c9c7650ec61d9c57e868d06b20d4c2ef8117124e0ac407c86030eb2144437188c110e21eac3b483571586187c2f986ab03d246340c98acb159e1d943b1876715fa249c28882b102f60d642f18357021a005c48c80db00bf017c00140f98eca1d8c3b38afd01420d642ef85d906a60d3407c815502b201043dd8117124e20b456186051632005c48c8067000520b61ac834d0bb203e40ac81550082467400147dd8ad6450a3ddc34d0bb20d6407c815902aa0cc6020892281f31d8c3b2895b14da1d9c57e80a106b2178c2ef835706a603e419881170792249c56191bf0c0a259c48c8b190176036400d803f137607cc0c98002866303e43b1876512a205e43b38afd0142178c2ef801306620ac428887bb0c0a181c56189bb078600c405d8919009a097c23491ca8f771d943b1876715fa0cc428882b1002626d44a846dd87ee104c5674331802603e43b2876312a205e4346876715fa02843ac85e30bbe249c36e83c3005e00cc05d89191376013412f84690c0e0abc06383310f3e13cc4388aed1182474a36ec7630eca004c07c895b14da2544346876715fa02843ac85e30bb22b0c302850d0dba26ec12e82af0dc622fc45287dd03a629cc50d8acb041e2b3c59f840900861c0a36ecb870ec61d944938a6d004e00b400189190dba03745d046dd8eca1d8c0208b3f22a6013c50d43318eca1d8c2ef85d9098e241c57340f98ec61d944a881790d1a1d9c57e80a10eb20d7417b86dd15861194302850d170e31744a6801312920ea41988335054a0abc158882d106620bc53f89bb124e236c43888bd005a1eec460879b123203e407a86db018e2bb44ba814309aa058a4a6c0a10eca1d8c3b38afd0c0a0d642f185df06ae0d4c08b8b19124e005c48c91cf01b51b763b1876512b629b44a8876715fa02841ac85e30bbe0d4c36e8117078e249c05d800d12e225348b789bb1346017448c49718ece1d948d846dd8eca1d8c3b38afd0dba1b7e15782b1137600cc49346dd8762004c17b868d0eca1d8c3b38afd01421d6436e89270a22272c30389bb0062246412f8469142a1b7c50b8acf06d22b9c0778b8512e2) (ReplayFast.packedGroup 6 0x17e4121461982f203bc156810e8b8b09a406b45c18c56197c1e78533a1aa226226cc5a90ead109e51290e1149d0ede23e827101b10cce239857d0bcd0bd63b0867884bb11ec06b415983020562127c269043908860048a6483c3172c2e7840e83a714542d6846d0bcd059e2e491ef02cd06560bc82ed024a05220c9c1630a7647b43e241918a0a042a097c17d00a215dc0a640f9856214442e4879d0215033e02183de8047033c0f08038802b04bc01190a70029008e0118005001603e2098cc69045e2f82097c357069a04bc10e80b8825f178c4768023802a008c001803f008e04362f185d906ae0d34097402380461d943b1876715fa0d642f185df0bb20d5c1a9834d00120034007815901b60a3c08b8951123229b449380ed17162c2434b801715ce0db456140c3a2360692038c40f06e500ae5898364802b0054015807101860edc1d780f980461d943b183590bbe17641a9834d051e045c19984cd14da249c07c8b8a818701c400a802b00461d943b1876715fa02842ef85d906ae0d4c1a6828f018629b430389bb03e60ec40198b7f099a249c07cc0f115cd01c600a87650ec61d9c57e80a11586181403880c3804631ac5e287650ec60d4c1a684d880e317c40154015830e00ac01187650ec61d9c57e80a106b2178c1ab80151232036406b800700e22b0c30289e501f217c406140f980be0dd2038c0230eca1d8c3b38afd01420ec41db8031018626ec3038c6a802b00ac01187650ec61d9c57e80a106b2177c2ec834d002a001c038815912a203e41d883b7099a030c5738c6b17162d140798607009e29b44dd8191143503e63b28763069a17641ac8015000e01c40ac8951014202cc3b38afd158600e430281e701f21fca038c013014211a412f817d00560dec3b287630ece2bf402680c70f42205441a80711586181428683a680e300ac01187650ec61d9c57e80a107620edc03880c318d6181c4dd80330a65030e3b287630ece2bf401180710d5a30f436a85fb188101c62fd824e802b005402ec00b23ed00563b1876506b20d4c2ef8117124e061c0158023014217641a6815900e2254407780ed15ce29b42668015009e014450d8acf03220da44dd85f1032900561ae87650ec61d9c57e80a106a60d14581810d002a2b0c4dd836922ae02e2015c7650ec60d642f185df06ae00ac06c891900ba030c1e3405d80ba1d8c3b285e306ae0d6401580d912321d9c57e80a1158618140988b6b163202d459f41318ec61d942f1835706b200ac06c8919018717cc2134071964e2c2405a8b4880bb00ac3b2876306b217441a2805d12ea05d4038919e80bb1d943b1805d12a201342f1835706b200ac06c89190ece2bf405085df06a6045c49380c306ba043456183c70262005430c89ba826300ac3b187650bc60d5c1ac80d912322c1458a808701121c0c52f8ae30cd62c6a086c51108d2097c0be8605002e031c1d487a1102a20d2061c7630eca0d641a985df022e249c01185e30bb20f142668ac315ce005c0778b0880e3008c3b287630bc6177c006800b078a0ccc58f8ac280bb1d943b1805d000601cc038894f143501763b18765014201840318943143500ae3b287630ece2bf4050801300ba18143038ac3137609740198031124e24640bd82b10a2211a48e587630eca02843b38afd00ba18145618607137600c448c8033124e00ac2f185df0c060f0c1ac85d9069a0134061810d02b2254402780ed14360644536410d809a1d943b1876715fa008c0868951124a014450d8acf03220da45368ae70d2e2e2a086c3590bb20d340ab80f98262000a061c04d01421d8c3b2876715fa01743028ac30c0e26ec019892716fe008c3b2876306b217641a9834d02b20a3c4a880ed14d901763b287630ece2bf40c986df0326097408683c101f21d8c3b2805d123205f400980c310e21e7c06280c7044222a440a87e11146229445f876715fa1d640e989bb0066079c493851106661b8a110c04d01421d943b187590bc6176433c87030dba30ca0e9c04d0eca1d8c2f185d906ae0d340e981870826088456780531435030e3b1876500ba24640c9810d078203e412e80130ece2bf405087590fbe229c33c864d0186067c0ef89bb055e074202ec1930eca1d8c1ac85e306ae009406b805f129e017450d40f98026008c3b287630ece2bf405083590bc6177c2ec83570b8a1704234846112322b3c06b8031005e01bc036804d1376249c50d8951055e0bd487880ef01f104360c9825d01421d943b1875906b2178c2ef85d106ae2dac1e18c470e06043433c846908b6118448c8ae3159e035c200844a821b064c0118c6b04ba004c3b287630ece2bf41a9834d114622a445288150fc20434493803313760abc0e9818709b32e1c147827914d904363d48aff0eca1d8c3b38afd05621444086425d81421d943b1825d04be26ec01889188327004c01187650ec61d9c57e80a10eb22b0c232850d0326249c26c8c6b16d6311c5c386ad075220cc43888a70e0619e483f825f137600b448c47038eca1d8c2f185d10c9a10a42288ae28d5b008c3b287630bbe17641ae84af01f113663b187650326249c3b387690c3e077c0168919084f17b4061c5e30ba20d5c1a280c283271d943b1876715fa2b0c28680a108ca004c3b4875902f60ac408687ab0f5a21c440a88c1106a)))) (q (q (ReplayFast.packedGroup 6 0xd5c10c800b03fa088c3b487630cde10542fb85f50bb217442b0834505c21ec40ab870104b23164343908c84b304340fc87e90fce219445a883d10f20f4c29c87e1039b0fb45cc415798b6313c319810d07da07e462187e506ea23141c98825070504d63d8810d18b62e74380909b12310436319914a80c717641a685d10ac20d1417087690eca178c1ab821d081e043403181f5026a055c37d8a9d0c822a2a0abc769152a19045444135841a2d1a031c5e30bb2103c2e885610eca018c4f689f113d21e7c37d8c5a80c7178c2ec840f069a0d640ab85d10ac2018c12c879d05a6316a031c8d514020a0449c404f809e1e8487b404f86ae073404283450dba092409a86ad0ed2178c2ec804f0082012459e844f18aa08cc031840f0e1a08343bf4063924e013a030c763002a29543828a32809f0d5c0e68085068a1b7412486ad0ed21d941ac85e30ba20d34170806100c6010c06b804f08a20f5c1ed85ff017219643d282330f621fca027c5d9069a0d640218157010a0d5c2f180d7068a0b848c282490ed21d943d583d9121a08cc44c82ab0efe242c49e8a29129a013c5a3490d8bb20d341ac8157174620b4483893712ae047c4f647ab869a0d6404283570bc6035c1a282e1230a09243b4876501721964119877f0f56291431f8a488f57194c486808912c11dfe4e38653138519662ec834d06b2055c4168b41120e27a449b805111ed018e030834d068a0b841ab81cd010a1b7412481350d5a2e742278c5518b6012c119865905a627240318a2680c307340428357069a018448a844e80c325041a6834505c20d640e68085230a0d5c36e82490d5a1d942ec80610086055c4a882ab12b622643d58a4914861dfc514495b8eca31cc416867891330aac3b488990ca6294a4a8c94103fa0d341a282e10dba07343568233045a31cc4168be70e0207e42fe87e718e222d44a7c687212101861a6834505c20d5c0e680850dba092409a86ad18aa012c0308658928317642e88357069a158448ac04304391fce516863f14611e963d2822d139227023d2c76517d61fcc5c74135839a021435687650ec60d5c1a283cb122a1e6c12490f700821e8409a89410f4a250c48382330f5a292c52486fb1485250e3b18943141504d60e6808506ae43dc02087a1068a0f2c3cd8249122a1ab43b28135128204343d28943120e1eb44a68233145125360fa86fd1491250e2f183cb0bb2103c3b489ff1412270c32a88ec8f4b43dc02085e3079617642078357039a02141a2879b04921ab421187a511da241c11689c0928343dc493c04123811e96211841f17ce17fc624477f8dfa1e920e6c77f039924962f185d10bf217fc22449198bea31648518c5701c20bdc62841cd839a245435687650ec60d5c1a6834516ca010c02483d707b62c8c5a7871f043a2dd417080b9041a1fce16987f30df627c248ac3cb0efe113a3cfc3cb04b214e43dd479d8796096416987ba889f178c2e8879b089d07363bf81cc8cb32e7462d82d30bb217442b087650cb21d0462c85fd17b608bc33cca2b0df628c232cc76301420aac32b8a92839b1e7c35687690eca1d8c1ac85e30bb20d5c1a683450cf209245b68b650086012406b8b2302ae245410681cd0cb21c7c1ec80b90f3a280a32ccb4f0ec60d341a28b7505c20b4c4df89f30cb227aa0e6c7690ec607344e486590caa282248ac34d00860d5c10e491387320d8a3cfc77f0f3d241e1068b4091db0fcc5a048d593d21c3c50048bb952a18fc54b47f393da1bf450947bb87e62d1a3cfc7650fe60f2c356876306ae0d341a2879b04922db43cf804122161ab43f9835707961e6c1a2824916da1e7c0208b4f0bb217441a687ba8f3f0f2c2f185d90f3e103c591822f041a0fcc4e047f38eca1d8c1a683452382010488591c1007e01045a787f307961ab42ec85d1069a0d143ddc2e10ac22dd43dd82d30a722a3244cc8991147196432b80a091331da41558653145a2504387828090832e8c29c8c72905b2e8c1698c728fe70f2c1ab834d0f3600fc10e47e197522e9c29a90a3173e0bdc5d2479f8bc6176420785d116462d945aa85f90bfe0fcc2278b6d16c610743cf47df83461a1c88047c58e8231623ddc76306ae0d145b68b4f16ea107429c8b630bfe17ec1258b730e82028432b8a548f5b2d1c2f185d9081e0fcc3cf47ab8ed21d8c4b7896d0caa257a3d0c7650ec61c8409a871e8d5b1ab436ec6dd0efe1e6a381c5eb213e0e0a356d1e30d5a000436e8bff06ae0d3410e8b330bc617642e88bf9081e0fcc1ba87030f3e0e2c224479f80d61da43b2879d15891c0e5ff8703083a2ff42f88bf68f3b194c4ff863f158d1e6e2f185d10cf217dc22546ada3c61ab23acca351566195455746ad8d5a2ff45fa87690bc617641ab8353069a0d1459986dd17f2102c1f7821d0eb217dc2ff8bff179e09143398a3d0e261dfe02290f68eb32ff45fa87690eca178c2ef8bf707860e6455589f50c7e2aa2381c76900d60d5c1a28bff0ce6107432c8bf7147a17fc12246df92ba244a356cbf506ae0d142f685f10be609145ff8bf723c62ccc3568bf90dbb012487b46ad8ed2178c2ec85d1079610741f7844908162b14035865514750a3e2ec85df099a0d4c1a6828f0ece2e0c6298c59186a2f0462b8279095e1b5453446798ed21d8c1ab83450cde) (q (ReplayFast.packedGroup 6 0x18c61681310dba1c043bbc7410e1b19cc0504701809e000c36e8357068a0914319894f116a1f9c41d8659026a0b240fc8907040e002c5e446598a52196437bc41507a51b76638822f17d119e688e81a68cb3013c058813300d5113e1ab834516ea113c5b68b7304921d0405086790e262d542f986588cf302843b18a4b083a2d8c2f886598ce62daa031c5ed0bf217d403182230cb2316c5ed8c590c621a1c33c46ad8c0a26b233cc3d721fd1966031866b04461e6c2fa8633185a19640fd87e7116a21e431981570bd50bde63a8c6505ee310232cc2c900d7013c1ac85d9069a05a4001806b01550f6688081a6855721fc2f540638bee1e6c2fa85f90bda1da43b1866f082a018c62d8c59188a18c434382ab07b242821edc8770bd50f6626784d7093e3142155cc5b18b21a1c3188bdb0a520aac1eb85eb0d0e21dc43c88c5116a20943e988c7070e0694361871a87af314c02790d303821ddc58b42ab809e0d642ec834d059205a4054800300d7466409b40638ed21d8c33784150bee1e6c2fa85ed069a0d14319806300d60b7409a4259899e0e1a0facaf71366182c55d41cd809e178c2ef83c322220f1a0abc687185504d60278169027d01ae31985f70bea17e42f6804f0a520f4c41c883b107a248446288b510ca209443c87e9026a0b240fc806b234a055a09ac5ed009e17e449086330269055e0279137189904d62f6801503f207f403585eb0eea17d42fc87650d0e1bdc5f48b21132d01ae0fe820d040e2cfc5e2800b033100562f587090dfe0052031c04f00c60f3c3dd83ed21f2310a031cc4f18de20e441d88c5116a209443c838302ae0e64621405d8bb217441ab834d068a0b842b0805d00c630145fc8b910e0214e40358bff026a17fc2fd8245039a300a09acbff17f21d943b185e30ba22fdc224841d03ea2b6437e8ad680d70d5c1a9834d068a17b42fc85f50bee2ff45e78c0317ee1a1c3b387650bd621dc43e88c510ca20943e9883d034e068c1e8913507ce2b2457940638bb217442b0834d068a0b843b2806300d6316c5ce82d3026a314c12c867900c1096662a8357068a09140d585fd0f8a1dd209acc5506ae0d142f985ef048a073462c406b826a018c2ec85d10ac20d341a282e10ed20d5c03585f10bfe17ec122806112b61d046368ba70ce60b4c1eb406b826a18cc03185d90ba215841a6834505c2178c224806b03f607d43f388b510f217ac3b18357068a1a1c87d85fd048a28ac3838a3280d70d341a282e106ae20b41698b9b083a01ac40585f30bde09145d381cd8e82018209ac06318e618cc1a6834505c21da41ab813503f61fa4432883d039a17c42ff8c6f048a19cc51641cd8ed21d942f185d108922bbc5488a8f0c7a0f3a09ac06318e62ea42ec85d10ac21da43b38357068a04d42f885ff0bf631bc1228c790ce6294c0508a5702561adc35c8961149a03ec511413598e61d9c3b185e30ba20d5c1a2844915de01ac3398c6f0be617bc1228c79148e292c52186b70d7204ac5208a1f01f6257a035c6330ed21d9432f85c115ba224c32188c50fca07da031cc150bb217442b080630c6617d42fc85ed069a0d1417087690eca01ac0fd87e90fce219445a883d10f2073429c825907a101ae02782d317422e3c0e6887710f2231445a87d30fce068c0fb81c1041a2c2c4918b2880c717e45f585f518f217b46378633069a0d1417087b103f61f943f388c5116a1f4c43c81a3034e17ac0d986bf0ee901762ec85d10ac20d341a282e1044601746028bf917221c0429c806317fe228c895883b116a21e409a806b151904d65ff8bf90bc6174422485fb234e300a035c8a30ec6264437e8ad880c71da43b185ed0bea17dc3378bfd18062fdc20a80e122562fec41c883b118a22d441288790706428c1cc8c0105ee2fd202ec34d068a0b84031805d0bb217442b08c5b173a3154169822f11462f6c49281f480bb018c2ec85d10ac20d341a282e10ed2178c02e806b026a0aac11788a303ea11244928817171e0f5e29c8a9485571da43b28841117627b2140c00d06e907d63b28763151a2a4c37d8a90826b1da441681f505a608bc5c785f30bfe24944058b9b083a2822035c05d00c6088c1a6834505c2013c5ba8c73026a08bc5f585f30bfe17f44928aef0f5a02b4034806a80bb0d341ab821d00ba086212cca950c7a2a5a09ac04f0005018e03182230ed21d8c33784150f3617dc2fa85ed069a0d1417087670eca178c2ec813500d6102412c8c5b173a314c62c82d301c2314417b8c570e561b5455042598bb2178c1a6834505c217b42fa85f70f36088c3b487630cde1054031813500d610241f385d10ac21d9431983cf107220ec46288b5104a21e40ab87b1039a14e454c8a970dee17aa0e6d1a5174d055e63c8c4f21460e1c63b84d705ee319a035c5d90ba215843b285e30bbe055c1e18281055601ac0e68c53188a30d41cc89e70c862a1a0e6c701039a0962035c76500d62a2c37d8a88839b1da40e685390c822a52155c5df0bc60f0c62d8c6f189e310c1f6839915010a062ec85d10ac207d414082d3173a2e641f688d500d50a062ef85e30786316c6378c4f18860fb41cc89f482af013c2f185df001a0dd4867807c826b088c3b487630cde10542ec85d10ac20d341a282e10bc607f40ab83e7026a10220abc063069a) (ReplayFast.packedGroup 6 0x245648a8c0292831d943b1834d068a0b7416d85590e3d249e0d990fe923324645f448d58bda073445d88d4924b311c63684d718b923562ef85d109f606bc60f48c797b210a45f3413191aa231c624406b80d604c44c3860512f9248e4d78605133d2486490822d046e2ffa490d1fb17a124665ec84d717bd24565fd84d717ed22ee0278920835f1d9c0d788ba921b0e1c483d09d0fc901b61ac85e306ae01b406b48d5884610a462248cd87da43aa356cc4909ae318a0d7c767035e2ba435648c7883e315245dc1af156e181c4ce4899831e224e2f591a90f8d21ee310879e90830e1c32f883b9016209a3acc7690ec61d6240bc66b104d202e45a88948fd7230c3e3818a8f3b18a434387410f391f1684188188f7746ac1b347ab8c5e14e41e947a18c162b6a3cec71b2126231a3bbc629214101ae3b4876700d51c360dd818a804f009c08b4701904e18a43a0866b916a225433041338ed21d8c3808a40802b19ac1ab8345026617f42fa82450bf617bc3b18765002a1c8438f804f0bc617441a682db0ab2112432c85e30ba211243b48b5516d62db45b18b65045e1eea0d7c769035d04ce38685ff0bf21d8c3b280150e3e1c842f185df0ba20d341a282db0ab204cc2ab844909f61e745af470d8ec61d9400a871f0e422d7c3bb870d06ae0d14122804f06a60d3414f82db026602c41c780628eef17dc386c7630eca1c7c39085df0ba20d4c1a68345053e0b6c099855709f6041217bc157183d005600a866a83eb055c3b4876703ea1bf43858a9b0c162a0a0fac7690ece1d940fa41e990520e1a0d7c9ab15d22ad20abc7670ec602844d087c50c122b0209ac7690ece1eaa098c6070c1228e2035ca57130a182c51b40618aaa127a00ac13100d600540278357068a01842ff824516be10ec32c4061869a0d1416e813100c204d40d7815716bd04d600a8131069a0d1416e80610bfa177c2e88b5f026a13ec031c169020901860358131069a0d1416e8357048a0bdc3bb80610bde307c02787690ece018c0f48a2f145a181c490897a83d31da43b2870d0dfa19cc52c406380d604c41a6834505ba0d5c12282f7009e08bc0318b5480c300540358131069a0d1416e8357048a1ddc17b8353053e1e8461585df0ba21d0403281e900c11e861178bd68eef055c5ba41358aaa04d217bcb6d02af013c0314131985a18c43d085fd0f62055c84c87a10bfa30b43d885ff02620d341a282e10fd60bdc3bb8c4c85ef180c02787690eca178c2ef85d90ba21c343a08655153a1bec54a855f222611fc54183c306ba1cac17b47eb80d642ca3d5ca4f1302181c52647a180d604c41ab8345048a180c1a682e1009e1da43b383530f621e845178a2d0c0e243c4bd47a180d61e8236ec8a30ed21d8c5478655152504c609885f3183d109e3f5871b100e2332098c34d068a0b8403587690ece1d8c1ab82450dba17bc2fd8c6f18d22e840988be1188e18c416981fb084e28cc51687e50522194c46286d1104a09623d2c87721451b761ab834500d609141a682e1002a1ec461686dd0f4a1e863d08bd68f4b1da43b28763146628c451686fb14560f5431e8a268f4308bc85946dd868a0d4c14f87630f4a1b743d08be70e82228c54947a58ed21d9c3b18a29146628bc5168a1d0d72194c63847a1845e3092035c01500d62d7a3cfc87b0bd51e7602783590bc60d5c07f8003015647cc01080da87af1da43b383d714f229bc3038a708e2718c416986872131109e6378ba10c620b4c84a406b88820d341a282dd00d617e41a2834d05ba17b43d88c1f17ae17dc2fc85ed009e000c49081cd0e1606ec0e08bb7000e2c421ebc7690ece26344c786051315017688081a4802b017400a8b57180a0f5c5ff84270be617f45fe87771805109e5ff8bf9009e1da43b385e30ba20d5c1a28245084e17bc2fd8bfd17ee112420e8921039a1e7c3d0442797fe013c60187410142109c2f8867317f919ae1ab834506a60d348a6442786ae0d14122842687af0f5c33587aa87af0d141a6804f05ba018e0b487a50151005602e8063002a2d9462d8c5507ae17cc2fe8c530eee31621ebc06318aa013c3b4876706ae0d141228bdb045e1c4c2f785fb18a624840e683d712fa261430289868e27018c62a8bdb045e0d5c1a2824518b6013c3b3876318b21d040508a5d084e17c43ce8c52884f178c2e88426802b0174031804f0bc617441ab8345002a17bc2fe85fb048a112432c87128fe718cc3b287631496292437e86fb22491e7e3cf8655134e2b6c3058aae8fc3269c4d4860513351f163b38763134226e2389c357068a09143b48b6d16d62d545b187130f771074227c6731489005602e8063089e005449287aa8f5b1d0433047ab869a0d1416e806a8f4b013c2ec834d000604dc033815880cb1d9c3b180648f431da43b38a47148a181451a479f8ece1d8c4d08ae08e032b5432a8ad0802b0174031844f009e178c2e88357068a091400a85f1084f112432c4065884e019435c86b7144101963b18767084e019435d8a508cb305a4058401580c60d5c1a28245185a18cc38086590d0e005409a82c921311e763038921131119660318357068a091461687010c0218cc6388015026a0b240fd87e910ca20f48588535211e319200ac6330cb220ec41e88b510ca21e43f4801503f51dfe46288928e03))) (q (ReplayFast.packedGroup 6 0x113e022865887af0f5c823868b2061113631784d70a6a432a1ebc6890d0e40ca1acc5eb211222521abc23704663da2126c4530b9e1132123c247068209321a9c3ed06c50d3631583ce868b227417bc8db0fdd0b861c1828fa13a1f22143c8930315092e43a85ea83e71dc41e9852903e6127a124c62b21bd085e29490de83eb1c6c465883c83e7133c85041cd87a606be294849e835b470c1c241aba18e0f4a0afc82302af230c0af4135a38a0e0a098d1c306c502e60b491a2814302d4048406d894e0d92035c39906c101964038796809f45140d3402790ca1e5200ac35706a6013c03280150be217fc487401580ca028400a8085009e178c2ec85d100d617cc2fc81ab08a2009c1b580030fb204c403681d9001e002c4b3840b0eb22a9c4768c5480db17442f18015010a01ac2fc845100ca06b40d5804f0142009c1b581310bfa04d4036824b000617cc2ec835706a60d3487681f300120014205828f050e085c05c8655128642ac5ff406d980631c4119806c804f0054042806b00ca06b402783590bbe0d4c8c280fd004e000a035c13500d6180c45d8065802a02141ab834500ca17cc2fc824902ae1f643d0415780ca17e42f9801502ae01942ff85d10bc6005404285f908a2028402781af06d61f6409886d0835f0d341a2813505ba01942ff85d10bc6005404285f908a21ec436e90b282af2ff41198c6880cb028400a808506ae0d4c1a2824300ca04d403585f70be217ec279892102ad04d68cb80a080d700540d789210ba2178c042845106ae0d1412180a1009e1da43b2876306a60d3416e806b06d604c45258a49148a28a409a86fd0bde113c63c406b869a0d1416e8015035e24842e885e3010a11441ab82430ed21d9c3b187b1145228b45178a33123201ac32986b90d5906be2f68c1e826b1ad45f0406d98b231e43f98c0280d7005449088c7034e1f4c46287e500d6313c2148c7280d701b41a6834505c201ac41682d308522e6a036cbf708522ffa035c92106ae0d1404282430ed21d943b18a31145a28cc37c865303f62ffa032c06500d617ec615406b86ae0d1400a808504860194036892100d6180c0e6406d8bea30aa032c357068a0054042824306a61acc14f806d0bee2484035838d00c901b6359834506a60a7c3018357002a021412180a1009e18043cd8941035e07d43d880610aaa0f8c09f813d039a03dc03682f700d60f5c09a803d0fc21ae45ec8b0d073e1bea0fac015010a180c35986010f3606bc4a0834506a60a7c1ab82430ece1dd40e6806b07ae1c2c3f086b903ea182454246fb8ece1d9455f86fb15711f86602822d17d51f662ff85f303991b463b487e10da2182c3038aae8da31da43b38adb0c122ac235ac015026202848cb87670ec618046238c6918de314c32786fb07a620e446288250fa60e1c87e84cf05221b42356c5ed21c519460e081a4889f0a7c125436b8aaa0f92125ca1f0ece1d8c52586b9148d06be05087650ec6154c38f41358ed21d9c3b283d703421ae44db89b112461bec6164133912e2322050c0a1026617fc2f888ba8143005409985ff0bee2484042834506ae092c2fd85f1009e113c35680a118da19442118c5907ca06bc1b540a1826617c42ff85fb002a02141a283570bee092c09a8921089e1ab405087670ec62f845f48651124a228a1b5c6ad089e005409985ff0bee2484042834506ae092c2fd85f1009e178c2ec88d5014231b40358651084631641f08003233a0dac20946518ed21d9c4bf8a470c0e2912050c6ad089e005409985ff0bee248409a84cf010a0d141ab824b0ece1d8c032829121fa1f64403887f122a24940508a5d0ca21ad2492c7690ece1adc3298a56922b1d9c3b18a4b0d6e291a46ac7670ec62f845f48beb0e82228e0508a5d0c0e2622356c44f002a04cc2ff85f7124204d42678085068a0d5c12585fb0be21d943b18415071601ac5f08c6d17fa01943168291034e1f643e98807118a226c3f2866122721d0416491d4889f04cc2fb8b88826b04cc2ff83570be2013c1a9890f026906be2ac90f6826b005409985ff0bee2484042834506ae092c2f88135071a1e8209ac015010a17fc1a283570bee092c2fd85f106a604d40abcc6d053e0192099c015010a177c2e88357068a055c2f985f90bfa13ec1248133124a24543568233035e10a46268065035a073403541af802a055c2fc85fd02661ab448a82330be624941ab8345010a09242e885e308a21da4227413386ae055c2fc8345002a021412485df0ba217f427d85e308a204cc0d781ad1712228c2148065189906be2e885e3002a02140ab85f908a2013c2ef85fd09f60d5c1a28249026604c41f085f3123206bc46a8002826717f42fc85f30ed21d9c3b18ad115aa2b4c0998c7118d21ae43038a77035a2692143c353069a0a1c3b487670eca2b6c56e91ad14cd2466623842918d11ab63568c7091ab178c2ef836b0785055e46a8015010a0d141ab85f5049617bc0e688bb0f4223542f788bb039a00542fa8157046e2e223d0cc1f00d71d9c0354157810a0d141ab824b0ba2178c22887690ece2f9c5f088c70eb2055c3f086550f411f863b487670fc1235600a80850bbe17441ab8353068a13ec14f88d5049624844a648d5868a0d4c14f85df0ba213ec00a808506ae090c46a8919122a08b44a6c0651855) (q (ReplayFast.packedGroup 6 0x72a3a2c2310e8a19722bac67303f207dc32386490622089c2ba82ef03970fa422287710db220c4306860f03960e924d5cd7b112e32021a2c345047126a61c9837e934f10741c349a59f2a225c66949a3883a0dfa4d0c3cf0cae19224cfc0df1ccd26760068d7c924b081c492499b840e38144cc8673122e0f9c32449999c0a225c64a49978a5626140d3433b8f860cea4c8c971131f1054227498d8a520f4a4c5d16511bd262611681a6930f0fc41f48985034e069411581bf0889261614a829308891bde7758e2b01721bdc227497f81be34e2368c6d10d9110b621687ef8fde1dc24bec75305921ab24bdc8651d5125d6502838492e712841bc497187da439a4b7d1ab06a525b6006837706ea144c2c185e692cf1cf439788cf113d256e2f6895a92c314a435a495fa1820f3a4adc64d08fe0f2c37a86b307b20c5a4a8d091045a253e84b81f6929b06e487f494987320e124a1c36709120f424a0cdb1225a38d2492c6b50a520f42491c22d03ed24864338748923344b46ac4915801e0f9c1e6837909421252487c39f07091ad60fc864b05921ad2476c0df1d15236e06f8e5291b3003c0fe88d111ab06cc0cc48d187ce19041ba83930c21232e00783e706f20dd425083930c7923260708eea8d3f1b5434f48c7883e43241e748c5808a230e0b480a8917b412c77a83ed05b314dc87442d785ae0b6245dc28303ae066a45ac3f321cd22ce23b80d885b30b641ad48ad87e60fb46d8886b209516362c6830d02b122ae2038378914b0fcc451c0b500b106262fc8188912f081c43f4189a06a062444ac0df1cc50a8613a86ae8313092c87790910f36425c1ed91e50dea081c89e81f903ee0b2411185ff112a03843638291036206cc0c48c2105411b1e36486c70e7e1c840c587290c0e191a44ac4d7202d22361cd83849107037c72d488187da12a41b3487f8392062a43ec3ed06ce12041e848798f1a1fa243bc30b0e7521d6882818a90e70fb486c83ce90e3206c436c79b0c9521ae02090f8909b1b541ed91e50d8d0c5e18b884d01c2037c725486985fa0872426c84d1efd219e43788e290bb1ca43388644909b213484890970bd643542fb8f7710ba1d4c1e78529082a107c6fe8865889e02e4430c223059207ea42ecf770bd643541ed909d07e60fb46b98f7500164654416841f1bf9216e0078378909b42443cd90970bd6435442688111afa215e10683f3108607e43a98729059214a4392484d89ae17dc7bb484789021d4a421c20d07e6192a41ecd7f0c7b1b5434d863d0c190c5e18b8f0e906710541e7482f801e0672416c37f104b0f3c40ac39307ce0dd2409c3f3079d2046005919e862f1bd410388112122092c84b879b21de07dc0fc913d01c23df45e9889905430c5c15082e905aa1fec32c81c50315204610383db049642748f290ef1efa20443638f7f0bee062c8998f768def14a437b481189ae3ddc2fb8f7e901b09d40c74809883e0e1a403ca7b0ee1064e0bb8192900b05e48a7414782f2051a3fec179231d03e60bd80f88ebb1d7c4a442118ae608421b5c04906d518662858618832305ec0c846e38ebe1b8a370c75f0dc11b6e3af86da829705e40a5414982f205220a6c17902991d1e3ad87468e931d6c3a440c182fa0302063c17d018d043e0bd810e821305ec084410b82f6042a397c75d0e5d1fe640a88048f7320543dc47f390e221823f8c87110651f0e43887c28f1f201c3c74787900e1e1a3c6c8650f191e1643287848fdf229442347e7914a210a3f0c8a50fe11f6e45e88568fb322f442647d3917a20ba3e3c8d110b91ec646887fc81c7236c07147a391b6216a3d0c89711591e6e45a888c8f1722d43c54797918a220a3c1c8c50f051e5646188aa8eeb230c44045eb90fa17aa2e4c8730b911dc643685c88ed321ac2e4476790d217223b2c8670b910cee408833a85671fe415940e38f46038a3b1c7410c5219820b1c17702c505960bb8164818b05f406244d98ec613623acc76722b517160c285c484bb061412e4757801e0dda011c007004502960be80a4832b15bc0ca475588e645f206dc18501b503560c280d481a7061406940d9830a03620aac18102a9035e0c280d682a706040a9467d8ed219f233dc7690cf51d4e31983d08e7b1d8483f41178306045a39dc7650e791bce3b386f28e731d8c3ab46f18ece1bc2377c7670ddd05d60bf81748e6f1d8c3aa470b8ec61d4a37ec7650e751bee3b287388df31d9439b43b7830a0eda36ec1d10676203445e87da8d6b1ca43924445867617248b3881287b30f6481084451e651ab6294872687b30f648158f35088b06ec103828687b311141ec820721150f665d88bb50bd621e445a87e703ee07ec100820b07b20a5414986ac888b111410385eb10ee21e443a88c5116a230c3e987e70f8e07e435a86d18342062a35ac2070456089422981a5183230740db818f05d21ab607085e386760b543fd8808888b08b4115822504463cdc79c8def0bd621f4432883d0bc61ad429b8ead0d5a0a440b48063089e03f428c85ad088a13ea356c5eb10f222d43f38877118a22cc5da8bb10d921b1c36c86ac8d6b0f4c0708415089e3ab2356c73f0a5214b43938749059223640fc88db04161966404833a8bc7135c2fb8f308bbf05a405545d9807e032403e45d181723aba229c1bb0349) (ReplayFast.packedGroup 6 0x7361ec8943040e42441259097221a43bc0fb8223039a3e5c3868faf112e336c4cc849d0a521d4c1e9910f07e6105470390bd1af9266625f89c6907b15042a585e6839b081c4a19091212e07dc11181f90592092c87783db23ca17ac414879b221a0f644928857039a3e2c7c38d75112e334441e8529079a1c9c392873f0e52191c24f84cf0d8a18141bf483da12244341e9910f082a42f46ff41cda1221e6c84b910d124a0f9c42b820703f20b2412590ef0bd620a44cc801506ea0de40e684971079269689689aa93330034004818b1af60724640483d8a2a133c1c987270e4a1d3c24e84bb097e1cec1a585e707760e144d241cd872642443cd9097221a24941f3885704961e5487783db0f2e26d40e683cd093e155c2a0854b0936128428d836d00062664896883d1af526661e5804b136e179c1dd89a5221e26624dbc355069606040c2821901051ab620a86670d5a0f4a2e8c51509350f660c483cb0dea1acc2e883d91f1117460c485d107961bd435983d9040e424484b81f7044607e4164824b0f2a43bc1ed87970f3644347d48bdd17be26dc004892507ce0dd41bc839307760efc250863d1f5a130c2f3874f0e4e1c842d386718e5219bc33886469287250c2fb85f11395279625f86b0939713cc2e849c98e4a1cec19e8738938f3ecc8c98e6e936f3ea444b8cd692f712ec24e4943840e17dc2f8909107b6092c84b910d0f361e5c8778795124a174438683e712f6245c4da839112860e4c4db49c19f1a341c44989ba937f43bc4dd49b7a326126c4adc4a112b51c361038f8d0e1a414a4dac4bf093525ee20a81cc92b718f475249439a3a225c83e45d183120f2c37a86b307b23eaa0c4c1890ba222b684885eb221a207c4a1457589120d9a0c4c1890ae921962f5841f03d117460c483ed0aeb15d479741bd883a439a0c4c1bd0be615d41ae8189115a17442f5882901be269c72e45d189ae134426a8f4d177a2efc3fa90910ba2425c8868233079e0f446f984150a5214dc4328eae915b17fc0de46c7836622522bac1bd031217cc10385eb21aa42443cd909703ee26840fc8227046244f42ba824b21de17fc0c5818f03660a9c174895b0bd6038410390d521221e6c84b81f7134207e41648223049643bc1ed91e5213a06c414886c7134e22b476d495b87d20fc426b84d11816111244ac6730c2106260de85f3031121f609c818102a2179a403c0df1d01129601387e88947002401c449581c23bda0dec1bd094612944ad8895045e1ffc11785eb2122270486a909707a20f3c0fd85290a6e108c1648494837b128c37a895b037a129444a83ed04f60fb45dc8bbb09ae134426a8f410fea171e2f88f44894b128c10383db0bd6424412591e521aa425c3cd90ef03ee07e416484a507a2192c29487290e461cfc36884a30bd643548488207212e07dc117881f037a256c23f84d710fa26dc82644a5840e128c848909703ee08bc1168223049643bc4dd85eb21aa06f44ad83f307da36b47188d07007e032405680a9082a0f4c29b81691de1128e0de895b09463c5c78883ed0bd6424486a909712f5128e0de895b040e128c2f5909121aa425c3cd81f713420fb47ba44a3840e2f9418b8be31f1a180c1f684a5094607dc2e3824a89470fb43f487e3103e4354877888b06ce0d8c25183ce894b0fb410381f9021a1fa43f1881f21aa43bc445836706c6128e1e8818b0c92128c25284590e7a14b440349878f1e20822e3c31121de42fc445818f03160d8c32482e9054e0944232880e837b256c37a899f136a26fc2e381bd130e270611785eb21aa0f3c20e85d0930f0d7413d41bd8b8e08bc26b81bd0ba317ac84890d5212e0f3c1e881fb084614a429b82c90ba237ca3ffc67307b617ac848877f21aa425c3cd865d07a207ec322873f0a520b243948722837b135c5df8bbd09aa1344117835d07ce1fd47a68221198a0f6c84890ff2106425c0de81f70416261a3fac3db21221e5c3bf90970f36072a3bdc77303ed1d1600483b106ed19d615884448b8f19d4117835d0dea0f6c2f590910efe435484b879b01c207ec164827b079e0f4421185290b8e19cc24ac5f10929171e322865d0e521cfc39144959d6602e46fb427b845e424484b81f7041608040fd85eb10920384125879507b61dfc84183f10c82190c32f87450cba0f343ad849501be43fc0d382d505461ae440187ff0ff61dec3fa865904f6171c34e84b4932f1b0c32e4675845e0f6c2f5909121061dfc86a909703ee080410585f109aa13444e087610ce619d43208bc3132e0f424e0c65d0d86069a4dfc9b5112926e61e783e707e60dd40068d6c936b11fc37a820707b617ac848824b213a435484b879b21de07dc0fc8223045a08bc1158225137226ec4df89b501c2180c4e08385070e0e4c22c89c30c92192c17a82ef113a1fec16a49c387ce0fcc1108375001a32324e0c0e11c6e343c77b822107ce263c1e749bf840e092c87789bb1372424484b81f7045e08b411185eb21aa11fc26b8e37136a343c11083e7079e0f4420a8537089e3bda4ddc1b9031526e623f89b78be226d61039091212e07dc11783cb0dea1acc1ec49b3940a269a4d8c23303ed26be0048376935b11ac1ba45758a5a10841e941cb8ce615d43a282010416072a4bdc3cf07a2105421185290a6e25ec6f541cb87e2))))) (q (q (q (ReplayFast.packedGroup 6 0x91c5a88d2316a60a041d783ad075619ec41e8a528e4320cc25d872091370734848880b122e425c0fb86410cbe108c1b6889b1bd5245e0e690910f3644340c4836d044608bc1198deb175a2eac44d83cf0ea6268420a8529041a12746af84bb096e4394066872091370fcc8968d5e8d8f1dcc44d418986da062479a436d839a26641b686c721224434103879b212e07dc4d083ed07e608cc11181f90592092c87783db23ca17ac414880b0c9a1acc48b85f31282004c4cd841d07a614a424e849f0e4e1c94267873f0b5e1ce42c289a30cb61b14364833d054a1cec346875c933738ac8548da6928319344a0841d07a614a424f87270b5e1ce419f8341065645c40d849419a02225c8254917a1224434103879b212e07dc4d083ed045e3dd2363d091221a081c3cd909703ee26841f683f3046608bc11181f90592092c87785ff1bfe35d436385f11f151b1e1038673112e191c668872913350db64cc81cd122e424488682070f36425c0fb89a107e60f9c119822303f20b2412590ef07b61e5c2f588290c9a1acc50085f306da14a41e9841d0cae2504505864700121ca41ba84d907261b1c0d84a0b9282225c64e912d190d28061178f7713d310741e989a58a52127c26789a6933742f420a898d0e49245e0e69091221a081c3cd909703ee26841f983e7046608bc12590ef0bfe17c44cd8917134926660e69091221a081c3cd909703ee26841f68189200a0734848910d040e1e6c84b81f713420fcc119822f03f20b240c489991ef626bc20e83d30a5217cc39287290c8e19cc6db912d1c7d26be719912d1b5d26660e69091221a081c3cd909703ee26841f98233045e06242ff86d19c0644b46bc41cd8da228040e68f4f13d226647a390910bd6425c886879b1052215c3568d6d225a37e24ccc3ed212217ac886881f13321d4a4adc3c1135d07362ff81cc924b128424e40839ac642a46f8407f8106000403f4833893a126c270883c8da307342f986d08e4320f42f384eb093d1b46500820713d21bd44199009040e424484b824b0f2a43bc1ed87970f364434492885707ce1b441bc8375097e0e4c390919320791c8625f895b1d4d1b4600686d1112e36f226cc7250e420cac26c4a098e4e1c7c180873a94070c1c39d4a018bf207324f4c1cd031227a42fc8f5c93eb0e6c1a949f387320d4a4f4c6f5040e17e44f4883320a127c61c981b3179527a62fc89e90be641ca4f4cc5f18c2081c0cf90910bd6092c84b910d105243bc0fc81f7112e0c4468c80090bfe419444c818b054e0ba40e2865905ee08e4412c41f10491dbe3b787ca904b20941c149998a5218f61f68998839b0734848910d0c7a0fb41e88529080f17ac40f8998839b07340c48f5d0c7a101c7a583ed0bd6207c2f689131eb5270e1cb84d3070918f60e689c30c7a3cba4e5c3850d76184a31ec63d039a3ce231ec24b0f2a0f6c3cb85eb105242443cd910d212e073442b89cb0bda465c356863d13d235824f5cb2d0366070463f8009007600e41ba83770a3e03442c181e10bcd27a62f6800d225a0a041bb8b511bee10142c184a1096e12fc2f3883d1bf61d3c36a871f0e521a6a31ec39313d20e1489684cf1bee126c24f84a1097e14a46fd863d0ea527a65968393070a133c24d849f094212dc25f8529107a35bc3a983b90c7a35aa4e5c407039a3cc24e3c4ef093d270e848879b221a425c0e681891e86215c6b481cd1386101c0c48f4b2122425c3c9886b225a3ac46fa822d083e443c89c812b0125270e0e68f0e93830fb44dcd0910bd6443440f89b787a226ae2948998933b133c1c24407839a062420383ed12e217ac20a881f0bee3d741b1839309e60e424ccc49d09420d9a203c1cd1332424484b910d0f3617dc7a38bc71792215c6b6800d133a26ac14083770722101c20284b709d6179a4d5cbc9178e0eb41d5838d107a127a4cec415071626e20c9c597032526660c485f71eb9259e2ab849c928712fc1bc41cd8dea081c0e6883387da42442f5824b221a1e6c40f90ef07a2192c324836306ce063c0c5856905e61a644b346ad883e443c0d7838683d7133c24f41cd912606244a181cd03d6081c41990910bd61e2c84b910d0f3620a40fc81f704460c4411682250d5a26642f689c11b5a38c482690bd082a0e1c1e981af899e06ba4ccc207137617b4368899907ce24924ccc22106f212fc65691931a3920ce0c481cd03d63dd410385ed13324244886849d0a521d4c1f383f3133a0de21ecc88b049507ae0f585ed20a107ae1039091212e07e40fb83110446092c877879b221a1e2c2f68fab137608b41128d191c821ab41e08db9138620cc85e41cd92861acc1ec81cd03d61802368c00d00123232356c20707e6016c02c884303160f3c324817905f211740dd81b7101d0db63938725093a12ec25f873b067a1ce42d7849e83d7081c848909703ee08b40fc82c9049643bc1ed91e50bd620a43cd910d124a215c1f381eb06d919c6338872086db4244886879b212e215c10381f7045a088c0fc82c9049643bc4dd86ad19de365485e8e1883d7465c4dd86d103d60dd41b88009097e26aa0f5c393136e146c1b684bf13560eec41e818306aa06141a881eb006926de24d8379099e00340048385190d26ae386912d18f6464c647470d994a464c64946d18e4e1cfc24f84cf0da1) (ReplayFast.packedGroup 6 0x1b5434e49af83ee07f485d81988feb249c3fa467f849e008c419426f801e19fc1378375123311d48bd4833924e020c00787f5833207f4845424f8bda093a24ac20d21150fa606f8e82862f0fcc1f68d9485b30fcc1f68d74849f17e418b402381060b6401185f307d217b48328fab045a390424a90510bd6207c1a983930736346400381e700720324127449581060fa416c80230bda4194848910d001e24644f5442da12217ac886882910490fa611180230be60b641f4842d09ae12543fa84d70bd620a41c38415089e388a3fac0e111b515a61f690910bd6443440f87f4849f06640cd8303049d1256116841f118e25c407083f31f1a3b044358d7c885b3e5c116842d1c6e020c00791950929134e07e851909f50fa62f68022873b25c41e985371dd5008e16c822301060e7441990910bd6425c886879b1052207c2b4885707d226bc4e18a0b045a43dc01184151426134c1a983a31b51008e4b883cf13e60e0c61c8da91c5a0f9c00380c9072600fc054803900fa008c0b781e322e527ce4b88d03073e0e0a4e1d04f138625c420f8e3e931f0e8430845698bd6207c839906513e641421f4c11904461bd484885eb221a20a45008a0b045a15a44c783e889a70e641cf8da9217a340a1f4c971079e0f4c1c38c3b186e0fc41f4859109a626524e1c5eb103e413c6db8a1512e2105485e45698bd6207c4149091221a38fc7168b6916ce0fb44b8839906c2270c3a9841b082e15a44cac9950a75282e2fc8a0a942b413c4fa8d16942738fc4f98e2c941717ac40f8f8913e63ea2500d091212e44343cd8857135f17ac40f822320c636bc8248971082a17e47c9822d1c6642f44cc8d0c90670b641ce8833135e27ae78089e981ba3a7a4d7c2d9073a424484b910d0f36215c4d78083001e424488685eb1052209470f912d1b3526be8489097221a1e6c42b85f91f2608b44d749a3a17a3432419c083001e0b641ce883320ca42448868919a33e46546dc8e4107e6245620f83ce9067020c8489097221a1e6c42b8832908f42f466b4833801e17e4419822d232a467c6964833a33e35e23bdd19f1b6d0e761ce88ec885b17ac40f9091221a20cc826439d873a17e418b822d044642442f59097221a1e6c41488570ef6245421680e109aa0e141c38415108e0e641cf8d53217a32ca423cd571dde42f41cd8cb689ab17ac40f88bd1aaa3bac4b88415217a266465a442da122443426b84d109aa22f4423853707a20f4c1f883ed07d230bc618842c908f17ac40f9091221a35547758971108e0e8420a90bd196924562f58829122a24644c783869233424488685eb103e20cc80049159322135c800484787da211c1b0489b9bbe38ac29b90d08ef7424488685eb103e20a41ce85f9062e08b448a889b070a1dec1cc80df1b99245611684d7113720cc715439d8bf20e7418b477b81be374a1cec083044a08b48489097221a1e6c0708857073a226c06f912d1a650e768489097221a1e6c42b83db2106020c2f580e11052003c48a837507ce0f3c3a985290a5a14ac35a81fd041606640d9877b1bbe2d346f08b4b09ae0e1420b839d130a06923bdc00f01be1dea48ac00f0726266c695919f1bbd20b60078919122a20b24cdc4d7070920b60078919105a037c6e7491989ae467c695473b801e105433383cf07a60f9c29483790e4e1c7c16483010b0a07e439d81fd0d4e067244dc00f23290b662f882d890670fb43fac5750ea50b6611182d90bee41cc84885eb212e44343cd881f0bfe3eac1168e410fea41444b8841506a60e8468c90bd10ae36e23fac2d90bee17fc7d5822d1c8242443cd910d212e088c041800f0fea1d4c1e78529082a215c35a89191b711fd61f9912d1b710b6611180830bee17fc18b822d11361fd441982d9212217ac84b910d0f36207c3a983cf10ae14dc20a8f051de2356485e8cb913330e841a942d985b2378a4a0d10d07a120ce1f983ed1c620e8c6d647f58bfe020c3fa8833001e424484b910d0f3603843a983cf10ae14a420a8d590d6a246687290bd019607f40cc819d122f0af40f8489b8bee08b471180450106424484b910d0f36215c001800b1b3d20ce1f980e112311fd60708de28cff003c33f826f04d606623bdc86b0006011468f41e583ca1c86141819a8c7b20dc85f90a48b8b11dc2e243af87e60fb46ba8dff0747002c853436d895e42920e6c20d00b106263bd883e81070e8c0e685eb103e4244886808303120db41d783cf0ea61074294863d1e810ebe0e683a30bd620a4848910d010606241b683ed13d23d021d1c1cd2122202c886909701060db41d181f7041a0ebc2e3c3cf0c82197a1d1c1cd21221e6c886808306da08cc2e383cf1342107410683a28b8f0fcc0e682330bd620a4848910d010606241b685c7225a27a46b245c793d237ca1d7c41d08460e8e6f9912d1ac9020e2ff8189212244340418753050314a4847408385020734848880b212e0db41f68f11045e07dc320865f0842108c2e383ed17722eec1f983db0f2e0dec3fa86d70c1a0e8c0418cc2850307341b6891705021ffc2f88f36850307348489097122e07dc106880b03120db432683e70c82197c32e842108460f343ad889b050217c41b6912d1ad60db40c4912d165e2cac596835d039a0f6c3cb837b07961fd427e86d70e42183c1d589ea8503)) (q (ReplayFast.packedGroup 6 0x4232127c59303ee192c324856d04aa116c29d82f514f6217a112c0cb010640d484885eb212e44343cd881f10ae08940058007001e32344cc8dac844b020c01180cb206a424484b910d0f36215c12587950bd6207c11281f903f607f40ce819904ea093c1e783d10a5210541118d9f092a40244cc8cf903b242f47bf822d1c4512566cf84950bfe405c20f912d1c45093e125879507b61e5c12742258106008c06590352122425c886879b04961e541ed91e50f2e0b2412783d10a52089435a903d03fa19fc0ce424f87da0f9c12790088c8b424484b910d0f36215a24ac49d094212fc34f8fb31b8608b48968e46858b133c14ac4a10935093e4658379097e40f2100c4a10d41032e2f680230106032c12782010016001c14a90910bd60f6c84b910d0f3620a440f90830f2e215c2fb85f90eba1b6214ac083000e002c06585f7052a0fb484885eb212e44343cd881f10ae0d8c645839b1b610a5624a8daa8403093c01180830402424484b81fb0fea0b24848910d212e1e6c42b83db23ca17ac40f80cb0bee17e416283ed07a214a439387250e7e1ca414a8644844b1b541124295893e127426784a10d8a18141b042258e4e1c9439f87290d8a1a6c26784a10931082e2ab849e840308941278023019642441ed9097221a1e6c84181f703f6080410582c9200e0fb44b883d10a521c94394864508b6069c14a82931832203a112c24f0046032c2fb85f91f160fb48489097221a1e6c0fd83d110ae0b2429482250cd21c9a127c0230196020c12790910bd60f6c84b910d0f3620a440f90830f2e215c36487510016001c2fb875d8eba0fb44cc83630732321a3aecc851b4e07041cf89cb03491d46364822d212244342f5881f0ce21d423acc1fd11a91d460659091221a425c3cd88571c32429c6ca46c9a122443484b879b10ae17ac40f80cb01061b2400580070bf21b666ba899919011b26848910d212e1e6c42b83db23ca17ac40f82230196020c36485f70bf20b141f6897107a2105429486d90e7e127c24e84cf09421b141b086d507323e62162c5eb10520b140018d75007e37fa39dc349069e0a22364d091221a425c3cd8857044617dc2fc873b1eea0fb44b883d1082a14a435a86d903fa1d440ce82850d9246548cf8d248e771cec4b8841f1eed1cee2f58829058b1ab47c3424f8046093c11685f70196020c84885eb212e44343cd881f10ae0b1400580071b6236ac4fa8c8a858b424484b910d0f36215c2f5881f01960b1236cc66f10ba1c7a364c2db0cff1fec24e42c5858a19c61f689b6858b36ac8538e2e849f088c01180cb049d08962f5881f1f163e546bd8971083e10541128e0485070374736426f8aae423a127c5f70bf23e2c7ca8971083e42442f584151c0a425c886879b103e215c6bd8225a17a27d466c40cb844a032c41942258196020c112909107b6093c84b910d0f2e19a40fb81fb11b225f2112c5f91ef9032e11180830bf217dc00a800f06ba1acc84885eb07b6425c886879b10521e5c8f288570e76093c1168225058a07f41058199033a09bc337873f0ea20a0c4b088d9079e1d4c2948593093e133c36286c90ebe1b6436b86d501960e1420b839f0eba19142b68985163a2dbc85e8b42858b088c127822d0106424488690970e761e6c42b80150d6607e416486710e9e1d443ac89610cfe0b141418e25225a3682162c00f033a099c162821d13ca3682162c00f033a099c10a912d16b60b1471240cb93360af41418db51c7242f487280cb03e1266e007819d04ce266c10e8db513cb1cc44f2499b801e06741338215225a38e45b082c5897e0d6c16286ae92c338848968d9c8eb3020c8489097045a44343cd8857002a003c359819903360a0c3ac867f1b420c0c0078213225a2dc41ad919f124f0afc15a817501f91d66007863f1a5e46546ab80dd1a8518fe8968e20849f020c848910d212e1cec3cd885704961e541ed87970bd620a42fc85f7001e1acc49381fd033206740d9826f04ea19bc141824f0eb21b5434e863f0c1d249e0419091221a425c39d879b10ae17ac41485f90bee003c35981f9059219c4127867f0eb212fc14186b10e3a12723accf991afe20948968e088cff092c3ca83db0f2e42443cd90970106232c4b090ea850712fc1418757093a1d6438e86a8849f3e546bd8825225a3812011c023049e40b2011c5ed0cfe008c4938083049e266c2f5881f2122425c886879b10ae1b4401181f703fa06624cdc083001e19fc01187f48cff17b433f48d19a8212bc6dd467f8cfe093c2fc85eb103e3ea47c483ed0bee244c7c946d18016001c6db8c89133236a233fc083001e093c011867f212217ac2f89097221a1e6c41481f710ae07f44cd8199104a076c368467f8106003c12780230cfe07f41068199033a06cc15e90910bd60f6c84b910d10521e5c0fd82c90bee266c41280150bf21cec7d48bdd1af2380c468803f0ea614a43928727060e19a43a880ad01960d6a4cdc5f91f2519fe011908a849f093c476460b8be63e5a127c5ed0cfe093c011860a8ff71a9c392460b89ae1bd484885eb07b643fc84b8829210647940fb81fb13360e1c07081a70402082c20d829505260b543fd87b111ba1d24362875f0c16306432c49eb8016369c4408d3c938707f449381988cff19fc2fb85eb103e40044408e828d3b) (q (ReplayFast.packedGroup 6 0x225251ec5570271255e4948959024a255a51cc4970ab928de0528a358ef21ed2519c1b30c2528c629a90e8917f0ac428886e105ea29ec45f4a2f8382068a516c00f033128ae16981fa8bbf01142ef4a298d0e17aa27cc4f9053d289e29c82d3224d289631785390d0643a2511c88b106d28861068188943f081c1f68bca8bb300142ec495f92be429250ec3ef21cd286e8b28768942f1d8c3438358942b1dd412543d987b2192a509c6090315282e3cd864882bf057c1c34a01804e1f324fac0490aaa0f8a4f9c04308020f824f5c41f106527961d1821c9397001c0ec803a9343001c4d049b78f2a092a4d1c1bb034526860ec8198933709e40c64999840a464a4cbc6810bd506263198188932306ec0c58985a25e068a444d11f111106260c483ce92fb0e6438149618aaa423a470c6290bd5235631681f6919720a41c14427884e07ea464c237034522f611781a290eb21d40fc4025804a036a44dc045026e019c054485fa3560d9242ed0b70fd1215e03a91c88c9f193c2f548498c66439a423d1b9031520ce89183ce8fff08bc845477ba1220b4c3bd47f594f623823bdd09703f51d0e1cc8bca8e7f08141434131873204c237bd1c3070504c609883828daf001401c46d182fa1dc43b487790f4e031419a810e8b8f17542e6851f0a3246022bac57b0ac115a600783748a6f0c2410e432d865a05d226ac0330586045a210c67307b21922127c6d50c1d072e0e585f3049d032e8489097221a202c06543af816202ac1cec26501b5093e04181cb0046424484b83af049e25c420e8421045e07dc10685f1073a36ba210c5f11f25093e1d780232122425c041824f1f1208bc0fb820d073a36a21d7c569049e201a1cec00b0fe909ee26b83868397008c13d81cb08420fb44b8841d075e25c420e841507da17ac40f9091044a1e6c8868223134208341ce89990bfe38cc4d18dae8843093c13d9004875f1ffc1cec5ff20c5072e011824f04f617ac40f9091044a1e6c8869097075e072c1f689710ea6105421087ff03f604b477f41cb87b61e5c2f5881f21220894405879b212e020c8278c3b186e3e247168673045e197432f87ff03ee1d0c20e83e707e6072c0fe8da90da21b5c01f839c875f008c127827b0bd6207c84882250f36443426a83af07da25c420a841d08421ffc83143afa122202c8278f89075e19cc11790b489ab008c127827b0bd6207c84882250f36443484b808306f60ebc1f68971082a10843ff81f7041a1b443bd442187da088c11789a11c063ea41068999108e35e21d7c3db0f2e17ac40f9091044a202c3cd90970106413c61d8c371f1238b4339822f008a197c3ff81f708420f9c1f981cb03fa36a436886d7073b01f430780c90382340a13dc24f04f60ebc0119091044a44342ba820d0bfe0e741e78753083a14dc44d88bd09aa088c3ff439d8bd620a4848910d073a0fb42e3439d8d920e722bac023212244343cd909703ee26841f685ff0aea171e20e88c88aeb0f4c29b8ed8875f09ec01185eb103e20a4848879b221a425c1278083075e171c2ba83f30d9227aa2e3c5ff04f50ebe0119091101644342ff83af0dee171c20e885707da400237bc5ff075e008c848880b221a020c11186f7079e10748008023212208944c88e1a8def0fb437b841d20011bde32083ed03fa0f4c32d85290e7e00540ce81990e4e0af40ea8c0905ad1b2626b89a6875f04640119091044a202c3cd910d212e07dc0fc822313420b241f683af083a1bda2bac3cf083a27ac10689a103ed0ebe1e985290e4e1cfc32d8673232a38ba13dc02307b6420c1278083030e1bd41d78575045e069c13d80e10ffe3b8213dd091212e08bc0fb880b07da19044cb827a8aeb17ac40f80e11d72220472543af8046424484b824f01061b2400583af045e07dc106897e875f17ac40f9091044a44341d78753106608342ba8d748d93093c42486c890af1ffc80a4849804608bc3fa80828d93008c8488225010620cc10686c9000520ce84882250f36443484b81f7075e2682416c41d079d1d763c7883e8d6b146408b424f804642441128083001e000c127820d0d921d7435a46c980820114694424f8106003c001802321221e6c886909703ee26841f9824f0d921d7601f8d5101c2366a364d091044a1ad670f86ad81c2037c6e3424f8046424484b81f7045e0104127460b919e45da2b6c6730c1a1adc32d424f804642443cd910d212e07dc4d083f3044a17ac42488290106011412785ff1a49093e1f98045105a34b2112c80b221a425c21182330197171c0fb4023810615b4007800b044a180c065802308fe1bd484885eb0f16443440f86711b5a3a4c10683f3215a093a2b6c2250be217cc04180cb004642442f59097221a1e6c40f88570c161d442b6875d07a214a435a81fd0332079c364456d8046032c11285f12122425c886879b10ae17cc2b6860b8bd620a4356860a8d93405c8048cf907360d4c804456d810608943a886030196008c2f8856d00061b2401f86c48d5b35f400186ad007e381a3aec3f307da36b48538e308ea308b43fa46d987a2049402d46c981ba3512362c0dd1ba919fe06e8e968adb17ac4149091221a11fc37a824f0ada3bdc6ac8825225a378a2b6d195233e15b2127c79b221a425c10683f3079e093c1e8456d9a621ab46d94495841a) (ReplayFast.packedGroup 6 0x10c1fe835b085e0f82459c43907f901e603c88b3010129261d08a4896af46ac2b24a49839229225a2c3991689298e1cc863110bd22be4578ac494c3144c26647198e561c624b2c18f12c7192c4a3c79b0f95100e31682aa87fb0ff4201494594c201f2495cb4f10f904ae4a2812b125604944b2412b8256251a4a2c94514c6047c4b1496f8c4a0e6c4b74b418c562d025aac62107da06f25a9c53921d12d46020813c969f175c2ee84cc8e9b1d3438f46438c46190a5a4c49b1692127a5a6c6210bd52d2e0c68a4b949638925a4c57b09992d1e2bf86f8968b0e6c65048818c4a46ac4404b43845e268a5a0c6331c252cfe1699080967b0e6c1b24b3383720692598c63307a52cbe021843107fa0f82596c4e509352cae11181a296530e6c8e34a4b84f2372a40ec55314ce19c653483e48c77147424d46398c4a19c231bc6430c6e0d9c410881d0f9e1e8431c818e8c6f18ec31b8a4a8c871e7c15587bb0f421f3c3508643031d2c9e31289c0891312248744b238c4a0fb43dd4b218732217a4a0c94110352c7e4ce849a963b037c6e5440388060d6a58dc55f02352c3631987508ceb05ec33a4acd8c422b32585c17b161524b60bd892c8f2318ac3c844218c421082265c51f099529063108a40884f18c421340238c66008a065c6250195072e31281ca92e318944b8487d808221f24a5c17b1295130e22c84c294f30eac53c4a9195220f8234ec6810d391a7e340869e844b189411240838c4a020a421c625108503e63af80f894cb189453247dd88ae1f7255cc511161907be2bc8ab883db07bc1a781ec95a70ef45694ad780862b5a58cc20d14b92c5e31983ce94af0b1c52b4a5b8b12296a26ac52309a91aee35d86128acb0e841b245638aca172c2b14b1590161f52589c50d0c0a1b82588c25505e9098e13183270352090a586c2b10dc12c2e28882b118952c268bb915f04fd251e08e8946960b092c3ca86a09607010c1f14aff840a22623ffc62d0ffd2bf63e1816291af1fe446b4a178c52285a57dc4f5093d2be6278849e95ef11041f24af58d8e198233ac5110ce92bce25f849c95e31cdc2fa870a95df218c3be81628f631ef43d882d493cf005c4f34abd83ce066232ec77f0cb91d0e0dd87429437188c55e411b82fe060409d811b172524c62118233031124b61588511230d046e496812d023524b608d817f030224c4091892c8dc7230437149318252046e498811a92d3199433e4931824205fc0c081271261252e3af82b10a22286c370461d8c3a45ea08dc17f12d2060408d894a95db03740708e6095d716040aa4ae98b0229824bac205031505f61cc897480af05e40be805695cf0afc572c51f022d2b8e119862d0cbd2b862f68738898714042cc85c889831304261835a8f23108c11b87908c7318e43504adf87c611ac1f2437380120dca55dc20d07e62aea56ec7970f912b6e00091a095b318b42f548ab801a22aa56bc40107bd212e2e685cf10960e4256ac3ad06ed29a62358a53093e29a424e4ad3896e0dda568c62104952b3e2728498959b424440591749597083c0c544f986a205fc1a1818301fa13e407f4ac98c5243fa563c393006d2b163958683095e09e43504985837226144dd4ac3a25e062a560c39b03722f2a49dc17f030624ea55fc6e50d552af6395868307b12aee3a9863321ad0c762d1831d02c92ae617c872e956f042c0a640f1a17e43bc1b280f103192a562388a94955b0e8436a8365155a184a51cc57b0b4a28e255ac04502d2087e05c81370b02056210dc21b0692087a416c62b10592ace12f846905e92ac628a84fa86470c8c0ba84ef0b56127a109c213042a0b92557c3ed0b812ab640f88869557011c21d83e095530fbc6c24aa788820f82552c46f0cf52a5e54b8aa39546108c21490109547408c20f901695430cbc2db8174953f15fc37e4a9d88e2036a54dc1d7057e065a54cc6fd0d612a5e7118e1b083a387254ac265013e035a549c5210a3a1d5a548c00f06f20f8c2b4851b0b4e15ec236835a94ff169453f4a8f8ce61922546c3ef06c5257e1f7895e8b17162c0ac4a8b8b0e056215ec19d057a0662544c00703b21042543d0150736401a542c58306b510460cc83030335103620885d708192a0e1cd836283bb07740d84a6b94d6184a540c553093d29fe28a833294fb108c1e94a7987fe0eb41ad479187a61e440494a77882a02cc0564a75895e0d92539c1850306001c0ec803494e30b7409b4a6f8f9226ea536c3990c220e0c535c829110d29a628985ad06b5041e84e878321060e1400f81a5099e041c148810294cf154c1f14a6587da0f3a35dd083213a0e1435d81a494c30c240aa4a5f8a2e1bc2366c4f509350cae2d7832b0d9a1c2a52ec62703ed296e18586fc94b3145429181028997045c11084cb099a13d42bd849e821729f40854879841a073443c81f694af14943794a558aa61272529c57d0b0612724b6c08100f609a406c4015802a25b243ec01510f920f600a883c85af005416b4333802a0cca0e9c01503a5179e00a916a86b700542f342e5802a0d6a171c2d31c990a36171833d05c90a2e1468347051529463618660949f241c1c14a4d87ce10541f0435986b21982457c81f115d292e35091bb116129265308364948f10541c14a458c221d643244a4388760f92520c3db0f2e)))) (q (q (ReplayFast.packedGroup 6 0x13e40f880c3181923f610383d891df0b7c08d817f03020d2c1a182db11de04e2479cc9522710b7e294817f03062fbc47882df182218cc47e88f316b624a407f42df8aaa156416f4929899e24ec0d58c0c91fb305c06f8b7a91e7011451e48ef86960d0c02482da91d70dbc24e40c3830a05fc0c1800701fa03fc01a8291099e079c06148e98382290216fc2df02fe06041a5834314e20b74024813685bf174c16f48e7897e1b32046c3f3045a288202ac3f3041a286a029c18502fe23ac02988e700aa23bc04688f291cf06140bf818111d20234473405382fe0604029808900a224a2475c8eb00a224ba475c185030223f402a88ea958f1a1c61949e5958e322c1a5835513c932760228138991b08cc50b47ad884608cc3d64ac7958e3232643c63303ed2b1e0fe817f03062fbc6088b5b0c6603fc2678c87044607dc3f2909d158e20246064ac786960d545634c8796b6322c6438a73161e0d2c1aa85f318361b7c6068ac792762b1a36fc5e10ba617941bd839f08960f1c36f4c87991a0d440bf834b06aa0d0c0c180fd01fe0a7c27a8ac7990e0872061c351030a0d540c181b303e22b1c0614c95a10a2622497c17f030224f4043892e991b0d54645834b043a002c0014a718ba60d2c2ed834305ba156c08d4a3d82fe06041a58343147a29c2643c5d30bb601046434c8b86960d5410c49b18c5a26c242ec85d03ed32261168990990f15746424b93853a13ea4aec429070d1b7e0c2817f0dbd242611681a291e32dec06e8b928dbf257436f8909011a23c236fc18502fe1b7a642c5e10ba605fc1a585e50686046c43e82da990308bc20e818893e306140c189f098ff1d0432d4a9395261bc263dc399238d31e61f790c28c771bc452f863a953f1bec54f84bd0df931de2c2871e8787146428f849a84db09b406d438988da074c1c483c3078e00248bc4c7585a63ab2639c5130b0a0d6a194c329020531c61ba84c6879b0f342b587670f8e14f23fac65305ea1fd43a448d791ae0b52637c477082531b6240853a81e311f4078453784ce14da635c4f5041531a6182815895170c1454544bd897a1272536c1bb026219045364bdd97ba07da633c57b0b520d6a632c1b92261318e007819a87ab15f41ea856098c315f42b0478187f62d3a3b1c77f0ec509c617482a70cb103c613880d6803f1e040dc80f1003d19c633883e298bf15ec28985a506b5316662c837698bb0fbc1e84c5b8dda149408180ff06520a7a62cc37914fe127262bc5a706b52a161bb83750a262a1262ac40106e9314e7ea82371ecd3146107818e989f08b411b8fc6989b16d42284c4b845e44842014c1d8082307243cc62710f10c6e318831a945718c4515427d801209f25e4c04917912e760248b9c989300140648038988f099c185821c988b0bf416d4c438f8a1592423c1bb108d31060f38c3f800e066a41dd17510760e0a57fc62d15fd30f6724862b1c7930ee37286a88e33188c38c4c398e821c5261bc62b0c5e4102015c1bb005530d60d988c898671d042134c318c6618ac7e34c2f845a3902197c32f0e7130b60ed8198985730ac7f786291fd930ae318862d20f52c6e11981fa944f08bc51342df8686176c1a582df1635251e4a3818a984f0b4c89c4c258c4241c2355c6e5183e1aac2c284c6973709d45cd4a459116191a369c62114890a8636982a0948b19cc5224c1f8dca1aba4d7c22f135d30761fe835b0a8e0f7a60acfcb0d0e3f32605ce290d063892602c3250e71300e2c4841298031ac435482c114bd2ffe0fe89a097fb0e4c1c84bfb9d221a1c7474bf99e7a1a1c79f4bf7a0621a048174bf59c4e1a1c7144bf39f0a1a1c7c14beb9dce2fa63438ee897cf40fc343904097cb18948624be384f21a7a5f0c689204d284e1fb820f14252f7e17d828897bb264c3244bdb8c4245d258ac20703ed29963108b148c7b18f45324add95ba2252459c62511652f661ad883d097a12625ebc7b910a52f4e221843506b52f46315842321bd2f3e31585ea979315641f14bc7841e2f161fb8143176e0d9a5e1c68b20392f065058366977b189c7e041cb88fe1a240e545c1884617023f7c0c900f515163f7854f0a8a2d7a561c1bb045e2b0a459c62717791fbe1f288b307c510ae3f7842a977f0fcc857875d07a106ae20f81ab10112c563398b14977b18847f242f785ee08e25ddd0c11225291e52390bc977308345d04bb7930e016a5dac20f23752ea65d48e769763105412c4baf87ee083c02d4bad837625d25d5c20d21592b0e56189a29753083c8c94b9f973e092a5d3c4a9094e351a5ccc39317312e961fb89129747083c6b84ba18c4e07e25cfd0bf122518de25782790c6d190e25782790d06190a5cec55907c91bde1cd86f697371ca44b24b99816600e25cac4b909312e46119842910812e3e3c98092971b081c8c94b8b8c42189c7ea4b898d0a40da5c3c6851d192e1631086271f8d1bde37b8a8297071a248064b8187360e0a5bfc3a103922f2a4f8c03713e200d2509c5eb2122092c40f879b21de284c1b14947928e19225bac68b1c512dce3428f3a96e31a147124b6f873629d25b6c7cf13352dae2e585d70891282e505881a96d30e6c09a4b158cbe2c544d14a13942619225b3c39921de42fc3ba818b122619043084b658a26131a5b1c3e70f752d862d3857496bf) (q (ReplayFast.packedGroup 6 0x1bbe0b187bd227e47ac3af81790296131c37787650a1a14444e8891b06d2045c4e9802f00a223d2377c45908ae27441b489d288331d7c2c7817902e205ac2d585b70b6a16c407889db13c627544ec856f062a1c3c28186b71bd23c2c3a385fb11c63bf420c886e858f1a8c377417586160c0418389cf0626058c3de913f0efa47ac2ee84550bae0c3449a817905ce15dc0a5805111ea11f423d847113ba27444ea876109861d944ec850d0a1e277c48d86a3058e03ce27a84c881e30474092895513b603be2d5817480e30b9c3de913f029601343be91eb06160c1c07984a101da0d1c1a48a95022e00bc01089d10a0e2f642e4876113ba11f4078919501de1624038841297b30c2c183834908aa117c23289d313ba2e5e2c4891912b6104a54ac5dd0a4a148c28c80db13be27444ec802d0ebe25dc26182af13aa196454a8251137924764e78313023a058a47cc45f0ece44fc0a5804d00a2035c47a40ef81da03cc4e987bd23d644fc0a5804d01b600bc1b989d108be0d7c2838b970ec903b6076891b01de275a076c0f301da24720bbc33711f2352a043c08704a603120b3c17708ba02242d0816697ab2b6c8ca4bd38b0611cc1ad42c78a4a0b1c3774a5f8d861d1a0bdc17b0a2221ba365c6cb0b5e297a47fc46911fd2ece5d98207041e36225d9cd65041a3c82038c4a1072600248ec807092d711ac4b54a5f95c2297a5bdc4ed093d2dde275908f0b5603fa5b0c237045e385a518c68b1461251e315820f07e619cc4a34b5f896e0d6a5a8c20d10861c140fc4add83922b7444b4a87880223ba508c41d045e449a503c1a7210a321a4fec47104d927ee06e8e5a93f311b41ad49f79f5e072478b49ef995627b606f8cf493cf33bc1cc8cf092f32a1c4acc39f074240024abc2070311174628d85d086530ca40ba490591063cd2428c8510291240e13c8d3892033a2413c903691f3083475548f79b4a0b4c6a847fd9ac60fb46b343cd8c9a1d2209bc169026d0cde10782071a9d0aa62c984570799006e27e85dd02f6133c00d80ed01de276c4e789d713ba1644092851d0ec217244ef87b923660ac40a5804d11f200a200dc4fd0bba0aa4009801b142227dc3b080d901b60134402859d0b32256404e8a068037004c27e85dd02f6164400d87fd0b9201343dc80db032a279c47b401b802617743b089ef13f6049400d801712f2240c5bb8b5104d90aa627e817b1202164415485c90ec20cdc4f7812502c10aa63dc91b3032a043c15489ce920313f42e6817b13da276c4fc8a1105521d840b0810f023204743d491b312ae1de42618175140e021404e890111ff097c06248f98026036c47f88f913ee15bc2c8890501f203b44e8801711e924164fe8017120927de4fc8017120123e64fb89fb08d223e24fbc01708ca240a47fc9f7002e23fa5adc5a7109526b62d3857b096e24bc1ad85e7135913e607f81050a3e13e259bc16901fd2c3e102818e95ef12842678c7a957b04e417f82dc8cbb19cc32e83da884f1a1c3a082d3045e109a556ccfb04f232aa553c46b15230ee41ba4a8589362d8424f4a7f897e014a00ac375080a005253cc51309f529ce31386230c4a3faa029c053093529c688e81a294d30704556405380a6316251ec053150928860298c728713014c1c4467180a619c24f8c05318cd27960298c5e92bf014c60e493b80a62f62497c05317a515160298544903b014c40e43fd80a60ff2494c05316bd130602984c08427014c109491180a629fa47dc05314d123c60298a7891df014c548401580a6005241ec05310790b5e02982d68667014c19941d380a6074a2f3c0530bcd20ee029919086b7014c1ad42e580a60b923b7c3fb0ede204e00083e08edf0eac38cc3fb06e91b7e0238af68bcb01140b683ae8bc317a44af45db82d2018c2e9c0ff09f30ae408b40af864e02ba1c5c05300120ec4279839107160ddc8478a5308d612dc62b438b87160dd2225c6230bd5102e00491d8879310743d543558d061c621a8c625079d0d2e86a882c8687001c55e42df808e2a9a13ec2050ede25d2131c3ef0ea507c63f4888f03f2192c37f8ad883b71f344dd41858c4220ea0c1c6251025060611b8a1682ff43bc4cd411b87ce15a2061c1b90319014e16f8053190a2cda029c2df02360d2c1a1805305b605fc0c08c9c80a72d6c02981f101860b7c08d82c917de2ecc5878633040a07e43f4878d1149014e0f881db11de27942e9818502fe17940c180fd001209f407f80350896133c1318bef16b630343198053118d07c64778c1083b7176c2f288ef009a102c06189e505be046c0c2817f03020d2c1a18bef05b630446048bb316b604e447d83ef040a00044f88b0e818723bc4f282df023617840c2817f03020d2c2f285db0686076c0618a7305b630446428b0f18122cdc09c804508160fbc0008b5b185a02d41e48c1b07422442061c185030607c4003803503ce030a0f8c17f03020b7c0f8813911e107c6000835083b723bc4f2800f033207c40ed8abd06a323bc16f811b0ba606141a585e506aa0d0c5f782db182232145ea84f9161e465459b844b181a2d6c121841f045a02d448541f191de2794007819905be046c0bf834b0686060c07e8bef05ba0b6c6088c1b232a098c5ad80c30bfa29cc6148b0f0dbe303449d81cb182d030e1a8835517aa) (ReplayFast.packedGroup 6 0xc2c18089cf061a24d4019802911ea00c41ad841901e2052c02889d301f201342c789db0e1e042c29e83cb03c1042e1858301060e273c18a834910c61fcc51f88e311fe1d244ee864d0cf903e6026835b0b1e042c4aa85ab0b6e16c44ed89e313b20c5438780f910c604ae3fc82d482170d6c2c78313011227540e9883b0b4e27644f189db0e1e2bbc07cc53b0a7a12041e5875513ad03c64e7893506b610642c787af22c247ac3d180f101f20f144aa40f98b1e16ac2db85b513b6278c4ea831509bd03c63d787a323d645843dc89cf126a10642c7817908c6276422d89550b5616dc2da89db13c627543ad83150e1e1d1c22e853b09a21722018c307061600a447a8033061a24d418089cf05ce0d2419e84fd0a42148c2df89df12360ac40788085006243c4087804d00a21ea44e9877911fe27748bd83bd082503c605f810b029102fe08c80f080630c1c1858523123614844ef82b10a2a276418689350b7e173418089cf05ce00c402880bf13a604ac0a481950232276c07c85990b3627544f1871d07a902064aa89bd014e2752018c523123614844ef82b10b7e13f455b4029861a0c2c18389350602273c1738349067a020448d802909fa148428a85bf13be276415880310026036c026814d02571ecc3d3819080630ac43af816121e2046408e804d01e2255406d809b006226f44bb831104a22c2a014c3070616020448d8033061a24d418082e706920d6c014825d01b60214009803112ee0ab4230812b01d911864e78935083205840a485050f5e27648f584628833047409289550b56276a095c30b060e0d2401480db006225dc019835b0102246c1a3812b083213341b4822113a61bcc4ef875f0a2211fc2c7830d06160c1c49a81790602273c1a486f922f61bd42a589dd13b61184092899488330c1c1808033061a0c2c49a89cf068e0b9c1a4833d0e621a8c20c89de82570ab4019835b0b1e0c2c1838349098e45fc1b482210d1a1a8c4e9917b13be27743af86070a2211840bd86e2805300cc1ad83070616020448d804d0256004c01880c912ee0ab4198830b060e0b9c18689350602273c19e80f102961ebc3d991eb0f4e14bc4aa85b113b21414014452f8b1e0c2c1808307139e0f161898162825700cc183830b061a0c041a382e70692036401f808506b624d4001912d00d20f1422189d30b62169427584630256131c3de913f0b65110e22183c488c7163c4e785b10b4a2554095845b86260592221c443109502061a3852308b500ce186830b060e24d418089cf068e0b9c1a485d50b121ccc2c2857f13a6276c09285b30f661ed489f87a70ef21bbc019845b139e24d44ed812513ae274c48d846301b6036401f8081001a04f472783c507da394421d83de88c7004c018861912ed00ce49a89d30dde273c4ed812513ae05e403f88f500a2118c019891b1a663524592850b0ece14bc2988d4113ea34fa019c033022d1efe27984988067004c01980c704b625da377c0ed022e1354009802f12ee23d4028846304b6031a2d9c14b0292014407688f508b700bc08b407180be0c2c183817502ce275418089cf06260c3449a811d02f20b9c3de87c3227e238c0a581490b66116c4e885bf06b616242c289d313ae014403888f48b7f146c29180ec88b70b9c02f830b06020c1c4e7830d126a04743de913f029601343be817502ce27543af8179069214342e4846708be119447a89d313ba035c2c4867d0882103a02fc30b060e05d40b389d50602273c189830d126a04741a485670b7e15cc2bb856f13ae274c4ed85a706b6147c28d891b13a20ac40b187bf0f4e00a4009801711ea036c034805e82eb0c2c1808307139e0c4c1868935023a0cf42e785dd02ea15dc2b789d313b60ccc23b847508d6274447a89dd13aa181404481650f8229ec559864d0ca6278c38e873682eb11541858301060e273c1868935023a1d7c0bc8457123a47ac3b2850d13a211cc0ba89d288af1d7c0bc89d70a1227c20b3c30b06020c1c4e78313061a24d408e875f02f20b9c1a4845713b2116c0b387af227e45848f587a302ca021404488f501b2004c37789d70a1208443b3891b08b200bc4e846ef86160c0418389cf06260c3449a811d13ca28844ed85af13c6137e3878749084614f222dc3070616115c4ec830d126a15cc54a851313ad059e183830b0602273c189830d126a04743af817905ce052422d89d70a122474038816711e9116e183830b08ae276418089cf06260c3449a811d068e0b9c2c28513144213bc377445786160c0418389cf06260c3449a811d0ebe05e417383490a06058c3de91eb0efa44fc26f814b09861d9402689d108ba116c22b88f513ba274c06d8b970b121fb226fc30706160c3449a8301139e047418981630f7e1f6c281833d0ae615bc4eb89db152a173428d89d106fa137c35986b713c61c743854a9586160c1c18689350ade276c2b3835b06160c0418389cf06260c3449a811d0b4a16a44ec89e30d6e2a543a58afd11c52a56185830706922a524f8c76523d6247220cc35b0b1e10644aa811d0626058c3df87c30fb6238c2d989d517b211fc27789d9093e140c26e89f10d6e278a2d9c58f0b66169c2d689e313b6276438786b70e8d2f661ad858f02c61f0c47186ef0ade276c4f289f113b2278c35b874b152b1934329867d13b9))) (q (ReplayFast.packedGroup 6 0x14944ec891b00361c7438586e70df1022618583070112275c27e809f13c6020401489d100e22774232803301e20c3449a8179067a277c30280f910de1d9446088a70f4604244ec810b0e6e1c2c32686b305ea0cd4370410b861a0c2c18389350602273c37a871d13b604946364109861a0c2c1838109126903e618583070052274403889dd13be1814044809f13c60204019830d126a03e44ec81098a3203b474440f986160c1c4e889df0c0a0c3449a817905ce0cf426785910b32167429389db13aa255438e87370cda26f412a918901ea2732044c30b060e027c4f1802913a201c44ee846500660cf4510851d0112147c4ec89df0e3a246c30287370e16193435988bf129609542cc89bd0cda275204fc30b060e01c44ee803300522744085835b013e14744ef860501f1027e019810b06b60c2c183802913a201c44ee846501e20c3449a82e7069204244ef8605013d042627e81790a2e14944ec891b01da166c3b488050f4e01340848013002e036c47a40818bda0c2c183802913a201c44ee8465006603c4186893502f20c044e782e7067a043c4ef814d13c60c54085835b09fa1bac28b85250a3a1be44ec80ed0dea166c43785c911c61ee43a481490ca6195408e8081017d042e078830b060e00a44e8830d126a0c044e782e7069216242c2857f13a6275c4ed85070215053619e87370e721ccc374835a821f17b4301830b060e00cc19e809f13c617bc39c409f86160c1c01489d10a1a00cc078830d126a0c044e782e70692027c1ad85890afe274c08589da813f0c2c18380f90602273c18a802913a2143403889dd08ca03c4186893502f20b9c1a4833d0baa04ac4ec8519123603b4087859f0b4627544aa80fb139a1ae44968ab904be095445c88f5137a44fc04f80bf0291043e15881790ed219d440287a704be013408788f50026036a095c59b0d6e21bc47188c10e8e1b6c37a868d0df103e618583070052274403889dd08ca00cc2c28a2106b6276428f859b0d6e252c48d40d78c9a0c2c183802913a201c44ee8465006603c418689350602273c1a382e706920d6c2c4858513a6275c1af85070216278c33689bd1622229c3db87f1032a0ea40768013022d022618583070052274403889dd08ca00cc186893506020b9c1a4833d1442276428f801b1235021e4eb850708ca05e4092859310de172445387b90e7a2acc0ca814b12ee23d4076804d005a09b2038c30b060e01c44f1866301ad01c618583070112277c0198301139e0d2418a80f906b645ec33e86030c9a01c4510851f13b2246c2cd86b72282262c55c407186920c2c183808713a619f4326917b0c0600cc07c835b0602273c18a802913a202244ef850d01e20c3449a817900e22764293859b0d6e460c8a0845908ce237c4ea88f522ca1b841578977005a27f406c803f00d2000a038c30b060e275c18089cf062a0c3449a82e70a32246c076812b0d72273407d8955023a168c038821102ca004c00b8085076e23d2095c315157222dc45c9161227e1d2c0ca814d13aa276c026896a810f00cc07c835b010e0c2c183808913be00a44e8830d126a0f9c09585a30b3625544ec8a210a32275c076835f01f6273435c83711d2904ae18583070052274422f80330602273c18a808913be1434078830d126a05e43b2916101ae19348a086b70d7227644e68a2108ae03ec4aa410b88be05e4092870f0552165447c89d50b9202143dc877d08b6052c4aa8051013a23d207cc30b06020c1c4e783150052274404489df0a1a03c4186893502f20d242c4857f13a619f44ed845f0c9a1c3c2ca8920810f17bc04340d7869219f2044c615010f0d248bd4033860e0c2c18089cf061a24d420c85cd0b1e172c01489d102f20b9c1a4803311ea021c4aa83130112239406b80f10b92116423289d513ba20ec2d389e313b619f438783cc81e30c1c18583490ec21d7c4ee89df0c2a45ea06bc5cd0b1e0c2c1808307139e0d1c283850d0a02275c4ef89d9058e16942d786b313b6278c387874681130b9c1a487b90efa052c22d804d010a035a043c41902f203c2019c30706160c044e7830d126a106401489d102f20d1c17384670066021c48d850f01122554078c5ab0b6e16d42d889db13c627544ec870f0eb60c5409584c2811317342c785cb062603c404489d51076278c3ad91e881e305943e091eb0ef21d9419c80c4810f0c341858307126a0c044e7802913a20d1c01984670b1e05e41a480f112aa247404387c100e21de44ef88ff018a277412d861d12ed03c62c785ab0b6e16c407a89db13c627644e6870f0eb60c54280886714bd021e23385cd0b1e172c0bc8089123a27548f5883b0b5a278c4ec875b0a021d92019c5cd0063004c00b8117123500a6186830b060e24d418089cf068e0b9c019802911ea00c41ad841901e205240a5804d00a2274c0438013022e1fb4076408785ce0c1c1858301139e0c3449a8033005223d4018835b083203c40a5805113a603e42c783490216278c2db883b12aa2754189816508ba1f043bc88ff010e27744b489bc82170b9c183830b0602273c186893502f200cc01488f500620d6c20c80f1029601444e980f90b1e1d6c08585ab0b4e24444aa89d513b20c740b3845d0f8247ac4ef87650ef213fc28288ff13ae246c4ee86a30c36295a085c2e7060e) (q (ReplayFast.packedGroup 6 0x278c4ec89db12aa1c7436580fb0e16277c4e686b3054a2c4a019c2e7061a0c2c18389350052275c2b983010036017c19e89cf006202fc0a487b30fb20d1c00b807108de11d44ea89d30b3e164c1af89e313b612d438e868d168d00c619e82e7068e0c34183830b0602273c00d802900be005c2de85cf08aa175c49a8179010a00c44ea859f0b32164c4f189d913b61c74365832b0e6e277c4e6864d054a0c3c01989dd08ea19944e982df137a01442b082530232051a019c25f0c0a203a018c46b08de274c4ee8051146e04ba00bc93500e2275c2b985dd0066045c48d80310ec22c1c4ee801708f22742018c5dd08aa05e440285c900a21ee44e9814908e602fc4e8808500621b42019c93513ae15cc22a8179002602044ee87610ee217243bc87b911fe00cc0a440818166275c49a847908ea27441b989d300fe0d7c0288d3a80bf02cc19e82e7068e273c49a807113ae15cc2ee845502f203b408b80130102277423c846f08ea27441b989d513a601fc1af808700a22cec02f85c8810303b41a385dd022e004c19e82e7139e01c44eb857308aa05e43b0808100a2274c239846b13a2275404387650ee247ac42a8831123a255407b89d906fa0e9425484da810f16642d0808713b1020612f876113ae15cc2e784550bae05e402f80c70b921e6489f814b0232047409280bf12aa276c07b89d92302166421989d480e3275c2b985dd0b76141c284850b09fe27444ef891b13b211cc236847b08f21b2c4e989d511ea27744f183150ca601c42d9811d010d01c63d787b522c229ec8a08ab30d66180c3784029803617741858307068e00a44ee847908ea2744038850d0a1e277c48d86a3058e132c52b4071861a0c2c1838935003600a44ee847513a615dc23e88f500a211bc4ea807f08f227442ee84550bae05e418089cf068e0b9c19e803100be2114038883506ba0e943ee83f906fa276c20d89d90b92125c580800918e101c619e82e7060e0c2c18089cf061a24d400d84550052277423e88f508ea274c0288577068e177423c89d10062017c23789d50bae05e45a784c70d46277c3af85c90986164c4ec849713b5017e3dc8a3f02960304019c085017d00a600d85dd08aa0c341858307126a05e41a387610052276c2b7803308ee11cc23588f513a227542c9805f13b214041be87690fa600c41d283a706ba18145a786a313bd017e18583070052276c00d803308d627542c9847313a211dc47a8301139e0c3449a81250ade1d842ee85cf08aa175c0bc833d00e2277c286860510de1d9445387a31566193432989e30e6e1bd4398805e80e3006c2ee85d7068e1a8c07982c680670c2c1808307139e0c3449a802913b604942b7801b08aa0b9c4e980330b22164c2cb89d913aa2554238846d11ea2744028825f02961ed43bc80f7018e005c48d403386160c1c4e98301139e0c3449a802913b604942b78761003611540bc82e700e2277c0ba8955006623d40288081029645a44ec4033867a0c1c1858301139e0c3449a801b0b9e1d8401489db0066278c092817908f611c44e889d50a1a0aa437a8af081031d840bc8051029644fc3b380f70a22246a038c30b060e00cc4f1802900360d1c19e86a30d9617742eb849f099100ce1858301060e273c18689350052276c092856f003617742eb8347062a1c3c2ca803313be1a8c16386b30e8e23743e3805f8a7611fc26440338b2a0c2c1808307139e1c3c18a830d126a15bc3b0801b08aa05e40ba89550066238c437817b0a06246c07b89d880671d1c35b86b901022762014c01b0bba175c186830b060e24d418089cf0052277c02f86f50e621c744f1831500e2274c2bb803313b2125c264408181f62732038c45508ee11cc23588f513a2275412f86050b3e1fd202fc30b060e00a44ef801b00e211cc4e8860508ee23d412f846b13aa173c22a830d126a05e418089cf05ce0cf457889e3062a167c3298175101e255415282b100be2732038c30b060e00a44ef801b0b9e175c1868935067a274c2bb8071092e156c2af804915e2278c04085bb0a2205d448d808781ee2552040c3cb092e0c341858307126a274c2bb8761003617742e7845502f2020427d837b085e27542cf86530855020618583070bea0c044e783150052277c00d85dd08aa0c3449a817905ce0d2419e85ef0bfa0f843678389048a27344e889bd054a181432a8255101d01c6185830713be006c2e7833d13b200cc57889e280bf03d448d40338a061d8400d84550bae0c341858307126a05e418089cf062a1adc2cd812b2306181432989d108da2752014c34700361774019401b860e0c2c1868935068e006c2b989d70052277c28e80338d460b1c2f786f280530c2c18083070052278c1868935003615bc4ed857313ae27942bb89d30b8616e42b382e706920cf402f89550b560d6c28d851f123601c401989dc80e30ac44e889d90d6e273c18a8605162624b445b825f04aa458447a89bd2282026c8da4033923217b433e402980360cf41858307061a24d42b789db0b521c74578401b861a0c2c18389350602273c1a382e7067a00a44e8803301e201c44ee8081013e278c00d835b0e66161439a857f0e6e1bcc4ed864d13be181406b808713a9006e1858307013e278c01489d100e227742328033061a24d418082e706920cf42ea80890a2e) (ReplayFast.packedGroup 6 0x27844ef869313ad1976310865c8cdb40f413c8e8a8ccb1a1434590448cc71dfc32f4655840e130a329c4230985170611b8acc8b6317042d88dfe8b83314c11682331f1916de29f835a888708dc2e0437d873e07043cb86ba86d316dc1b4844280d70e641be806a831b07240c644438b9e110a31ac62717b91876340884c89571a34255426d808609b230dc62b219911be0c3846e8c3318bc518461592b2279a2f2c5cf0bc915b617c856c8a3318a428c460b8c4e2c52108c6270421181e3168b908c0b18b458d45e38afa25aa2e4c00d18a90ab62be82ac8b6f146c5e9432f8b6e0cba2e1c62d135d16fe37286a9060e307a201c4030b7b1dcc4d841a3845a107c0d19147162d094610387cd0fd2062c0c781f914ba0a9c12882770622178a295c3ed040e430c852852b1036208484b879b0f9e07e452e864b0316063c188825105de1cbc153860a8b77145c1ad440f841e26ea204c477081e102403483768a3b081c28e459f87ee21e2262c59f098a27922d8c5b11c6116e628a847b06b516ce3628de28b6308bc70645a99c0208bc70745a38c6621722b0c0ab088e1582255c465095612bc80244c58a26125c51c87190989167e24b917e8b37147c081459981ba3a3a2cac4411739164e6d089031ac116460dc858f840a136a2c5c28f031505561a481548aef083c1fb8c808adb07bc2bc88508acf3b2c26b8ecc85b720f424f42438642090c16d4561886e0d6a2aec5af1809153e76f854581be393229ec57d0b4a0d6a158c571056114ee23e8d0503763342298c429191914be21487768a5b0f542a6835a8a4b188454745218aa60f7228ec20d1a4514663438c388a2318a458d82330ec61f92287c3f30841142e3108ad10ce61daa284c233061914160fe83428a030e6444a44ff96de46dc4cd44f7845a1db449144df8aa22b5a26dc8bd210a058208dc393023513463878660899b34e4265c0dd1aa1131e0008a7e898708cc4d886c717b512d610788a48963081c64344818eb6460a23eccc31e8a07047884329865203fa23cc1b903763392237c46f13ee336a237c1b90376346a232ce871d1a129c740446384f21a7c0dd8b6d1161118641c845fa13a269a00ac00d0029117621a83ab0721116e1ad883d138d11661fd835a88af0e6453a426d93e63154884846d04d91156217876e889718842b6442b8aa6423a20cc0471039104627983f989f2126a1eac49f093a0f3e27583cd89760d6a03ec681136e1a7a03dc07b15d201f21e2c46d08f602aa1dbcb4d085207a21d4c39901db03b44a443a788660f821d2c4bf06e223ac1bb437d858a0e121b9c4e50226040a1afc98706cd05665ea80b905fe056219cc043150d0cd6208821c865b10042b4432b8d06112a18ec5a50ac1032e20f8233019502fe31280be861b10a40c2430b889e2ec403142e781ba39ea053c5ab05ce157c2b18047014e15f41f043018c5629f2173c5ab06590b860238a42858f1a1c47042b18e5e234c25942af80861512156c5a708d60d6a154c04310390a9627b8439072109b626083690a9e0f8a12dc6810105090e19e8349048508461fb820d0c95078620f8382832b127424d853f09c60d6a0c8c55508020fec1ff8049096e0d6c0bd85b100c105ee09f813905fe162a0bcc9b102eb10a4527416787ee2a0a0b2c205190d058611788d4829b108c31583ef079d052e3178b52828f0e7c170887e825f02d41f988788257009c048412589ea2a0208ecef300863552087c0a913fa02c2085c3f70f75042624f849b0a5212845f240fb81e217aa07cc41f03e503de31280f589ea1b341f680f38942127c29490c281e320a440f838501db133c14a836481af189c24a40c7883e25c2060c62507da2e7a05fc3ed13d502ee20e83ed0261029620e88cb179d027e414881f070629341b140878f0642741cf80870705026e1cc81ad122502561cc81ad174902260d1808781160072040c6271fc101c61f98a1a80bf0cfc19e815902aa0cc408b405181ba399a019c51506b500c63458ee8805b2acc05d88fe805317a4463401b8d0a33ea00bc30b060e0c04186834705ce0cf44e7893502f2006c22a85dd0052275c2b98071002e23d423e847b08e211dc4ee89d113aa274c3b0835f006203b408b8087002600b43b88977106218241d4403186160c1c00d801711ea11ec4e8802913ae11dc4e9835f08fa27743b08471067a0b9c1a38301139e0c3449a80710ae6173c22a85d702f200c42e487690f721f640a481950962046408e80bf13b611fc4aa809507c21572018c30b060e006c00b88f508e2275423d89d108fa277418689350052275c2b985cf08aa05e418089cf068e0b9c19e859f0b32164c2d089e313b2276c4aa871d0d960cac39b870b13be273432686b3054a18141878b13101e22e412a913f137a052404d80be802f00a400d830706160c3449a8301139e0d1c173833d00be005c2de803113a211cc236847913a627544ee8051025e167c2cc859304be1ed44f189d913b61de438e86cb014a0cac4ef8085139a0a9405f830f028d00c619e82e7068e0c34183830b0602273c00d802900be005c49a807113ae15cc22a8031017e05243d987b522ca1f643f3803313ba02044ea846b13a601441af84b1096a0fe431a86850a5a437a040c01b0b9e0c1c1858347067a167c2cc85930b42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x117c3e4471d8e3a21fa4f3c94b1dcd27963448ee693c710744d389df835e2cc2302c77305d5134631782ab0ee60f6c3bf82330c0a2f4421184d08d1f35748548de6831b07243e688870d1e06324eec41f1701276e50b841d1db507d631781f51661269620e85eb21be20a44d249d9a25a35324c6c383026a209c250910d131a12724ebcee91d921c1c77149d592ee3b8a4e9c4c7222125de315897693a310141ba49cf8ee62e824e6cecb1dee08bc25849c9890a0e124b1c20f12c6062a4e3cee5137b1a0c77449b789160d924d7c62b0c663b424cac2070ddd262e20e8130930f08bc3e24977840e2d0c84291028eb7107437b46ef87da18943ad84a10dde46f43948275157d1c461f382208cb312fc1d289b506e2169463040e381c61962226c41d08990c7625f89b515e61fcc18e470fa20a440a384c49d093614a4267861a8e0f18bc117841d0e1e1c1c38487110cc214cc5984707883a08bc3178a1103f61c1c57a470f845e18bc84c90df0e1e0d624b9c1bb1aad25ae1f6891492d3105450e48cd87de244a382ca2910521a1c298841d1bb228745c08d4d215232ba33cc3ed040e23341ec8705211914ae1f789b889130fb4312852b09161222335c1a70cf21f5435e866a8eef1ddc78149659dc23b6c4acc1bb0732287a4aacddb196242a46a8494b8d023b924a0c0831da124d60dc805c925b135c44646a194361cac1f389730d41224e214823714e1103e449840e924346ac5b74719801e29fa150c71905421cc248ecc430ca11f162b287c5145d1a3e347861292370e843084817934e107440b4919846e0c320cac4b90329240e24f8af7093923e62a084bc91eb0e6405f47c7846e2b223a9c3bf0f8d1a7e3138950891b1a7c4184487899e26d2241c41d045e0f321b0c5e9090e0e14241848d12820d82243c823104e42fc8868361090e1d4a479c3e315be300a01bc51f0a3600da475c49716c916ee2d285ba80671694019416d82da02aa472cabd027d238e17d82dc91c308143b048df9fd208bc83748dd8c621dea46acedd11a7037474248c185a60b8c13c8ee4917f3b2445cc0dd1ced22de4fd8eac916342b474848759dd21b6606e8e90879b0e7c88a8a2e867b0fcc106862503161f3443a878d21aa1b62130c4210236290210cc261048a0cf410c43ab89e60e4484783ab0b560f3424d48ab89e6174a452c1fd145919f63059105112d06560ca8549093901ee006807a8863010c03d43dd87ba10c433e46a388661a8a2d4c4ef02e213e21abc04706ae16a2438c5cb0b9a1322437c53f12f521a625d85b706b61ee424f486789f216ac84743ad896e0eb41b845d38ba60412431c58316bd1bc641e849885832114378834705822a62422c6af108a1aa242ec00923291846339861090ab1d04339907690a312dc2db484d8ce608bc35d46fd94b61bf4183882e90973efc76d82d32039211618386fc90771cec181c303043920d625f84988c3f20bc15e8bde84d709ac30f48318a260f321e7c83109c210bc1e785b7093920c627584e108b211542db83dc902708343d38d6884cf099c43441d383a61722402c00b23b51fe62bf86a88feb43bc56547f3980215fc57947f1841e09e44b247ed86b61f9e25d88aa8fbb19cc63f47db840e13da308ca2f111218423ecca090aba27223e9d0790ce641d23e3c3bb06b51f0e22c84bb0a4227e41ba47c188a21482278c5f709e109b6006826c88b30ffc22c47bda01e1d0480444f189e215723dcc5a50b5a0f721d3c047074d1ec61b8837908da204a132cbd7029100968ca8045089e02ac13280248d3f0eec1ba45c5895e2c12230c68104961e5434f84a100a503ce36684f501e50c4e230882c85d720fc2e24163969a10a4465404f8c6608b4503898911e6013c17587d70626435459885970f62058a3b6c0490a771554338447d8a7611f43b681c91f151ed606e8ea28f67037475047af81ba3a1a3b7c3f70edd1ea61fb87a28f4f083c1038d8c8f47282c1b145b78a9216da3ccd00f0f073ef41698ed88efb0fdc10681430ef32edc1b1477781be39523b8c0df01c239323b7d12916311db60dc847c8ed73ef470c822d1ee918460e086108ed3337c64c822d199d147628e8d27041e37b23b2c20d040e358a3b1c02d0c911d86117908702c11d7e0ea81d705c91d6e60f8b9b18751d563f487e30f1a207c877805906c600640c5474b808e0b7c36f84410afa113c05881710abd1d2626b880886b318ac1ac47478c4a188c612473d8c4e081c43a465d8d0e1d0432e47378b5a02aa39ac5490a7e2d7c24d4733837608b487f4731831a1c76147890e8e3307241cf8a6b121d1bce0d384150de51c2e341863104951bee1e18b488de7088c227425d94da051a04bc4a1238d00ee41583a8806b000401d8035012e099412e46ef8c4a42941f688708dd7189c1ed46e98852243430246c58d0e18c436246e780922072371c9b515e6133c29481aa850f081c31382868dc3154c57c406d873601b2368c00523b51b3e0a9858109791716410863880df01bc2e245a18b42058a365c2bf022d1b1e02280b08d8b44044c446bb841a18d235cc3f317551a8e21f835a89c712e427184988a230b4c2884695838222f200bc0170df51a4e20082de8cfb10f41ad44a5894a024233ac6750cfa283434c8a188cfb1a5c34a8a0e8ceb) (ReplayFast.packedGroup 6 0xdec21c8bc90ab201245ce841506df08b41b7443997922e7423580490ab2104c47985cb0e9a11421b7c17b1d1e056c8a4827a81ab253c4ed8bc907fe2e742358415009215640cf91110436035450085f70872091c00185fb08b223c40bd836f0be2139c197867b03da09cc504872718b60b5c29382bf0d5d28065008fbe93b7276c2a24a0199e2386c6cb81b9016a08b44ba8a01012116162c28de2929f276c4038a370bd228842a28bc907ce122c06f83671b9634e440d822d040a253a51bca21040e037c3ff8e830bee3a2a518c9af1d11288606f8e7693b711fc4ed4333876a0cca50ccf210bee3c9a509c39b013d2846792891b197d28361f38b0293fb070430049f78c4e27ce106895093b72bb408fc11f01c20aa43d749d9882a088c53841558d0a402a06cc96d02aa036227fccdf037213fa4ebc22d0fd2182a08fc11f08321c3a4eac223015927362a98af2823f1d3c08f88b9136626bc4e2c0dd1d11170621485c09367037469c495381ba3a02499c3fb0b0624ca4a6c429121a058249fc81d1502295449dc4b7000213bc3e149338aa62bcc54088310b5f16bc504469f840e1a7a3edc0dd19551f661fb8d2c8f832a0452a84cf09422ca2044c1b917020e6c04447b99502295457b8fc4823f038408f81250f5d047e08f874f81ba372a08fc8b9023e067c116870f0aa6037454084cf0e9e3a347478d390d02081434f474f81ba04642f686cf048e3a2c3748121025a24fa387c0e10f5d047e070811e8cff08b4305466f9f9e38ac82586698376199e31387da8bcf18841554375801a10044f98b030bce0dd2300c22f0c5a43fa270c621142511d6344901a823f047c3d7438fa056366c70f89af1f850d5e0dc84da864b18b4117894c823f10ac08f43238aa60c8c1f28adf071e10e449d432389c22e5208fc5530e9e2bcc154811e84872b7c2f788f308261c9438f85cb064a2b8208fc5530e9e067c08c84191502295447c86cf0942144c19186010e1e199c33788fb06b611d44998243154219a408f822d1f9e36245e38e788487090c39343238aa60464367881d0832067c2f785ed048e19fc1ab811f065e0c8c393474f85521f643e0855308322a0440e8a550002144c387866714a61ee43a787c28ccf154c29083dd0cce31da3dcca8114aa294c530466f8b96173c20987b88487090c33747d98f82067c300c64d024a18023e0c419150217b427787d90bae294c3e047d9950213bc2f685ef0aa61f62499cd2b1c562f1c6e7474f8e9e2822387c9b320cd047e10d811e89e333d40dc87da89d72954540855315f213ac27845858c5a0814387818e823f2ecc49989c5023e254a278c7d90b0a1c94278871e937f189c08549b39c6e36cc7ef89af840a3222124c41d049125961ba894187ce20b23fcc7f91e0e17e476248db91b63b042ff8ef68a9f013c2a747098e123b8a3fcc5fd0bea3b023bbc399131911861cf80a4809f013c76e8ead12823b843bb87f908c217f475b446192823b8476489af1d9218cc2f590d51052092c3ca90ef0d923b644b28ee508c2266472647f99d921fe42fa89d48ff31fe44d7c9e712cb3b644da84bf040e133c029871d001232c23fcc63303761b2439987f88eef3b74756804f0eed250677087771d92250431983991d6e17e4771841d131925063bb8ec906f625923fcc73f12a91dde7708ec90eee1fe246dc5f90bee3aea3fcceb70bfe3b6a3bbc9d50e1317dc76d4705a11e13cc294849b0d1f437c250841517fa217a230c4610012014c41284a10d1e1c148548d3317c6356a382cdc717c63792230ccbb197a329c63e8279001a1182364c6330d7f092c87788968cd712dc22d4617882a0e422b3c41d13f90d6631589a4809f013c76e85ed135e17c42f785f306b23b147608a111d750d662f7804f0eee3b742f685f1009e26bc506856711b63b7420e822f0cd60d622b3c9af1da23b342b386891365013e02785f10bda17bc2f98edd0d7e185c7628ed51e163c1c3838efa8c2f3b742f985ed0be2013c35f8ead0d923b0475d8eb51d8e392c34386171d8609e42988aff13b23762364cedd0bda013c35f8ec91dc62fa476e85ed0be23b6c4d783588c2f12fc32c8af3136a0ee430b87f900651afe2f685f10bde17cc75686c90d7e3b147838e551daa08bc38484bf097612dc784827908b6319465e822107ce101419b8c808d7f17cc2f785ed0be23ab436489af0d7e3b044d286811d861b0e25f87088d7f17cc2f785ed0be23ab436489af1d923b8c11783590d7e081c5034359845e107462585eb06b220a436189a68d933aec77d8ecb0d9227dc04146c99d9612fc4e6895b0fc6081c4df8cb4809f3b740278ed90bda26bc2f885ef0be61c147628ec10d923aea382c5ef0bda17c44eb8efb1d963bf477b822f13b51b2675a87051d8d013e2f7804f0eee3b742f785ed135e283450c85eb105225043648ede9433279476f48db91b63c02508cebd141f1a2450286c88cd71afc335404f9dba17b42f885ef0be6283c76d8ee3135e269475b86f51dce10744d78ec91bb6313c02786bf8d821afc40b4a0f9db217b47568ee3010a283450780130be63adc764857712a9283e2f68ee30bda26bc20e89f1196128362f88eda94170c640c949fd8bc2128438449f9840a1ffa4fbcefb0d023be24f8c39b131900c60188ede88bf)) (q (ReplayFast.packedGroup 6 0x32aa464c0dd01aa42a469c8577102717b474547a58242016a2b3c62b0ace269230ec07511a6153a2c2cd9913324092231c5f108c50a4e149855d80ea1ebc2a745218e3e1574392446380ea141c2a74145828a0ac2149c07504ef03842a7423599e642a46cc40e399fa17d467c40d581c6382c03a858501c638743128e21037603542a78977040e388c0c587cd21de207c86a824b0bea389c157825b1c3e38944b38639097e3862071c07501aa153c3d2881311f619a47e188c90416259c26785211f92038c114c5f51f95038e250862517da2fc47e18901046a08a430e807d08c60a4c13b80e28a43259c10584bf09e61482480c6250376268c87f911f0d020bac7e484bf1f7923ee3348a209193313c7e3842314c9204e3348fc08f4b161403a80d50a9e40843d2902b12ce3f14250822d13ae204c40f90a5200e12fc480486989e64052290cfbd0a423efa3d2c5850cff037c744460b955a063a2c2c5ed0f4a01d406a854f11920dec54b85848b472c7470f45858b0a388c705822f040e255c4c283e707da32641108e188b0b1bd4627860b0b0a19fc10389570fca281c2d183f12232282c049458598623f1c7e1820b0b0a133c0dc88c719be0f9c1f682211f79182e2f7860b10d123c61f49012919323242f88e1a91931e9403a80d50a9e17c454b8fbf011a07b41988d9691271d2481f48699f8e18ac5078fca8e931d243448a049027441c25847a580ea03542a7874d0416133c7e08e1d0be2404433f87e5213a0e1c2f68aa28e9b01d4393c6af203d182e116869f0c16124448646af81be3a1233dce8b0bea3a3a337ce1b0bee388a1a6c42306990a5626782951679184e20e862b131903be84784f30a96126c19484f915ca0cfc07740d581ba03546e545b19f92184c36a8fca81e30e6c07843bd8c560ef43d245958d02406a0fdc63303f5162e312810982120fb426788c68b0b232444987d7099e435424f85290601149e340900a89e3037474d40d580ea13c406a45218376107c1cc8a6d0b160782278c8d3083e04a445c40d58e1e01d42788507211e14a42fb80dd1d123a2c74281bb01aa0c02283c0dd1d0513c606e84e78be23a0a23cc423025111ae11b862b21fd114641390971361103e344868520850d5e3429018825308b41ab91190126049c094912686af18cc3f2883906ae44e21eec62505550ef611b841f213a420c3bf880914a243f21bac62512d50d5e0968b3085e7037474c42d78bde3fa215dc6851b410abe3448e2681ab451c4644075855e01d440e804901aa3ab2157c0d513f5090e06e8e5c82ef0ef42e4411f873e07048cd411d8012473203ac0d500ea3cd206ac0d500ea04745ce8bc90ab2165447d902d1f86047c80284011026136c0dc840b19e9047e2ac8b9d179223ec21d901307ce10541ae8131205601cc0238242823b035420c811f00ea3b7a06ac0d50552035408f80751c3e04740bb8bc9080240120bbc3751dd904767e1822d0dea3b7c5e483e70c4e081c30587e90fc6207c877888b06ce0d8c0c7864b01d6141c17986990561035603a80d5023a15645ce8bc911f601247e190051c3e189c88884f0823b035408f8075055e3b7c2a9811d1bba348424f849d15e612ec49985131b8e37941ee82790b0904762a983cb045a05dc6a9849f093a207449984cf079e144c000811d0a4221a420a8aa712e629c20bbc553040a26bc0bb849f093a207426785130002253476c84bb1266148443483dd154e3c120bbc553211e127c24e881d12763baa06ac07501aa2e745e48559009223ec1ae8243071d035615780d5023e01d40bb8edf1bb6154c24f84cf093a128463d8ee10aa6127c267894d0bda3b8a157c11f1d91035603a80d50ab22e745e488fb071e057e2f8901281ab047c03a8edf08563b6a03ac07501aa276c5e484011e5e03544ed815f00ea2f241f38b9d082a0cc4207415f81aa276c5e4855900e603544ed807517921004797815f01aa276c19880751bde3cc4660822d0bee17c479c891b1e6d057e06a89db066201d47908ded143217c411b8a1080eb03544ed8bc90ab201d40398bc908020cc40af8fbd1c3233bc0dc866682bf2f241f38b9d082a1bdc66f8b9d082a2f241f386f71932189c10389510922122c0af407581aa276c03a82739792156403941ed99e2405c08ac20706ad01ce8ca807317a901d606a89db179210042ac819f066211440f680750cde11f42fb82af09ce091c2d88981091e260a03ac47908a20cc45e483e70ab22e74021819f0a4e17dc157919f09ce091c552807500d201cc139813d05ae04540818291057611ac40c908313122ccc64c452799e2386c80a822d0cf911e62288331179210041f38b9d082a1564021819f1f7e11e42fb82af233e139c1238aa500ea01a40398273027a0b5c08a810305220aec0d287d7103e11ac7e98fd50b622992235c36306ce0e4c250852688a30cc42f88fbf0be233c40dc86671c3510e611683cc881f1bdc66040d581aa220a1b7c6270555035606a89da851f15641478bc881ab2f2406a8559051f011c0b4817a81ab25fc06f80d50872276c5ce8bc90ab2012420a828f0bde0dbc1028a311c4244440a38c9886df3f14888820f028e337a147c28f06de389c88886890c4e103c64c428f9f964444107827b19be0a3c4dd443981be035451089db1b96) (q (ReplayFast.packedGroup 6 0x3cea0c0c5fb03011a3e1e58a04830328240c08e271c521a1c31784f3211e26d424d85290d1e38620c0c5f70fba17c45038181186e1f744d18be7084608dc5324a098fba17dc2fd85f1119230dc15587cf141238846f781bb169528262fb8c370be217ec46487dd140e268c0c0cf3d1e7e060479c49a38fba0aac88f8c4f1345281e81c903b030240d2502c62f187906062118180940340f4341904093b740ec341903693b33f243418fcc936f3cec3418f3e8fe713cc24d908f0aea0e2c3f949ad935a3edc3438fb8935b1a0c3408fba931b36043438d82930740344acc687201d1f762ff87dd09e6082c434c0511d6d211e4d684b70756174a3eec5fb1bfa21a43128f8517e63e0c848880b108e108c3ee45278a4e4032499c6330c5e3f32475c63319d9232646486830d02411a464d0430d0e411245ec4f30716082c07748679eea0e2c66747ad8c621eb2246c00909191f0e25b87c285270d7414947f389e6219a3d8c4bf0fe51bf637a8c148b130fec3d845878b121bf21b4c51b06d1017e2c3805e8a2b16945ad43898a2a0e222bdc57b11d5007e0c3801e84a3189c12848898c5e2d420f8c62303e113162bd84c48f3b18bc3158fb480e3083c038452d8a720b4c3ce43d58a5a150c1ea44bd8a8612f2434c5ff0be23df2423c5f70bfe3dfa33cc6330cf106161cc81848fa3007c441461d803e3cd204cd0d9162d00de01b80990721184611786108abb22f4444889488a718ac63c433d9b2a42a4677415f9b0e42a4670401f803e187406a807502be06ec229861d003e057c2ae80750fa20cf406a89b3225a254a3e8c95911a50cf62ae80d500ea2eb410287c9108e264484e829104460c2c2a780dd03760cf4742455d8376035403a88b908a7153c2ab820b12ce133c499415f803e057c06a80752042114c6ce912d200e3a24464886888a7035403a804d1306153c12ec55708c6259a076c81f01d9007e30e845302be035481581bb1f8626346cd912d200a0e642ae90a919ea3a1c12e801f082a1f44595844e8abb114c2ae498d88a601d480f815f205606ec06a8bad040a1f244238991213a0a44111830b131921a606e854e8c3b187443489b700ea13cc2fb820b0a9e275e06e8e8a936f25dc30e886902be035403a9015202e3efc4db8d97134a00fc89689791d06400400f87d1145e194406e82230522153c0318169089e155c27284ef015211c443e49b78c66057c80a81bb00ea2eb439f87cf0bea406c340901905d640045798557131b0cf42a748698c3a114c80986af8bee40b230ec15f01aa01d430e854f0d5e155c1058967131a08bc4348ac3040a423c25089a503da1f14800498da11e3efa357c45302be03544c6822f20562b0c10286af1b3633d489690051d0e319407587c4931b114c7e1461d81aa260c4c688b9045e2b0c10280dd0c3926966cb90a919e118767418d390c3a13cc8968cab09363a0425087c48cd7423c2a084f308ba19aa4c6c4530f5d260e0af89c4930340442fb902292ef114c03a88d30a9e09be80f826f2021253e1d9839088cb1194804494d8bf63f2a4a4c6330c563f742fb8ff0895736748548cf684ff09fc5be8b7922b9114e06a8453095644b44bf44ab9442253c4a680d500ea08145d6884713221f241488223213a0384185854e88a7201c4a784ab129a035403a839901c2153c510863312e6427484189490e9a114a4b9c819136e0f6a255c94d02be035403a8fc12042400c0dd839912e636648548cf30956041c2548819167925ce801820507ee2f2a4b5c6892071253e0af867e929b037c255815f1d123a0c73b85f712ee3a2a49dc1bb0e7d12ae03a8e8488cb17d4806445f883a123a149c465095612a481741a591da40b20afc29302be259c2ab80d5034a07b68968462834b069403a80d50526057c22f89670416133c2ab890103da232449d8cee9193259c2508557008a05a48ca8bd508c6019c05584150c7907b606a82930416259c2898557008a05a42f8919517aa118c0a880670ac207b222fc90112ce128410584cf200633cc2f88b2920210696149815f0416133c2ab80d5008a01d40d288c922222bcc2f68fc11cee337c7e48fc70372117c4cd48c9834a0a4c0af820b12ce133c2ab88c901a924ee0dc8933808a05a48ca8bd508c6019c05489d9015524062ab89672152118a464c4a11f7a118c85484899652337a231cbd50b0e05620d2c5f11f7d057e0af88fb034a03541498045222233d40dc912d1b36163c48041a581aa44b406a8293008a444427381b901be34e410284db102500960b4802482bf118c2449005052603540af8cf503720e6c743801f10461f4444681a50e9b133c148806288c7118c40345778bda4022231c463144218cc1f688c889cf037c655416182c2408a244c489200a201c244c2930e9a139c2bb80d511f612241988d9a891318cc02286f501be34e45be8b7902d203240558415091e1a14244448f87b6437c84e848f070d23ee5108fc28aef23ec8028fc30aee24062f6902c91f7201c1f78a210c662326456848b0926430a273c4e702bd1abe8548d9a8c3b42a469c44e781be139a231c0750d5d0a4e14980750a9e03542f6846311a622e406e8e8b225a34e410283f319010a4e149807512a6153a149c29308c601d42a7861d01ba22e446488fb01ba204a47dc6130736) (ReplayFast.packedGroup 6 0x31e43828d910d02363a1b9cf6f08a635c2122c09d043209141b9803d0be2007c31984f301aa126c33584a1093e14a42fd85f716920f0c28d870502060e441488415166220e484183b30d023d8448e8cca87673d8c7af869519910dce31984f3093612842ff85f10bf600f438283730d023ec478c8cdd149209e47394373885613cc105804f0bfe037473842b78d023602122c09d043213cc24d84a10be203542fd85f7048a007c7928f271e563ca4315868114d214ac65f90a91ac1091604e82190bfe17ec2fb8f731ede3dc4340862b0e09027610c80d509e6126c33584a1093e14a42ff85f10bf617dc04e82b7048a18cc01b8b490ba20f0c1c88103082a0a445988839221a420c1b990dd20ae194468543739a12415434a905a848b13cc06a85f70bf6126c3358219093e14a47ec8fd51fae18ac12242b789e603542fb85fb0bfe126c3358219093e14a47c68f911f1e3d9c31682458d022d2486f85d10c2d027604e801f1e5d02767888f8d1f223e3c7b38f8b0c5a01f413c8e68807b0354279849b0cd617fc2fd8b4906e6044c1da80ff072205bc04e829f056e00f201bc0d509e6126c335800700062d241da803684330354279849b093e15042ff842b0be20dec25c845b125e0e441c983b304323de48108cf3130218447e0421989e6127c2a0849b0972116c06a892f07220ecc3358219074617c421585f711660e4c25085290bfe091418b90c2848b3dd48048cef200e18447de421989e6127c2a0849b0972116c06a892f07220ecc1c9866b0bfe10ac2f885f70432091400f8f551e463d4c22e8cc7045e246a122cf9f1ed633547d08add1e29086606a84f30bee082c24f85ff0a82126c25c892f08b60e4423d8473076613e40b78219072619ac2508529085617c42fd88b3048a007c22e90c318f21ff222ec47d1e8a3d1c2ae8f1e848b117416c90c28433439410c824500fe0d24575445d8d4e3e421eac0d50936117425b83d48df714e41698aba8de31a1c82f46e1840e0c6a367c0dd1cad1b2e06e804e8d8b037473246a78796013c206821b1ece35d473486a70eca0fcc0a186cf12711a9e7b38d751f1a3e3c7c587650d02143a347c00f000516163ce8fa10c523e9a29bc20d0ffd148e3198631205113ae3128f2289c33e046b98e6713323c3a1d0c3a115b910be106850e884f366481084e11e650f3e3408fc881df1a0467d40d581de03544b08ddb01aa1d3a199c6811c490c8e1c88549066509be1378a17159a415a137cacd20b103562fd83230bfe09bc07785f701aa0dec279896117d63ba47738eb70e123b2462786310d8a43fc50b87ff052206cc20a81fd02060e4488b81970a461b2a191c5fb0b3209bc2ff88b90bee0c8c627871304de1b62191cf7f1f0a0b4c29b4301860a0a22137c0ef0dc209bc2fb84ea84df03bc2a982a90bee035419180011502295429086a70336311c0ce40ef84de03bc70e426f8be217ec13780ef204d0a06343902884df17dc077830104de0354811902120523f043438601080606cc0e081fd222e33ca137c0ef08fe0dec13788d481ab03541e780ef1c3a03541e7858501de10bc2f884270b0a03540778f5305023d6434786870f8e07041c58cc68d1f17dc7aa458581aa0f3c2fb8427003e03542fd80ef09e60e2c4da88c9093612dc27c815b075610543a385eb004e024c11b822d1fc910be2fd8f56884f035418083cf879e115439a908e880f1a04812430181de17fc7bc4281917a03520c0c5851d0903562fb80ef030203541408e1c81ab060407780d520460a063b6828081ab03544b080d503020a06000828081ab17ec07790271e6617c42ff902101aa3de40dd9029046e18a43ef42818ce214fc2a484f306520f0c2db8929002210bc4a7418186f6060418085ff0502388c8208f7f239a17ec3848be71f8e313c46e42818bfe0c040c082811bde37f48ed85fb1a522fd44fc8e0a850317fc1808181080e3cfc78791cd0bf63ab479e8f1d0502109a203c5ff0602060434786f10ef608dc3148791080e1a1c3eb86fb0aaa2be2203d0ff0376101c2f88ee08f231e4434385fb0faf17c48ed90391b4626bc7e547918c52424484b8b3f11711dee8ed85fb1b2a40347de868713f11bee2fd8ee68de31a3c31491cd0bf63adc5f98f6504661dea347cf8523b636947e689af0be240ea29bc23305022b1a203c55513ea0f9c20343d3899e1262180c0ef1e6617fc0c080ef1ef240a48118e1d0c5208dc2fd90270d0e43fc0dd85f12041060621581810601035607780d51ef10c06279820b0096000a0c0c5ff055203bc1bd8f7912ee3cca077c5fb0bee0c040c084f3117a423c105849b168214a42a584a106520f0c16d80ef07660e4420a83d3106e42fc8528e188303060429b871906022fd43474537830214dc464868f860217dc34787051c310e363eb87e90b850c062fb87910fba060437d838d09e6423c24d852909420c045f29008871b003c4a184bf0eae2b54239838d0de11bee3c888bd0f2213cc847820b0a961bec1944847a0ba1a0c83047918bf617dc0c087dd0a6e30dc3c8908f0a520c045f387048f2340241408301846e0c043c8883902b6420c85c8bcc8a6f13cc007838b093e211c0294479833614dc0ce41818fba060400f8def0fba17dc0c0801f079613cc105804f1e3a11e479c49a38d02)))) (q (q (ReplayFast.packedGroup 6 0x3479b86730c5a1a0c848880b075a47646f744438ce618b46b0820d086a10ee79f83d31502133c20c86071bdd10d6385872b148905de0bb8e5b087610ac1e941779e723c3c78e843500ea26dc0bb443b81ba3ab21e9c0df1e6905de03a8f3f045e18b4375909d05561dcc59f8b191d5a35840bb85c907260ee40b183831bde10541e9443586f60f2c04f442b8aaa2bca1e9c95f087e137a1d6c42915c50dae2948af2813f027c79942db896e0b6a04fc09f1e1d090e5408af714a9027e04f807502fb3cfc3188f1c813f027c7a4817d1cba037c7a5417d8eda090c757409f875a3ccc4418f0f1e6a0dac79b8075085617ac797839902fa027c6f7417d9e6e01d4215817d099e01847569091212e3cfc6138f1c86d701d421585eb105222dc2aa836b13ea10540c883d3070d10ae79f86870bea3cf20cac043165e19c40ca85b6813f011c04f439187320e42035c5eb1052207c0354391872205f2208d139210a2422207c39f0e050eb644183ac87ab027c2f543c387ce286a1dac4a910bd0e761ce85de875b3ccc45b8f0f1e6a3cc479b8f39075a37bc78e8555076a3cbc1cc822f07863304854876f1ac10f0e49287c4876b01d42058af3198226dc1cf88e8875b3cdc1d68f2f073224621d9c415019d0c8e2aa849d093e144c02484bb03220c8a1d6cf3700ea08dc21486730b82210424389b6875702cc4ea4391858a217a1c7c37d07b50dce214823707990c8e35183de85c31b3c75442b7894229520b8c3f7072102c6051802f0e4d028e05882b70bee0ec42b483e70bf6002417080a3064605c434489e5207e46544a6829f055d05c60588009056e17dc1d8856907ce17c417080a302e20dcc7709035232a0a7c710437380120dcc8ca863306f642441ed8b0d212e420c2e1866e86e700241d8856907ce004c1bd8709053e10bc4aa41718162002415b85f7076215a41f383b3232a3f1c0b88e0a864702c400482b70bee0ec42b483e705c2028c0178edf205a46547e1829f1c3d0ade051854f016200242f882e1005e21ac0018045056e0c8c1b9868b071e0eac00f82051c52322481d43ab8d1217ec79e438f9ac2007c6d24373805e0b8405885f10146153c43580090006011419182b70be219fc319824b01be43bc1b98bad1cb50dce6b087331a510c8e1c78f34856f00bc78e8fc306e63f14705868b037611ac2fb8fc681630c8c00382e10146000c1d683b5056e0f0c19880450be202c433f83ef075617dc4268e228163367469485f70162367a1e1c0a30a890ade1d6800700063b6419880451b2a38644fb85f1200e1a2415b8464876b028c170832314420eb21d9c0a31d910eb600380030be200bc76f900520560cc40228d9b1f86387c1d5c3ef0c660e46116820d0ede18d430484f6869b124c2458be4864f0fbc456432385c2028c2a78323064e0d341f786190fa20e2e06f8e9086e73c741b4c01f1f990d36403832686470c8c193c331005e3cd46cd8fc3064e17c48154327840a00bc56186ae85c30b842ff899e86470cc44bf42e1805e17fc7bd42b98bf60f5a15bc653044a07f43ea8c35222d07e610281f8853f0d3486a838c82e3108c31590e6822319cc35d40ff807e15f42c087ee81ab08b451540b187da02be3398442814700bc387409d881e2fda01bcb83200900be27980d5005e00dc21d8aab07220da424d4037813a00dc0518edc813b00bc04e40a3806e234a017c0a301aa13cc2fd85ff076a00ba051c4f301aa10ec1708323155502761d980d4806f0f2c01b835d015e0ada01bc09d033e0f2c01b85fb09e617dc1c580b1186e04444da88c901fe028c001800f009e424488686d902961eac1f38415075a0eaa088c38b06e5028e27980d501460eac25b849a81ff13cc07f88ab09f2171c3df40b181aa17ec2798169008a465459b806305720a7c1a08327063e02c4054889b086a036a057c0d509e617ec04e819f076a0f2c017c037211e126c5428575072205c45bb8bcd022200bc057829e871703541c584f30bf602740cf83b50bee00dc76c900d201e40242968fbc876b05a40229195166e018c0888021053e0c9c05443b382d2104204ec09d06ba0dcc06a90a9013a17fc27983cb0936128424f85290bee17ec01b858518f22634382409d879600dc279809d056e0f543f9437387960ade01b84f301aa423c24d8515048b15d410cc16909f1027600985ff10cd00f64fd804e806f0354279849b0cd6128421585f10bf617dc10c809d200600f400f8f33006e09148358d1311be1f12122c0d509e617dc2f8842b0936128410c809d041619ac8018245007a3b7400f8f33006e0adc2788a6919e50ade834906d130e344201ec4f30856091404e85f1043203542fb85fb0bfe126c250866b20063e7c7d28fa11f461a0456c881f0aca00f466a424581aa13cc2fd85f1085617fc24d84a10cd6086404e90031fce3f8c7b58fe914d2007c67180371e45027610c80d5013a09141d1803706e618cc15b84f30936128424f85290be217ec2fb8c7907661c143408dc11922261c6e243b39b8636fc4c38c8e856f13cc24d84a1093e14a42ff85fb18f21c1415b8d7e86e713cc06a82450746086401b809d0936128424f85290bfe17c42fd85f706f60dcc1d9862b12923fe47fb8a6919cd0ece10c824501aa13cc24d809d0746128424f85290bf6) (q (ReplayFast.packedGroup 6 0x366c896900507da262c22644d3840e0fcc0c1883711161494226c5f320550fa620e8182804317e4010428f8bea406a0e5cda307e61494070c5f320710086010806301c20a3c7df81cb064317f480d428f8042018c070828f05ff23b4179c4910926186a147c0e1051e3f1c20e8b4d105243540c18d85225a42a47de8b8119bd0b9e5aa900c851f038406f85fd03963a3a070cf331f82081c07090250d0a0dbc3e78231a3263a12070c8b301c21a242fe902681c31a347998fc1040e408c6098c0f06de1f3c3b980df211a0a1c0c781f705d20a9c11882271611018e070890520263f0c2fc902d0c5a081c2f9902b0ce6018c20590a9200a0a3c6cd4063a05633d41cf8062851f0e643d440e181c20fa2139d01512f22b72070c0e1120a0b9c010828f0da217e41398ec919623b8c76c839b15ba17cc770428f851e1dc2173c771225a0a3c01042dd8f7a4032163cfdb04ef081c12cc9cf06dd01a62d385e480c701a481540218bfe0084031901282ef09e457f406387d200862fe802100c609642a782e700c6008412c854f05e617e43da87b313d210740bb425980c609dc010c5f9089a018c02285fd07ae0b1c888901f0be60084294824904b100860b48045017204e417f82dd063e008400142c782d2018c26982c702b244b4190444d8bfa018c06f8e8f1d163a442268e8480c717f403144f18d164102274c68b1f9910ce102831a80c7018c47843498cc60f6a031c0630bf200943b885f918560f5c7e19091212e3b7c370903284f718c47e340638bf2018a12cd02d20823a2c7e39009206a12a4531421f8c4e188c7fd4063834a17f4031406995ba33d2031c0630be642a48968069082a23c41eb862107b61dfc3cb909d043e40ac8028cf520620e64225890e843f0f6c84e827b19fa2e04806406380c623c20bdd0330d0640ba08bc39f15b9036e2eb85dd0991018e023816902f6018c2fe80da822740ac5cf900481b70f5c20585470c42036c20a86a307b6044c84e8259166d036e02385df18de0f82031c04702d205ec2a8864d0bfa0f5c03182990536045c10f841508660d2406d80a9044617cc31084e907b61dfc32f866110aa1f4a274c3db213a137e06f838709ae3a3a08bc5fd073a177408b443f850a1ac20bdc17b07c5087e16e821e875f157c02385cf087e0eba163c2c70ab617342ed44d38b96175427d85d289a31934012847d920a00bc798439d873a113a10cd0a909ea08643664015801a014c25b8015093e15343f68143880a2a4200ac4ed0286005222ec51710890f561cd83d48887129c085443b8b9a16b42da85d287d7135c2974315822613a459b42c78b4a156c2ea84fa8327155457d4025804a3ce20bac6811e5105461cd80fa804b009478e4073a3b201cc0a8414d89722cb2012c2c71bde00944828175029a3cbc45b82330dea1074316847f0232082c26786e90c360c4c4d38817062a0fac4138193171d05360ba82c7120a0094797841d029a110c366414d829a107422e843b15f5117620e8f3f1bde08cc22e414d9bde22dc79f83311ac23cf40a685330f5911766608f3d0e022e02229c39b0c250f4e0089194858f24141e990a9058e097445b42c7920a05d420e83cb058e013c2298f3f144e3c3a229c3cb009e10742fe8f3f02ee3cf2163c175058e3cfc3838f0e858f24141e990a902ea10742fe80cf0a522cc486a8f3f058e3cf21e9c3d302ea18b4482841d13e23302221c4a10c790c868ca8321002110ee2948b31107242745c08cc086770cec8ca41778e821a1c29c817686770c8406741759e6605d4482845d116d05d60ba86d1120a054445b420984120cea0bac1751e65025e2678096864305a401f80b917aa0bfc03382dd064202a20bac3d3120a0094221843b08fa114c2688cc11d5a37bc787839b02ea2cfa229c2a90aaa114a23ec43b08fa13446608d611d5a37bc78780b5167e10a411984a489a33cfc03a8f0e88fb10ec22ec0490aaa2074229cafb08a5110e22e844288d7155445b445d8bfa0aa421d84539e7e37bc2988f3c888722dc00891cc8877476421d88b700e715540398ada887700448ec43d3804a3cba0a8c555019f118c24e407380e6054403080cf09ca1a8a010c16901fa041408980210e6e13ea1dec049179215640bd43b5973a2f241c7c415055b0f9c37b406382d2134c031428d87360ed210bc6b500c501a68ca80490bbe01a41f041f58d020e3a0f9c477055a177a0a1c3b91061009679c80251e3900f626789a8804b050c012803d120900960a18f33120a009442e8def0c5a1b8c79d81f304163cfc4db84d083e708cc31684cf09ea269c30388171e7a20a4340864e804b24140a1803d03ea241466081f31e1e120c79b85ef1e1e24143618f3b02863cf401283bd1bdd00963618f3b225a00920f9c1f30bfa3cf20f9c6c31e761074316868103e50096340841d0c5a0dec10b802483eb050c799417785a607d20a9c7932232209c41c8824804b118c0b4804502f605641b885d716d600920a1c1431e71045e0b481170ba6054c21f84fa82a705a42ed85e5172603f20a1c1770be6396c78e844302861004006894307a5050e78e8e5b1e6e19cc10d843b1e3a35841068e5b08860f4c37a8d611cb63c74215886f051a31d47568153028624da221cf371e76110c021840108a63cfc53383d288a7) (ReplayFast.packedGroup 6 0x19f404387c88a5b081c4d88179094a1f8c00c87ea8a5717e481a4519a06e17b481e44a5885208cc25289b08a2b15dc80345138d023a3a06cc0d9128a25b227dca13169912d61cf81c914810b1e1638f3108660b1e16385ff203a3efc70d85fd20361a1c2fc845d202d074e0c1875d096901862aa806112f6074c56b44e3841e0fdc02c44d9805e11f6403900488eb02c4273445d840e100a163c2c708f910ce017890484a3207c128436b8da233c2163c5f30bfe0dac80890150362386c1038653058d0dae2ff81b11c360dac80986e7084f141c76d436b840e17e42fe901708ea100a19dc6d11b35087e1fb821e85834024139c2071361089e0068a7e843f08cc08841cb877a2b7c62641b1825a3efa0bbd0212046400c67986730392263a096c02f11f5043684e8b1e815717f40314067808e019a04bc49f012e1272033c555097a138c5bd86a307fa0f7a031c5f9004200bc0318067134a04b40bb8fbf19e242a405590010796240402782eb0f1e1ae474140ab805e3cc44e9821f2031019e0318021005e405c80d8fbf1e62019c3409019015600bc2f98272815704b4010802f00c63efc3198f3102ee0f2c8968d97097e2bcc4b385291d062efc0274067825a008401780631f7e02ac80d40638bf2008403390a9021a361409680631f960f3c4e98fbd07de3c740bb83cb12023f1c027882d106e1e248578e76821b17e401080672152018c2f48177025a0f2c0128901009e06c418b810d1b3e4024175878f215e3a2a086c2070026067c20e882d021a062441b82cf0596089c877888b0be6062c0c78525227a0a9c60c86dc836342a44e981fb0bd206c40e58681207d07ee6d186811b41072e20e82070bd206c40c18681106e222c0e5406780ce07ec2fc8fc683f7019c66f8021025a07ec2298fbc80cf17e4031802500ce0b02173c97907050b06010812d02ee0f2c160804d05ce33e48048e8b0a361b2a173c207004204b42f982e7095602ec67742e7883a114c0a3900685830c5c1608d9f1906114c6ca42c1840e17a41e582c119f240243aa839b0a361de40fc8121009d0b0641688370be643bc85f84fb174a114c67b4067804a04b403185e902ee0f2c01082c10d02019c2cc804e858344b417381b187e60b0441b883f21de222c3b98975108607e425881b30e520b2411184d903610b9e6cf86c31b410b0641683d106d640f2031c5f9025a0b0485480631b0a30c47e3841d11690b062fc806319be00840968c311f8e07ec0a88fbc83f705dc09683cb00421b0c73b81ed0d95018e2fc80628157020c0bb4063825a05dc031808305ce40fa031c12d0c6605dc89680830bd640fc0318da280cf00841058557008a465426781ed04ba05a405c8bd515e6019c05582c901521054111890d03f633ac28d8fd882ef0084017817705824074343901a858305dc09688c9004217cc19d90a913a60b042198687207240342138da2886740ec6d2900f084f0fbc4c5433b825a008411a82c18bf22f9a11ac8c9046a1a1c67e84530d86403211ac6c319fe114c8074177825a0f2c5398021005e17cc0bb8fbf203a406c80a823519e2269416082c78bf2405a160c02f0a5a3b6c42e852b200108d6010802f0d7e3cc20bbc5f909e617cc09683cb14e60084163804f046a42a415585eb0ee6207c86a82c102ee11741e4903b201e23346d2417787960c740bb42c19f9a0f247e341778796013c0bb90410866367a0bbc3cb009e0f246d2904502ee3a4211ac3cb14e617ac11a842721aa0f2416042c78be604b4010833b10ba42a41e58a730bd6207c163845da06a367c4669008867717cc096833b084f3f1c66f84611f890cee09685f3004213cc16082c7849214a419d42c1a06a1b2467c4235a08233fc230903a84630e6c546421fa02e406c7418d970d0205da096c5f9004208d4096868d005e0b048139023080e2b44877821e83db082c4b3855702d2097427784e503da24aa10fcfc1040e08c2096c021083200842fc821f0d1a2324848913b058e3f347e58fc70e561d0428c871700e604b476442c78d1a2324010802f0bf2134410f82ab0f9e424484b820723260b1c726820706363a4211ac235204a008420c85f9043e23240178427208a3f248488207212e0c6c0398ee4884f00947a842c1804a3d2211ac2c108ba144c213851520063f042f48021005e40442f99021073208d42fc9022846b081c3398add0f5208d228dc39b0416025c4b3442785821174010802f202214548018fc10c4e05442fc8cf3204642a42f984268a2b008425f8e8512ce1b2a289c2c108ba00840178f4909e717e4012445d8832008216ecad30fd90b062fc802109e60b0416e874708b911de140902688bb17cc017845d09424044813902105022c8222ec49d0936144c2bf8c0085bb17cc010821f008e19c429f8513094212e435185b707c20f9c23b87bb06ce02b440d8223212e2c5460a421f8c42087a163c07300410b062798021058e17cc80184bf093612fc3d8845d05810b1e01080470be614543b68799171640344ac9091058e44ec16e85290ce10b764ac82dd0e35145625f886f0a27211416086ed0c7513ee6778897200d13ce010802f09a3009426840218bfe0082268c4d11e9d00862fc802089a71494511882c80c70fcc1a54021804224140318fc3205a404c80f841d09a6))) (q (ReplayFast.packedGroup 6 0x133c0e942958976154c54085af0f850a2e1638017001217cc8ed877103d740ac7e187a7205a10a426141778be60b1c0f581770bf208d41bd8a9701f209ea0bbc5f90be60dec54b817704f7408481186551f8107ae00b811d039607ac02782c7046a0374136c0f91d0908d63128bbc83d7005c0e582c70bf200245c2824b212243bc84b91db03d60cdc77189b11d9107ae4e981eb1172081c4d8831b208107ae06e8a81099e14bc0e9c1271d15072e3b881c98f5e3b7a0e3c6271f8505de20f8c312122123c81682251f85021e525818e802f17e40bb83cb058e005c64c837b1c462a5c3158087038e27c470c41c78a56021c0bb80171c460b1c0e386c318160d620e3c62b0416155c2678af3134e389441489970bfa389a043c0171c3e05dc00b8e230c560b1c1e5837b152e021a0bbc0170a5638743b681768323267424f4177802e168a09acfc3094e3f22043c2f3091d01b64cd8e80802f14ac00b82c700da17e41e58c31010e04d46778cf911ea0fb45aa8cf70052133c10585ef046904d62a085510a5a3ef2043cc31083e0a2c20f83cb0a8215440e3900480db17e400b82c70a560dec0368191010e07240e581d320062a8c23b839b052a04d444384a10b0205da0e9c555093e133c0e98387070a10a41cd900883a7208c41390bf212e15740e941cb839209ec1ff8429201217f42a341c999e633e42aa8429093e337c267820708a20e1a043c1eb0dce021a0c8c0170a560b1c0c881c903960ab41368429087b13c481642e7a03e1a2c814426d87362e0484e826d0bd225ca156d00f0d1640120e5c1c904f6072c214902d20120e6c2f5885f105227220e5c3ff039317f40e54191802e14ac163837b032207ac0e4902320120ab45e441c9858e0dec0c885f312f20b9c26b882303921dd444a41eb86f6064467c85f319ee195466f406d802e14ac163806d087a07ac2df84de89f74094341902889bf0dec13d83ff082a10a45519009207a410402485550aba1cac1ef8fc710360f9c103886c83d733ec6798cf919fe155434181eb076d10f621e817b8cca05ea21ec43d09be10a4804903d2082159474544df87fe10f213dc7470092137c314827a89bf403c27d9040887b33bc128ccfb19fe190c655406d80da1b9c67980878a36400a036c37b03221bd408c808704da01b41ff86850a5a3f22036d009207a308c6108fc704a201b21ffcb850bd6424441490971702074e1608fbc810f33bc67d8cf519e633e42538685179218845b14017858e021c00b852b03a626d425f8af3099e259c29489330355074e2fc82c7010e17f40e9428b99ea33e40e3c2f3038d074e61889ef04da0a2c17981d287eb1a248164087802e0b1c2958087136a12fc21584cf19e60a842f9902087c719fc8154087858e021c2fc83e287d7189c3118fcc87c717f41f143e599ea1a2c67f43e387ae072c5c2826d051717ac41480df09be10a4745426da05a14b47e141cb87ae33d467f8cf907d633f2043c0170a560b1c1bd85f9010d064620a8b9d1545051e5f0901e810f1c9c024826d0ab2072c5ce4017810e15dc0438017028e24cc07c82c6810f005c0a3852b058e021c2fc820b099e064440488271052070c14582250a710a2e112903c83870f3c2db4191986215fa043ccfb19be096c2cc4017828e0b1c29583f50aee14ac0a382c707ea005c2e080870a56051c16383f5002e169c2e085c7032240a460786270c9a070a0c8c0610516086c10380490aaa0f941f1843d03220ffc22c84990df2145c33a45c7a04a01242aa83e507c610f40c88acf08b117067e68fc91f821cac024855500c2188c1f18e771b0a0f9c3f845a787ea169c2dfc9d90a5a28022d3cb8510d6424415590970f9e14bc10389b10cda063a297cfc91752361226bcfc50a5a40d200bc52b19f633cc67f806105162ab410d8c83041e005a1fac6e7041640946798fc1099e3a1413c8731204217b4296902283a730c444941c78c56123a0a3c2c7028e107c29581c719ea074c4358d9a838f0b1c0a3841f0a56071c2fe83f50c661d240e9886b1b450fd67e586250e910b3620f848e838f0b1c312801b091d051e26b82c7028e071c7e180870bda40aa0e3c147038e135a0e1c86b038636620e3c2c70a5e17b433f41c3840e09dc1438a1b086a0b3416881c703860fd4407452f810e28820a3c14719ea33fc3118cdf040e33ec3428aad1131135e16385a709ae14b40d244d79f86051c33282c71f9a3f1c29784d70b6f17f47e545a799f633d467c8685076e135c2ccc5fd19f9051e2fc852b058e16642d381470a5a16b62f99034828f0e7c2d68b9d082a051a2d3c5a7073e16d62f98fc48b4f3f247e185a71f8d16b6812901f2046169e34281628b3333ec67a8cf90d0a179c66f877304e5161631286e28b031b9435485bf153d0a561cd8829103e0a541c0457f899e21922bbc5fd119107a621481e915b115964578b6e8abf10a420f906c8abb15544928b3c871f155402483e5071e27d200bc0170e562782295c52b058e32c46ed88bf0bf214b47714551a0121504811454797ce05422a2c5fd2019150620f839b10e514e63e68627040e225c4cb9193102640e42fa90348a5714ac3a74127846610a43748387024e4522299c78d0f4914ae16388bf0a561f6a0a3c207028d14ae29680870be614aa043c1c9112e) (q (ReplayFast.packedGroup 6 0x3f0420e84ab1b0a137c66f90a91c1623d42f78fc489bf3f042f489f089bb128426bc9671d9112ae2f4848b87de03ca1ffc22f09150fc604e85f507e10abe1578e1e80370e64117891b0ede246400d82bb21520ffa253c09d0bf60d5a24ac96b2055124e1c6841d11950aee15d8d9a86c30fbc1b043f587ea40fa1a5c34b071905560aa9004891f107c1e6448b8c0a2c62240c4ab1c41098e1f789ab04c511e61c6882921aa278a22fc62b0379114677385f51dc509067e585f51f8d0666109819882df05a407e40a9848205bc054435786ae404a147c28f202d108e05a822d071a108c0954407880e3872226c22f185d110e3b9911f0b85046e20e838d105243541c1811b1059101e11a840688370ccc7e044078ea23f02163d11f0ee60b1c4844403971240aa1ffcb711c3d0fc681e86852059006e00d8cf487933f0c3428fc8875b0f6c84e80f9070a38841cf8c98874f11641d343559c1610b47e0430b84460c2a19bc42d1c150cce3a88e1c86331d4470d42ff87b61d448418c991c461a5471042f78b86388a16ece211c1632644fe8e2285b30674631847904ce04f20a5c3f302950b468ca8edc859f406481b904306fa33ea0f8c19b033209d40fe81f0859b08b431389c312a10b1e3ac89228583067463181fd036613da153c68508850a8600682dc84ef0d7416c4273801e187a0f9c5dd03e5095e203902681ff13a47e14005800a03fa02fc51f00bd02ae055801680c7018c00b40a38796028a104c187002d0086010801683e31a0c35041bf841a07c204fc09f1bdd023e19590d50e5618c4341835521d62cc438a82d107e2106c24040658daa1a74075869a803b02d4116878700ca447c3b9801d0122023c4c4892304ae06fc18c82090b4109c658c89930421086e311810a813f027c482417d883e437a04fc02f013e3cc20bac4bf15e6162443788450b7626d204fc025013e0f2c017801704d9027e012817d002e17d4012802f006e086c2f6809f04e23cac07c86e302e909c679e825b0dc63cea10dc03704363cca136c5ed013d00ee88f803a82fb05f478e421b97f203e20efc62f01f105f601784d1002e17d40178f3102fa3c3c03a8f330bda077a0f5c9a31e79077e79788f51e6d05f65fc817d1e1e08b47978f3f2122254484c910d041a31d41ba8d610662010479983d5198107467078c97054238420bbc41f0eed051e34080f88107020c31788ea810734543188ce28077208401d40378c4e13aa00bc2c709e617f401b8e0b02ee38a400b8147010638640e88e1d17ea19e20e8ce0b0bfa38a43188bf52122425c0e8876d1bb5074631882d303f20b3a0d5c74f1bb505de2fc8037058e051c0418e1902ee387471185f3017638820bbc5f91c32382c2a98e230be638841cc862d040e19cc3d487a3141a34a20a3c0370b45047674886311ced044e52a8a810942133c63d8109938a3b82070c9d71dc502ce2148e9c806f17e40898235010600dc23f801700260b1c1bd819f152e02cc084811d0662013c06e80e102ee3a2a070c037002e0474198811301c104761638017006e020c089823506f62a5c0598109040e093423f8013033e086c206811d13fe05dc18b9022821304247e040b39f7a400c80482070caa12940bc8931200e02cc1c9831703be1b5a089c083006e0b1c00b85f90da211fc009819f170a044c08e814702ee06ac2fe8be683571b446cf8a810be6133c04a903482ef081c21482330caa26c40bc87e50fc60e5c84e91190efe43bc1c38093075a19840c7818b0b3a19dc35e82a709ba074403b8858828f1b447e38d8508520fdc09885b4823b047410384031b3e0fdc5cf85ac823b3f1c6c283b7058a042a089cfbd20120b0421487e5213a0e1c267849f0aaa031a070c2c7009e0374459826c818f254c76c40378106005c16380c7006e0384802901f11ea1132070c2c7002e020c06380370bd2124c24881ab0bfa051a01bc0370da217cc2fc81ea806f00dc34484910916471c1cc85fd01c100de2fe8036818f020c00b82c70226047480280c7203d04760898177046a17e41bd8a97023905de11a82cd2005044e0bb9005038e1b446cd83f70be6044a0bbc8070bf2037c3688b851d160edc2f384850ee6042c1398d84823b25f4393845f0b59020e0bb80170106047470f85fd13a607161998e26823b17f4157408382ee047470f80831c3a0f743e7801702ee274c525818f040e382a041c08302ee047470f876d038a376a041c177023a387c16380170be63884004837b1c462d342f386210ce62b4486a8773111609c470e8a97030634a41988ddb079238a42fe8e270106382a138d1cd1bb6382c10382770636191c1648e290e52154c392411d82ee0b1c00b82710bf20472167c6d11a510476004837b1c462d3486a811d1c3a2a5c0c1919f1a5109c60bb86ac838b19340bb80170be638845ac8b5d033e1b447058d290a3a189c1b78287092a22643b981c5059e09c417b8a5c8517081413dc97f1b3505de2fc817683a736843418da482ef074c0bb80170be60b1c1bd811d152e0a2c13d89d30aee0024029820b099e00a41f384ef09190a2e198811d0be607ac17f827a83a7074c2a78177002e0a2c06e89d31d1a17f4289428b83a61c3c2a741d38bf20b1c00b8177051617f40e942ad899e049a0e9c9d31192279c54080dd1172) (ReplayFast.packedGroup 6 0x313c2f68fc503820e7c2d845a78822003c0e481c70b1a106c2d38547080e0eb60078633161a16840d585ed0416133c1d64547801e0b442ce86330bda16b42a38e8d03ea3a222a3c0dd0b5e07b42a345af83da3b922d6ce8f01ba07b477345a78b1a003c80884270c6607b418c441b8b1a003c2fa88b30b32167420d85a1801e2c342cfc11b1c45167600782d1023607b4070459998d6109a2c6c00f0e4e148e58681bc882307240e380191d023654208900301be401437380c68823067c09780c703da11f214ac29514a907260e380190a4616340e488fb1cee0b6404c41c987d6162400781c905b206ac160883b145a06cc27b8411041a23da16cc86f001e0b622c6c47d201e36547de80c70c6201cc4f98e1885b3155402482d9107631a4139813c8b13003c8ec45238032148c5398fbd1cee3efc00780dd1d9246541aa4523838e148c2b2857b080e2c3471480551a5116066cb8055203915fe5868dca8af740945868e248acb148c26682d1232a157406e8e9100aa34e22aecd5100aa3ba2168ce8501ba0b422a3cee703ea3b82291c019001e403c6ca900b00aa400a28fc4f507f1136e25d8052899b3a348ca848b81ba3b921cec44105be1b7c0f9839c890b1c9c21fd1cd0395071e0e3800f14fe0fd647d81c9801e06f41168b0d0e4e09ec00781bd016a07241fa8770839307241fac04910f20f9c47743659d123b8435c90208437088c3a541c78032067c063847d038e1db480141c79f7a365409781c7232904be7de876b025e38620e3c001019e05a429483f9157615ec1648137156a163421f418380022c641f98183044629dc0e641bd837a037c3b891951b9506f60e491951c3d020e06f81c6803b12bc10d4019803a020c00c8cf1023b00bc67a86890bf633f200cc11d010600740de802f11f600bc13d802f0bf617dc00c83f4837b3efc74184851b2e3a0c80880df2026037476d896704ba128470d85e1045a2a8c3e285ed20290476041801d023a0f940178cf0823b020c00e811d005e03fc0d885f7071640b400cc22f041a1dbc2cf801909b506c66d2868b1b3504762f48fbf1b2e40747418bc320261a1c80d848b202203740de8afa8107020c00e8cab19e200bc4f64083803a06c4041801d023a00bc13d85f7005e17c426680df06c9133681589fd20590476741811d090b037c06e90130dce3b6a08ecd97202218cc2424083803a020c69c8d97005e037c6cd40838106007408e8523099a00bc393851f064e3a1a28fc02f0e4e0fbc291838e899b148c80884858a3e3a0a08ec11d005e17dc1b280df0a6e40b21b2c5f70a6e3a2a08ed01d1d0618c406f80dd20263b6c03989f31c35020e00e81b0810300bc7df401d803a320c00e8083010204741b28cab19e60fbc06e8cb104160974267802919310d962f48cff19e61a1c1f780f319f904762428cff19561a1c67e80dd032632c200ec0830102007408e85e90a56366208ec39b017334e405c84ca803b0e6c04185e90102007428d87c1012e14a486d88d4803b0e6c04185e90102047426680970a52436c27d84771d0a304c60780dd1dba1b3427a84a109720d942ed8821003a3872266c39b012e15540de80dd1d221a1c74785f50d9a03842f784a1045e1f1474441bd8aaa2fac2fa86cd01c217bc250822f0f8a3b8208ec5e9182a39dc08e848b1f8104761cd80990173155404b40838172320c05c8083010204742428cf30c660fbc5cf8cf70bda06f467c44858dce08c62428caa823b337c05cc083010202e408e896f1b31047637384cc8173020c04080b9023a08d40a8411d94aa12844df40b98106020473b8541017222cc11885ed0bea20647e2837d1f9502e63738098810702e408e8c830106337c6558cf30a3f0fbc1c741578e1612bc0ab438f82160dbc10680e90f1e016a08ec11d0c4e0544040411d8a3e02e608e8c83023a02e41c7863119fd0e3e05c811d010232ac1c7848581ba32c21c7c07313e6326208ec0b9010212141c78631023a03747744485817215741ea8001008e0d863a881aa8173337c040838f117d026606e8ec88103121404083610a8e23ec67a8d9b073617a40e4901f07de026486d8a8d13d61054294881b1c3e02e484b8861089d151e242808106c215fc67a43618a8e23ec1b0839b09cd0d8606f8e8506c234e22a3c4e7076a1dc2040c08119ea139c040c8fb090a151c2b28633010215fe1da81c88acb15046cd455d80920f522a3c8fb0c4e037c2a08d38890b121407f838b1b3633d42a383d6890b23ec24290331b3633d43188541a356059a242c54101be34e4655810b090a223441190bf02cd154684e90830de62e022a3c39b0bea40b4117876e87171a2c1c5454181be047229ccfdb0d063f5a29ad00f0d06402a06acda51a5203546a842f78ee6447c17b8e0a8a5f17ac86a8b0d15522452296c5550dbd14ae1f68a831032206c84e910d111a06bc1e8451f8a3e3f02118ccdf1b0a08c47e0451f92de337a28ec8c903a6122c27d410189de05ac0804519a0321a0c80e451799f61a0c67f44f3993e0f54719413594e63f347e081351f86361429a8c7889e33efc80a8d9702e2386a01dc03b145d03be0778cfc89d713ac340851889d740fc2f6903881370fbc1cc809b035e436a274c3ed11ea0624282903484533f1c1e7822889bf207c86a82628957))))) (q (q (q (ReplayFast.packedGroup 6 0x74005814302562c3420d807d0a8e0eb2095c02f0382002c08d812b09d617d481a801501c104ae005811b005e04ac8968e23152e10e20a1c02f001633ec678811b01c61a04166912d1931040667f8cf10e0e33e202fc02f003a002c02f8e911d1a0b04341912d0afd017e0178633003a002c02f8101161a17ac40f808f027e40641b69000827f25bc09cce19232a031a047ccff19f6023c6774101919203d429a407da25a386a02fc24100fa00740058b0d001618fc0a182a1225a06ac277816b0082153424c88e5027e04e418f805f0201090603e801d1192276c00a80dd138d01f6017801d00fa0904160ce831d2232ac7468e810d0625ba120c02f001618cc7418cab1d1a046c0fa867a80fb00740058241005e18cc03e9019203a4004047c3ed082101f601786150c0618cc24982c10bd60f6c414881f070a133c047807d059e0df453a8cee811f18cc2f588290706105c3cf81330d66127c07d8b490a52403c603900b09fa023a160c8c9057717d450042418c0600bc319801d0576090435988c90f3e0f6c3d0837d059e121467f42bb805e18cc0059019203a1a0c135d12d0631090600e800b04822324586912d1c4d090600e800b0c06090458685f5225a0b72120c517225a302c0fdc22d091d052e3408599203502d605a8e8880fb410c22b900c803b007411a807d11f636147e0801901623efc7e48e7702963ef4257810b0bc20f3c20e8240829736147e083f31cee00640588fbf000e04747e2814b04520d5406e83ae829739dc05780dd1c1607b4764407d80fa1c9c0a5807d003202c400381fb04d60d5c14ac08d037907ee69c8d9b057622046ca414b80fa006439380b1000e163409ac3f102360d5a03ec235003a01f409a8d991d0a400c81284af01ba042c76e8c6b04ad04d603e801d046a04d4322823500fa04d40a58e811d1a0fbc34080f31d1d052e00c80b1046a01f409a801d01ba052c0e0c5990b2a40620a5c20d062e001c0468c810296180c2f784ea8297052c359894b232a07120a5c45108ca465404d8e20826b34e46d08d95095e0c5c86187bb0a522bec0fd407d846a00640588007003a047403e8d992042083409a85f504ae0b442034135a0460b440e08a97098501f605881350c8a02c4003814b07e6037402984a1052a0b0414f808d04ea0a3c80c807d20290a560e085f5038a21744f3414b9d063a3408d86810cf504d60038d970236367c2fa81fb0046368a00ec14b003a0a5409a401d8032052c53984cd06660cdc4ec8e771f923f3400e8fbc899b36648148e8509f6400c00e9024866f02c40038333066e3a4480e9045011a037471491950ab90cde19983370a3a125219bc53509290cce69c8da51b42365418b8410826b04d47de414b8666006405889d9001e29cc7e08fbf1b0a3f3419b814b075f217476443338666006214ac17b05290cce058811d14e60ccc808858120310cce00784f705560f6c3b987970666217416884cd075e157406e814b1d210cce00787511a520ccc2bd80551c5113de0e984fb011a302c42e89c70df61b62046c41f01190ebe6d28d9d1b4236646a88a2511b20c6a0ccc00b03310e761f984d286ef2ac453c8376814f0e7436f82df0e9615f405383ae871f0fdc1c744c1882a177a133c82f04ce318a24ac3f304964244874888b212e2222242c72b00c90de6346837888b31e3c3b9842380b604845dc4411895e1a0c3dd43f59b261a0c6c743798d02211a19ac7e70a9620f43a989d086070d0c42b822084d709ac3198726854b1d446e542958032001c21f827b0b1a29cc135c47d0e4e0c9c23e872707de0e3c74341c7800e079c19a8342825f0a94260411f86f20ddc1df8458823b079c1a18c410782256c41d83030d4a09aa077d1d9239a378a05ac3431076310200cc019016a337c677811f023a003c678812f09ce33d453f80ef052a1acc679811b01c504be007851714fe0f9208fc0b5003233bc0078cab19be139c67a80dd14fe32c48ca8c99161a0b6467940d388560b6205ac1c7003204bc00780b511f639dc53f80dd13b20f3c7648c6b1f9502d600c81c7025e003c2f4819f07ea047c0178a7f00a60a5409581c1010a08b41608aa3048e093439d8a8b15ce247c069893d1216039405a8d38838300bc00781c11c36465421341c1801e29fc2ce859f1c3904ae0078a7f0bd2067c32685ed0bea13ac0e0812b038a0b0427b873b03fa245c516412b8b5a1a0474680dd0b5d047e00781bd04f602d408f88f10bee06942118484823f003c0de822d023e04ac2f685f509290fd600c81c7025e003c1fa802f14fe074c2088a01045e0e3401385650b120b646058427016a10a404845658032071c097800f07ea29fc2088a0103a6159427d8423181510460e38019025e003c1fa8a7f0bea23221fac00f037a06c41eb822d016a17ec47883f5025706941c6842902550fd62fa83d6825f067c6ca847d018e0fd4373825d025d0fd60cf853512b240343668afb09ea12e42aa85db025f04bc80142ff94fe0a520e3c019038e00bc1fa85f708fa162447d81a5001e17c431682fe87eb071c017801908fa1c9c47d800f0a4507263a881bc838f071c0e48411001e169c14a83f48b4f07240e385a711f63f0473b8d851f7e037476481ed0aae082c7058afb099e02d420f88091046209c3ba87930122) (q (ReplayFast.packedGroup 6 0x5b60638a7301060e8c005852b033e32643b483ed027101960638a73010601940b6817701be40ac47a8e1e82ef032406f81cb2056177c1cc841507da20ca0b6c065018e29cc04190a902d6382c0bb8fc482d7002c08f82c70285047e19881aa80cb031c041811f11f60194071841f045a037c8158157879a33d208fca73023d04d667b81771931047e1d1852b19ee23d464c40c7810604d408f80c681530d0c109803f019202a208fc083023e23ec2c681558bde0f5a09ac1350106031e40880c68287107c415883f13be202209cc41f027104d6041800b023e037c47d81cb037a40ac2c68331083e08b41e683e4823f002c08f409b9f86046c816409180820324223816c8107020c8088091010623c2048c083026a400404885ed202e365c1ff8fbe812304d40418d9720224004048901d01363efc31986448137020c7df9015003217a409a90012022365c1f784f10136213480b409b800e19348ca80dd0e1102461f7862f0c32404c079901b0d0e26e2041c09b0106408c09a900300323f0400380dd08860e341178edd0e4e20ac4108027232a0ea470e8a9720420e0c04881e71731020e09a809b200636640418fc1046a0e3a041cfc10032001c8018d990bd217b48108171010504e60d187590311026e06f80dd026a050c00c8007046a0c5c09c80c71dbe3b241a582eb01c21e3c04d85ed06c904e609a8317028600640038235081a067c0aa91950272091c54b824d14760d4462782f7107d055600c8007052a23ea09cc007232a04e4046841f118e3ef44b882c50bc104e609c809b029717b471041438032001c11a8d851b36365418b80dd05d63544079911f232a368c694852f118e1b044c4413f83c61c8209ac0df025a003c7e190131b360a5480f412d801e047e53f801482230fec431811e81a70b0c0cb40b580e6031a051d013014633d204ec41f16d1020e1688e1c80df367c64184611b39006e1e081e70686088403784a2802b006c096801b1cee006c7df801b0106001c00a91cd0131020e00a801b1f92006466f804306723ef4509832b1f9a0ed404c407d8da232aa00dc01b1d1a189c0418e8100fa3a0c0178e87026a0a9c69c800b214e0a9203ec015100a3a043138e8d002a006469c800707ee0a9c03e8e87013a2e7c05a409d9d1a1a040928e8e8107003c00a808305fe10fa041c00f0036005419c807d8c4e3a3474886830ea2372c84890971a7246541718bb8803b01f4884401b81a6044400d84a70016189c0e4401b803a0444069800b01062e140e4809d07e217bc00d840281070444069800b0c9a0fc404181c88223005406982a9005e034c005801d002a0fac0889019203a1cac0ab86830b8a0f9c3a882751c36066c16f81b30c02405a088c3eb002a034c021800b009a0074088875101ba0f548e6895482232324077c0dd0326271a069c0150032001c21f801d002a00bc0698d97203208341fb84af178a055c76d86e72039034e00c801d002a034c5c280ef02221b9c2a980dd15f6279a077c0070ea20f6c8489083212e03742e180ee8223232450081d30bde08bc1fb811113b5034e00e8627002a034c00c80070ea203748ec91cd1bb5034e2fa88c90486050a00ec01d08fa005419c801d002a02be00c8007087d007600a801d001602bc31380d30ea2476470c40d3855214d2057c339002901f625b806110de10043518ad710a20334218401d802a0064003801d00534734063401d802a034c24580150032001c17f83eb01a6007406e89bc803b1d442c481aa802b00a47e0802911f600a47e48e77002a3ef4257823507da1eec01483cf1f9600bc7df80151f7a12ac114401580523f0400a80290259005603e801d0052002c7df8235002a0f241aa40158052382c73b801d001608d41aa83cf04523f2c11b801506063f141868815015d005666f83731f8a037400a8ec8825720440e5407da25a0072014c0290e4e00a4742801d001601f420384fb04ae03746358edc80fb002c16840298052007403e812a826b2e1c743412b801604ac586800b037904ae0aa8293214a207c1c683f080fb00a400e800b00f9038e06f8e1e80fb148c09a85fb01390196005805f810a06f2014c05f003a00a4319800b00ca2c3412590bf215238646e5836d1c490196014802f0016019480c90011d061a041b6828f103e0e32032c029001642a423c802f00ca149c27588f50389019635985f508ca388c54b822d09d100a6014802f0c66002c135800b023600a45868065215216842fa80231c4d00a6181802f001600a480c90150d02406c14785f52152386c54b829f0986089444288d880530194005811b0c6642a402984b7066a127c267807d0d66071401484ea80fb133c319807d0bea050c7138029901200a441487e9110e2364491407d899e40fc71184ed00520f9c2464065805e18cc005807d04d618cc03e879f0f42002c58683030026002c02690a9090215ec2d08dcb1c521cac03285f51c4d01f601785191192002c08d82ba80bf017c0178633003a002c03e80e31d0632ac2958e8081c700bc31980e30256406480083ed095e052c3dd412b88f204ac586813e825718cc09581430a5640220a1c64d0bea13aa095c633090604ac359852b08c904ae293851b01ba279a071c02f0c6633ec6788cef06da0fb440f834b132e038a03ec05f005e) (ReplayFast.packedGroup 6 0x5400c809f003e0274173808d0395029e0d280f701690236116801f040e02344c281b106620f9204ec03b002a006404f801f013a12fc37182810d9a409a04ec22d003e13ec1038667083e26140dd89570a2e1c444ed403b8032372c04e803b01c6372c00a809f040e0dbc3e780dd2326376c2158e248077005404f801f1c5200ec605842b0355027600c8dcb1c3a038c04e8015013e007c7148207092a0f741438d290f9e06e408f82270e19027600a809f003e38a45fa868b1816239c70f403b8d161a1c72185f5089a005404f8207132217bc71f40198076027423e88f10032102c0538113225a03fa018c031022740b408a8cf4814f007c34980a681ff072c0d280df04f621742c88caa81ef0b9c179843c816b1c1c8194019803200c40e580df10ba01b46554031803e0e2a00cd01f0032072c42e806d19e90066743801f206644b46cd80dd07e600c442e801919e9027600a803b120901b60dc83db126a43fc84e809c800b158c00280910ab501761ed805d213a420c0d981a71892088c1c98a46807700ec03680f7016a0054797801f1306400c00a8f2f01fe0cf4088c1b9050d03fe00a8f2f003e125480740f7802a03dc03a817481ef00544da84cf14fe089c07b804f01fe007c32c83930a0e0e14411882701ba1e2484b910d1d0a060c69c40ff802a27ea07bc22700d1034636f82df165e152429f83fd0972126c2dd8844819b42a401f84bd02d20fe427784e506b603342b040c787a6029602284bd019e05a42a6814d06b603442b0406d8076005405285271e5e402c15587cf018e0cf40dc806c818f005479789991d01029601d80a5081603dc00e801500ea031a07bc01509a211ac36f40a580760054052801f119203dc42e90a9009e26cc102893b021208841f385eb211a1e3416988b081ef0294896801f018f2324057c2ab0f9e02bc10289bb0c1502be00a8c830b26030a052c0151e7a134479d8f310bda3cdc0fa8cc110ba22da04ec2910615025642383790de101a642e8045019e05a4034854307f2125c272835b03e60f141b8403b807602d42058094803b003400e40958d9a2bec2d484b7074e214201dc03b003e00542fa84d0807717d401d90032002403c3839008807700ec2fa912d002a13448ca804f13661b3427a8afb0aea16ac082829111c2038201dc00900531b3427a8afb0b52091200cc1b90e7a1bfc4b140158076201401480150bee027474085f10129005601480a5003234e473b820d1d063a3c003803b239a393400a85ed1d16476429b87611b961b0409340158076005401480191a7239dc31380071d1247640b88dca814b00542fa85ef0129026669c8e831d123a2c1fb83990ce618843d14095805239dc69c8e8901323a2a00ac019000e00a401d80151d02047404a843e805300ec014802f015d027600a803b003211543a283b1025d026e67e868719fd02661fb884c80530064003803b087e00ec00a802900320d0c62081c7068202643738553188a1fec52a4099805200ec2f680190bde001c8e6809901ba03846a88beb0a6d00a601d809b0dce026401d801500320254003809b23b200a404e862709e1027601d86e70225026e00a803b00320254003809b005202747df8fc51b0a3f1c1cc83f7174a206440d87970f361b4a04ec03b002a006404a809b0052001c06e91d9239a03846ed8109043e354204dc3eb002a00ec00c8095000e17d43b6802923b2026c2f5881f013a3efc7e28ba51b09027600c800706c1026e06e8bea8053001c014803a812b001c09f8943097e0bfc08885870a921aa441a84ed1525020e1cc897d014a107c6ea403b80763a1404e8083013600ec741800b1d020fb41d18e770272372a041c03b013a3a040418d390c4a031c74780951d0e1a241934095812a3a242b38812818f34e431280f71d0e0d34193409587da18941cc8b9f012a436c26784910a52127c743409d813a026c01d8e83018e003c312812d1d0e1d240de40c7813a00ec747809b007639dc01d800f1d06046c2fa8e8a813b00ec041803b1a72003c00a8e77011a29fc0de408381063a0a04dc02f025500ee01d802f025600ec041c0b1003101966cd86891b4500ee01d8083001603748cf8edc8077020c063803b0106019404d80df01ba027447d8fbd1d92259c10583310942133c244409d81fe027419881ca813b0e8c04e40ff801603fc0d1847c81ff180c2f6847901c233e428d85148137005400585ed01be29fc04d403b8106031c041806501fe037c06e803b026a0cc47644135a152027470f847d11ea40aa04ec63302d500ee06e803b19be23ec7de8ec90746259c70584a1013900ee06f83a302ae00ec67a80e303f640aa01dc633026a0e6c01d80bf1c4100ee01d822d0a3606aa0abc19f200e1dac677848f1c3103fe00a80830016037c06e8a7f20563b7c47d81bd0082444420f822d02ad01960328083018f002c8cf842681530e6c05f40658106031c032816d039202a407f88811f8502a600580a901be387c1f68139845a04e2054c1e7001600540f280a918920e4c24981a4839329cc1d181c91c16107c4b885ef182907261d1834303fa047c4918773028505b6063816d01be068e67a839b034602fc70f41a399ea0e6c0e5818910320d4a0c4d09d0aa21d34446416d818e020c0b68cdf07360e8c0bbc0bf1c15))) (q (ReplayFast.packedGroup 6 0x1400c8029003e407434380f5203500a60028013802a3cc2002c019018e004c3468005005200ac018803b07b6420c2f5878510521b4402e84e701be02246e5405d99ea022470f403b84f608144a885a2806300c4854803b039500c6346802b2122425c00f827b040a27e40fb821b034900ae015869f0b4500ae01581cb006207f401d80c90bb20f9c39384c1109100ee03689ee8063092c8779091212e26ec0c581f7034201744f7402b8516092c8779091212e17ac3c6818b031e07dc84681b7036a08ac174872704f600c413f40298032031c0029091212e007c0cf8029005600ec02183d500ce1b4404340678bd620a42aa849d093e128426787bb00ce0e1a01dd091212e007c07d83990eda035410289f912a2052c711402b8032031c014800501f60e6410387ff00e604242f680e08053006406380050052081c2f590d5103e254431c8e1c8053004c00c80c7000a17ac86a881f02a200a4854863919e500a604280150052013c06e82072122425c00f908d063623dc04e90288053081c0149091212e007c3ff81f70446029422780c312d2408a014c015011d001600c80c7003e00ac0148005007602bc103822d003e261436883e48077081c00f803b087a08bc4c290a907c900ee00f82df07ce42a456083e4800b00a400980c7003200ec00281ca8077081c00f82e700760f5a002c0c7003e00a400c80990056081c00f83d702d2026c1f280c9000a024418a808d0bbd026e0c48a6e8133029c17340298056031c00c802901321b4404d4099808614ea033c3e7076500a6014801500ce013c06e81ab023a3a12033c02b0662019a01dc3ed132a00ec3a18e2080cf00a400c80c70132326408a8cf2805300ac0098019018e019c01440eb9dc60b4c8204067803e019c854809b8462026610380ea80cf019c2aa90a9012e0e6c04d4029803e005404c804f01ba42a40148bfa8133007c04c821908ee114c0668be6813342a467980cd020100ae00980c7003e006401581b1013202bc4d7815501fd02be5ba8e1e81330d740e5801f036208141eb809903ee26144c883e30fc60f9418a90ef101a1aaa04cc3d7045e17d421e402b8026031c00c809901e202bc077801f035626bc015810901ba17bc5fd40f1818e0064009876d015d03be00f8da51a721a1c6d181930995026607880c7003e3a443438e8f0032004c0778205015e0264171827d037617bc74440998aaa1b7c2f7809881e3031c00c801301de02bc03980dd0057081400f8beb0d9a17bc2508109073200aa077cd39015e1db426540eb81e2076a071c265096502be07780e301d6041c10280af0f9a1f2c40f90d5212e098c4918e1c820f366408a8d2881df007c17381b107de08143a180ef01ff40ac345903a81df26541eb40e3802a03ac36580eb002a038c04740eb803e3a147488d3907de1a1c10287431d1e1bbc74440e3803e02940618205015e1f343e5881f21aa425c1318160818736646d287071b3d02be102801f175a063c05783ef006203ac1af40af88ee17bc810408f86ba0f4a043c76919fe28ac6584013818e0064061808f010e004c00f804321520f5412840138026021e103824b21de25440434013815e004c00f808501de01cc071827b01ef27e40d240ef849643bc848909701de08140fc818f118221d2077cd3901ba2552061c08f018e007c0bd88c901de3a443418e8c811f006406380f7011e3a1431b9024811f006407b808f05262c8a047c01901ee031c07f83db002a030c027811d035642a404781b90736041a061c019018e092c87785eb1052046c0618331011d030e4ee8a4b0185046e06390a900da023e00c80c7003e0d740478caa81ff092c877818101fe0f6c8419091212e17ac86a8027105208b44a8841f02fa078448a9139131224240b2820303fe024c2b58597072e0e5418782a316722cd422240ff849643bc2f5878d01fe00c404e40ff803e0d7419940f7818e007c27d80ff138e03dc08e811b1815047620f8128823705ec46490a9005103de063801f01ee006207fc0c7003e13ec0bd801901ee03fc6058115845a044e0a18773096103fe0bd8219119103de28e817a818f00540cf802504da03dc00a80c701fe3582063c0c7003200544e083271e6903de0638015004a027c00c8f3b01ee01d416f8f3f07ce286c10681131ac103de063801901ee044e00a8f3b1cb6248406e8cc106623ab207bc0151e66031c00c85eb103e3cec6b083ef06ce12bc72d40c78032031c07b80ff802a22dc00a88831e6a005404f80cd004903de00a809f16e626dc79a80751e6642a42958cc0818f006400a80f7004a396c06f8f35013e0d7406388b681ef00545b989b703d63cd403a80f51e65038e0239091212e17ac3c6844105be0f9c3dd80e3040a01641d581f681c72e9c468409d849643bc84890970bd643543c682050e7e28741f7805900b631740fc89bb031e06d420b80c5024215bc1788a350291023621b887c807708b420f8956806308141f7805b01ce063a008c0a50021006600a8019013e00c470c801f0d3e199c4c181bb0bde401a018c031002a006404f803b0d3e007c80e8bc30d061a1c809901911ce406a018c03b002a006404f869f0076005400c809f003e023404e83d70bea00c405ac009087d027600a809f003e05d400f88c90cd217bc4ed408d8076) (q (ReplayFast.packedGroup 6 0x247c080dd1d6e082c27a81211f05002638c8089001a0024019c0691ef100260048089136a019c37a84bf00661964488849c8067003400483e7136a089c4e98af30a5203ec41b878909ca14f40f9809f006635cc6678dfd01c2228a019c02f00263efc2c28e0a801b12fc0064009897e216c004800d8d9a018a004c9b5097e0dc45798943001a216c044806700120ee401984bd009e02b47bc8f650df635ca056c013117100264da8af30b4a12fc1b8802f11ce250c004885b0112133c03386f50f620e2418e85b90bbe027c056806900263efc2c281d0815b12fc57988e700ce1bd4044831d136a0dc41c485a50f6216e42ef8dfd01123de401785851eed022603386f502e902160558e6680d3004c7e0406780ce12fc366871900c5019e0338181005e3e7473a8af3044e1c642948d831e3605d47bc85851bfa01a40448ec680cf06044e989cd097e259c0178067018602141c98757074a153c00b8529044e3de42c28182810b019c4e6818900ce02b403380c303260f9c25f8967005e062c042419380ce030c4e684bf12ce00bc4a189b515e6216c00684cf0a52153c00b8f790306107c1c090c72255062e095841f10724274243838083133de4056c719002d019e1138419097e259c0178a7f001e2bcc24d88f90a9e14a426780ad00660ee436680631ef2060c45b80e100ce1c7414141839aee39ac0448f12815b29fc00784c7083212fc1b888f908122bcc2f180ad12ce1b34031822307ce14a42a781831ef2038407d883f0ee629743624183805e134411f82e0830312fc00a818112ce007c45b418180263f320bec0131eed05ee877810082e303e46fe40378da23de2009c0370025001601b800482db00dc1464083806e020a0b5c0370a81059601b84f2828f00dc0a34161806e27c20abc0370859055601b83d482a700dc20740f9806e03e20a8c03711f9053601b8348829700dc5ab413f806e10d2035c03700d504ee01b8152827300dc86d410b806e042a09ac03710bd03ce01b80f2825f00dc3d4412d806e25f2095c037122904a601b8c5c824f00dc5144121806e265a08fc0371781047601b8b9e823700dc1ec4115806e27aa088c0372279041e01b82aa820b00dc3cf4101806e092a07fc037212103f601b864881f700dc1e840f7806e192a07ac0370e2d03c601b865a81df037475f40e1840e2e8a036c4a10eae0e4c13a869700d9037e01b8150817b00dc1068bc106ce206c3c59097039a228c0fb8bb9017a2acc188834481ab00dc2f540d3806e2854127407f968a01fc64d408f801e07c2015c037041e00aa043c0371b9a374c0418dd080ff0e6c1cf8e2e80c306ac01b80c3002a37f42fe8bf500c21c644e08e1880c31c6406180151bfa17f44088bf51c3a155424e84a11c32382c4df8d2880971c6403082d88053003c38c8053000612ec04785cf00962044202856908f601fc10a80d3001e014c25d808f080a15a438c85f9010e204463184d50052131429040d385120cfc493407f801e20bc15e830100fd012e00780530976023c2e787190bf2012c2ab80d3105e09cc15e8c6902760a2419783070e45034e8ac808710761ce41338722805300a424f40c3805e386c06980c31c45031e1c1839312c9030e0618359018e3872061c0d3018e030c0178e1d01aa2a5c01b87770be6388206ac0d5038a034c71186c31c3103562fe80c281a717e406140c7818617e415b802f018e030c49f8e2b0be638d471b82a91a56383c064c0370ce608341fb8bc0818f24fc70c80c30be6154c4818e20818702c46fe40b5806e0e42058c015003e027a057c1d9187d023e22d84e5011d029e07e81050d6a0afc069409b808a026c13488c28147097406681ec813b0afc161819a8137113c54e88c28133013c01d4075802a01d2048c0151ef1019e06e8ca8806f019c00a83eb00ea007c01b406780ce17e45c2408f85b6126a033c6271ec901763b68eb48077019c06f803b00b9023600a8e5f1cb218cc063403b802a396c00f8e91007623ea044c625177d021e43b8a03105d0216735807d81ba3aea036ca3318c5019e2fc8f7b002a1874819803b1f85017602e80df0bf2399a02ec5f91ef500ee31880128063037476240298a960ca200cc20f0739004e00280310bee00a400c8013005e037c01d805d064a069202ec07d1a7100ee00285f7002600a401780f68063004c0148019000a044423a40198026001401780290032407c2fb902d064a27e419d8cf48033004c00c8029003e00140178679206500a60028013005e007c15c4019803213640024019800a00a4002802f003202d405840198032004c002802f04f6139c2fb81b90b1e069200cc005005e00646cd8029801a00bc8cf81ca80330014017837b0032028c67a80b5203d00660098005005e06e42c786ae802700542198005803200a400980050062405c4fc8d97064a0daa018c01300520aac3e780050076004c01482ab0ee600c423f8019003e001410281f712a2088c3a58e1a80630014809802900260aac3e7803100771a7c1038e1b13762692018c01300520aac3b98019000a007c80e820513f2254418d90170e1214b470d4019800a40440028029003e407400c80130cf100ae1fb876309c5004e002802b0026007c5e1901280570014014801f203a1a1c80d802b20222bec2aa84268057) (ReplayFast.packedGroup 6 0x4434016802b008e0f2c094812b07d214a402b80a50132004470540578056013470980cf1da1011e02b807507ee12841b3881f005a00ac02380590aa615542f78ed7024e3b5202ccedd00b2049c16b404780ae01d41fb84a106ce206484e802d1f8217b47e3849f099e257470580470ce1015e03a83f709420d9c40f802d005603341cc8ecf01c6015c7f1849f0dce3fd409384f51fe5038e016802b019a0e6476783f700ea12841b3881b221a0134094812b0a52033c70840cd87ee01d425083671036443440c909d019a04a42948190819b00b401580bd812e023676485551f8101d61fb807506c6043440c407580ea1ca41cc839b005a0fdc04680f703fa083c05e8ce51e4a00544d08f6c817b17cc2f68025002a0d0c666408d893a14a4015888f0f36435409480570bde127405e80fe80eb00b4015808d21aa01d4769849d00ef14a42aa81291fcd01d61cc802b093a14a409480570bde1ac413a80bd019a01d42aa8107176a01da066c6b104ea00ac32681070f9e314401284d7038502f605e8ed51dba1a1c2a98ed6817b259c2aa81c0811b0e64016802b011a2d3424e849b099e02f406684d7182903362948c3b0c36015a05ec49b099e12742948ed30aaa186c7f3408d805a3f241cc802b093a01d42ab808d1fea049c3668ff2811b1274015839900ea15543e686b104ea314403bc0cd002a17cc0528f6e80eb3b3c2f68ed080b3155c0d040579fc61554767402d87ee00ac106802d00ae1de402d839507321e2c3c687e9111e2c645dc821101fa0bbc2b8825500b20bd444f88cf0e5e1bfc07f40598ae21fa458c8bb906220bbc0df88d70e5d015e01683f7005611fc02b8211111e224440f877306c62ee41cb82ed00b1015e02b80e90ad9015e17c820d07ee01dc0e6805700ea04ba03bc2f907ee1e2c40d807680af0be41fb805700ef0d8c03ac39700b303a42b980e280af0be42b983f71036207c84b81bf17721bfc08e8ab3114e1edc0748148805b08341fb802b06ce047c40c881b1042207c84e878b212e1e6c3e781cd00ae016c58c8bb90422097c23482f90af20c4403a8059037e1bfc009811d156602f4407889d114e22a4450802d0fee1edc03b91650116052407380e5052e2c3c0e782b30db6140c286838080b30be402c407585f2049c02cc8d703dd00ae015820d07ee01641b3881b0f16425c2114059805601d41fb805908fe128424d84cf011a06b41b1408d811a0fdc10683970222224410881230f1a1fa45dc82cb01ba0ac2091d0ad028a016a088c20d08b102361fb820d0d020484299825880eb01d42fe802b0be640e474783990ef901d6015801300b23e1403a8f79024a3e0a03ac3ef01e63e0a015c02b0d8a17cc03a87b907ee17cc2fe8fc501563f047e5806b03060f3c20e80a51f8d01d602c8fcc8057016400a802b011a3cb403a8f22811b01641b4402b87960bac3c7802b02462ebc046402b85d61e3c2b3858b079604a409c883707360e64445802b0119016623f88b905a608341fb8bb90fca1fa43f191190f1a207c445805700b2016c8568ba502ce0d8c1b38211022203f42338573072e1cac12f84b310a6213c8b18a3f14f61d9c47f82f5084a0574119809283870fdc00a8f650bfa305408e85b483833fac3438fe8837305e45cc84a4810b061c04241b780263f3473b8cdf1f9206e40b841b59ef206c60068f0e80a3007c028408d81ba02320d7cccf215235ca0d3c6811f05068e4ec80131f0a1a0c7c041a18aaa3faa06cc1711b9101ee021800b00961004437856901b211ec236807b15ad066e11d823d05c9056e7bc84191f0905660ad84f8819b0094008809e814b17b400a80a50bf221a2052c5f9102200540048091019a02946fe8f75005e3ddc47a8f7c819b002400a8f751022005404884bd04ee03346fe815902d2028c294851f17e643aa066c015012200bc054cf770152333a008c009232a0334008419380263c3a0bec02f02fa3efa0a3c1471e1903b60dd839916ce140441180ed110d063e0178e1a8317107c415883f101206bc89541718d0605c2059c10121de083c1fb810b031e1a6408d408785320a6c172408386ba020c05980868313333c5bf8f7c82f705ec8c9418397760d42082cf81020a1e847338f75158a3c3a0b5cd731eee05ac667416d9ba605b471a408d86f602320c0c0b116c105fe00984e082eb33a40048ce0827704ec7b3417182fe04020a3c0151e3904ee0048f80800b00540028f1c826f00544cf40fb851202ba063c045026d02b673380dd01463ada050c0091f0237f40a385f51f05019e6358eb6804717cc007893f009e028403380228143003c00480af15120a2404e89cb077e0eec26d845a80cf002401781c100ce24fc004801504ae17f47bc406780ce002400a800d0386002405680c3046602840a1820b0ee6133c52e83130c82181a056c00f00124654050c5fd13ce03742898e8c80cf24fc033800f0046013a044c41d046604ec0504067802a17cc031c00d1ef1008e06a88290c9a00bc0118cf320420e7c1c182d1152d013e49f800f002a00bc7bb85fd000600a402284268047035486a8829009d003600680091f023e14341802f1eee399c0b8800f232a037475b400d80123e047b2800d1efe17d47c186810045003600690d5105200bc7bb800f009f1074063400d9cce)))) (q (q (ReplayFast.packedGroup 6 0xf9c24f803d0ad1014e04a8e19009708cc214826e804f009c00c8023002e003c0228033005e467c4028edd152e387481385112051009e00c8023002e003c02988c90032008c00b8063008a00cc01381ab05b23872013cad9004e08cc21481e90126133c0ac40238032012c89680ab0012008c00791d90aee4654022803300ee0064055804b145a06cc89680630012008c00791d90aee4654022803300ea08340378d9880ef00240fe883b18c606cc03ac25915b223dc86a826107d24082031c009134220ec05740238096006402280230155012e00c8045006600b405583a30096401c6ca900f041a1064801831709a5012e00c80ab07460114019802d00961a1c8038d9501ae10bc3c180732005012e00c802d0a890066016804b1eea018c00c8187009601b600781b123b23de2031c019009600b40368045006637f403a8f750d063e1449f806280eb10a41198ad901fe05344149097070626c41c980cb041a19cc7bc8f8b065a35ea00cc045009601dc7bc803300da01d40128f7d022e00640d74077805a00cc022806d009601d401283cb02b61a0c07f909700ee038418d807b0ce604fa03dcf8b06463afa03bc04500da012c01980750796056c341870b21de0094854820702f639b443f8ca880eb00946fe823308ba1a0c7c2807505522a0407084cf1362241c4ae40759bfa044c7bc406d805a012c02bcf8100123dd2025c0130065011602280770065011603680570156011401980d50f1a035c03a8e2301f2408c49f804b01d501d6007919523b23b8c81186b91d1501b602b80ab008a367c8968e2301f2408c368807a808b011401985fd00ed011681f80570012011202bc02d20110116340903c806700cc012804500ae3f1c00a8f650012008c4ec40578066009402b80150bfa3d9202bc04501aa43540198025001e3f1402b806d1ff238541d191d91b220fa47f4406d9f8a00cc012804500ae00b47e380ff101604043ba80d51052003c004867300da020c30680750daa10747f391d91c49020e3398393073e15a41f3842103fa28b44d081b3049e05d203ac44b06fd01b633981010f2a1dd406a90d5002a04ec6fe86d501a618340d98393011e15a44a0815a80af00540368f6f00ae3dca036c0f902021e54004806d1ff23ff47f48429127e054c7ff8ceb03b2023a036c0f902021e543ba800900ae3fdc7f286d5127e3fec395869d00da1a6a02bc0ff101604043ba842902c60edc33980f107261adc2b4860f07ce06cc4528420808b00b47de40339f8a00b40c380ab00663ef40048fc8806701140198f650376015c0588e17030210a453240578d061f1c06c40459ede06ec00f8e7d02e23fea019c68d00663d9c0dd801f0a72040425a90ef1596057a019d12d008a015c00c8f7902b6102c341803280af06ec00f80571cfe251c7f580dd06463b5a02bc6830fea0402022cd710376007c69b81711b2500ce25a8ccc805b00b47e2802d00263df40558033005a002c8cf8108806700ac6ce802d805a0e640158d9f017602e46cc402d806600b402b8075008a01d400980771bfa42a466781170746009203ac39900ea142403bc0131efd015e019805700eb2014055405780ae00947b280ed1f8d015e00a8f64808b02ac1d1806080670e64022803301560e8c0bb8fc0806700cc1f6898b1f8d01161cc804500ae02fc0488f790cd2009202bc0450066015c0098dfc80af42a402b8025002a02ec7bf405787da0e6450f898b08dd011601680ab074601841cc80bf0a12408a016c399005a015c1d18e25017e01d40228fe680eb0e6415480430da201d40aa89d90a122802022c399017e157c022906c80af009405580831f0100b6016802500ee02ac04180571ef1020e00f81bb16ce068c080407787320fb405f80c11226262c40f818d00ee067c00f81a280ef016c8548cf880b708246fe404584660612016c05b0746002c1cc919f100a01dc76e874f005a0c341198fc0805b17f48378681008a00b203bc399017e02ec2d940758552145c05a405b874600541cc8dfd017e024402bc2a91f0a1a0c05a40458732048440f8a74805b020c096402b808e083401683f70056286c022819f00ea015c1b3811f10361e2c84b879b039a016c58c8bb90422094c23482f906220b544018801016e1f8453d8077018a08e432b86f680ef11a44d8808b02622c4202bc20d07ee1a4425684af04e2084444788910f1a1dcc02d8bb905da015a03ac047041a0fdc0168a1b00560dbc12c810b02361e3c3b984ad095e1cb402d8b1900af0524188916c808b011c10683f7005a286c01580131f0a01642ab804700ae00b4015801300b201140d385f50ace3dfa02bc047005a00ac02b805980263ada02bc20d07ee286c0098f850dce3de2022c20d07ee286c1b78259021602cc3c782c90942016c4b381411f0a04f400a8045013d011e016868d0056011c294805707ee43ac5f284dd13b1015e023802b0119011e023802b1d91011e24e83f709420d9c023802d103e04840798fca808f00b41fb84a106ce207c0908afb1fd21b9c1958ffe805b0fdc015804d06ba00b403a84a106ce206440d909d221a011c769807700ae3f9c024849f099e0e1c20a83df14a61e042094057805a0fdc03a84a106ce206c886804700563b4c03b804d0256118c712404787ee01d425083671036) (q (ReplayFast.packedGroup 6 0x7400c802300123ef42c5839b017900760028e0b0033004c00bc0170bda003200bc00d0bea00647b28019003a00440c3801f020e1f3c7ba8009002d007e00c81a700ad007600c80051bfa007c0118025004e0e6404b801d0b163de42aa85531f0a1a1c0184027804a008c00c80051bfa0034015858b1af63de41548f850d061a1c7c081951f6100960118019016a3df2011c01902f9007e0428011800a0064006809f002a007c01180251ef217b400880271cda00ac035812d1a6a0f9c20a804307c1009e008800d000a027c00a8019004a3de42f6876d0046007c05a80ee8023001404f8015003200447ba402580460064002809f002a37f400f80f880470064002809f002a00bc73580111f0e007c0118f81095e00945918f78804b001404f8019005e0054735876d00f9008e0178019000a027c00a8e6b001a1934052876d01ba236a00fc01d0032001404f8015001a007c7bc864d0eda008c7c286871ce603743fc4023800a027c00a8019003e3de400882a90045007e0088019000a027c00a8dfd001a0f2c0528f810d02009400e8f91003e39ca012c005013e005400c800d005e17d47cd4011800a027c00a8019036a001404f800906720b640048005013e006400685f5002a24fc4d68f85067200440128019000a027c00a801101ae35ca012c2d31d6d004600a80190022399200fc37521820db2008c015003200340088f79005e3da40028dfd0142162c7b34011802a006406e805c800b00940088015000a00640a34005800a009445f40058052004400f800510ba06da002c0730052004400f8025000a009c6c38fd71fb601c47e8402780520044013801f004a00140158d8b07ea2c9a014c027001200940028032804f0204012c0130023001400c8027004a3c34070801100123e0400e8f730d0205ec7324027803200440128005001a009c0148037015a3e1201bc0191abe002402a8f80805300140128019004e357c106801100123e040068f7902b60f0c16f4027803200440048f81001a009c7bc815b05be1a0c39583e702a1009e00c8005002200247c080250796009c2a78d730df63e1412d801d1f05009e00880050032003401380a31f09009e00c80091f0201546b940238032008a012c187003201b4008c0191eea001400840239eea004600c8d73005605f2002c3a3004642a400c80051ef23c3c008912d1ee9004600c8f65040e00341f685ed03110016896800500263ef2002c01902fa0074854800d000a004445b801f0026305406f8cde8047003401f8693215220740688005007e003440e80d1100a0074464869307960064082815a803b17d4006400580260064017817d000a3f2473b84ff1f79005e00c80130326399c5c68f808017005c005804103ae07543af8213029e01e200cc5f9001b00a401e8047001a1bd400c818701563dfc00e8f7902b61b9c540805b055a3ada00ec019008e00f401481870156081c7bf801d1bfa008c8548d7300560fa47ba88370012013a011c029007a00640c380ab1efe10740068ccf02c20d647ba800900a23e0403381a6803b16f40c54019803217cc0068023018600a401e801d127e0aa402240238052003401e8019083217cc7bf8f7903623dd401583ed1ae61d6c026401d80520094023803d003200bc7bf8f790466050c0d887731eea321c28280a8801b011c01e8019005200342f98f7f1f0a008c012834303fa00747ba802b1ae642a46fe85310bde3e0a011c029003200f400685f31f0a011c103801d1eea00ac6b990a91bfa162c01b401d801208841e18f80801b011c01e8029004600740138f7f1ef210740068025040e05847ba80091f02068c0bd8e66801b00a400c803d004600740138f790bde00345f9896f1ee9008e01e80190be6333a00ec04b007a00a4017801d004e05ac0218154803b012c01e8019003a0024011401d807a006400e80238be63dd200ec0190be6011c01e80291efe3e147c0872b10f6040409990ef00463e0c3a0853101ea37f4169801d00b20b640bf404b804e00f40254047807a00642f98f64807b0064014801300a600f47de802f000a011c0348043003e3f340308cdf02aa17bc37e40618026014c01e8fbd008e1b440344053805e00640028013003e3f340048fc913b206dc73b872b0202256c13c87950401013e877817e809b42a4667404b80462fca023c35d0052004c01e8fc707da162c20e8e0b0dee42a466f40459ae600ac7ba403d805200ce7de802d808e3612014c17d004f17cc00c40238bde006601780191f7e00bc00c9017003205f40178019004640543398009005e4064055804f203a1a0c385872b027e1dd446c850a804700640178023004e00a40269001202e40540168f31002e0e844d2402d805e405c33983a3031e08cc01682a920222a5c557402d8746063c119802f203a19741904029803200a40c78023005e40046cb9017043e4052014c023003200bc8008d97202e405410683f701921494250888f1122127426f877320222ee420c85551095009e00c817c8047020400cc0190046009c016893f002e17f4014402d808a008c01380c30066006400b802d085200bc80384c30a122ffc30a4027803217f400c8023002e0114019802d004e00244c1804b00c1009e00c8023002e0114019802d00a6009c464841d15b2092422f88290a52) (ReplayFast.packedGroup 4 0x14004811d15b204d4414881f005e1f641a98e3b00860592017c4a9192624b42fe8dd6805b00147228ca31c823754254814a805317fc0048017000a0694006823307320c32006c00507c5000600e8019000a000401480070396085c0b74001874600a40038001005a0a140cd85ff000a0a140e5829b0bf205a455a86c7118a238c21d8471001a1122016c00100520a2417d8305018e00aa000c005005a0e8c00381cb02d2065c0ce81a90002043a016c005039600b417e8309018d00b61d18029000e066c04d802b800a072a014c3a3000a0d3c1a3821d1536075c0cb82b502de072a013ca8901f5001e0028007037a00140ec8007134207f42ff80090076008c0d24025813a00d40ee40238372005a00fc00508f9007600c801d026e006200ec005002a3dea00cc0051209005e00288fa8023267c0028f7a801b001402485fd007615641de88f3065e1c7a004c8f1000b00640118005002e02c4006801d002230544ec8009032a00ca008c01f0032008c0088025005a3ef40048fc902f639da012c0170022007c08387cf1376006466f86d1003b007400c80170046001405880251f9a077c03440258032001400b80b113b2002400e802300d2162c7de401f803222fc008820f0032007c1988d84803f046400c8005002e02c40088cdf036e))) (q (ReplayFast.packedGroup 3 0x8400f875701b6160c00d401f8be6002c52c8473003b17fc1e3401b800a002c010800f10e245fc2648a3d0b35002e00280210016003c02f400b8bfe0014010800f0012002c00d81d9151202bc4d0803b0bfa0ad40fe829b010e084c13480390726007c21f801c803f001400f82af1c42388c2878d28803f008c08a83f31b3d007670e80232045002e00b800500421a3c007829d0012002c00381bd00560124393815700ca02242fc81a480170014010829b05320664005802a800f00144f740018002007c00c801d0be6001401d80050bfe0024003802900fe00b42fe82ae805b0014016802f194205b471f402f802e) (q (ReplayFast.packedGroup 2 0x1c2ff8008800f00140fe8021001e00ec00681bd000e06940ec8022801b00142f9803b03fa00840078005002e06f400681a5073e05e200dc4d515ca1d5a001c0050042003c001801b008200aa00dc00500160084007801b2222076401280268037001400580210be6006c2b4885b14b2036c00e401b800a) (ReplayFast.packedGroup 1 0x8013002d000600880ab030e000400c8015002217f400285ff0042001c5168003105e0a143af89a1001e22ec00d800b014e040c0b98376800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39057 : (runProg 6 (evenMask 217) (s39057,get4 s39057 0) p39057).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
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
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 57] [15] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 57] [15] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6511 := (m.poolC false [24, 51] [63] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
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
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h9 h25 h50 h51 h54 h67 h74 h75 h85 h89 h115 h118 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have good : Claims4 f s39057 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3594,(R (R Z7688 u25 25) u89 89),(R u65 Z20 65)⟩,⟨(R u54 Z1099 54),Z5476,(R u54 Z1099 54),(R u54 Z1099 54)⟩,⟨Z1957,(R Z6484 u85 85),Z1957,Z1957⟩,⟨(R u115 Z2626 115),Z7098,(R u115 Z2626 115),(R u115 Z2626 115)⟩⟩,⟨⟨Z298,Z3793,Z298,Z298⟩,⟨Z1333,Z5708,Z1333,Z1333⟩,⟨Z2084,Z6718,Z2084,Z2084⟩,⟨(R u49 Z2895 49),(R (R (R Z7238 u25 25) u74 74) u89 89),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4808,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1549 96),Z5955,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2247 48),Z6839,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3113,Z7470,Z3113,Z3113⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5334,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6200 u74 74),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2378 112),Z6969,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3351,(R (R Z7585 u25 25) u89 89),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z178,Z3641,(R (R Z7706 u25 25) u89 89),Z178⟩,⟨(R Z1147 u118 118),Z5526,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1991,(R (R Z6517 u25 25) u89 89),Z1991,Z1991⟩,⟨(R u54 (R u49 Z2682 49) 54),(R (R Z7122 u25 25) u89 89),(R u54 (R u49 Z2682 49) 54),(R u54 (R u49 Z2682 49) 54)⟩⟩,⟨⟨Z340,Z3828,Z340,Z340⟩,⟨(R u32 Z1414 32),Z5750,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2136,Z6742,Z2136,Z2136⟩,⟨(R Z2971 u50 50),(R Z7276 u74 74),(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨(R u9 Z624 9),Z5001,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1600 96),Z6024,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2285 112),Z6886,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R (R Z3153 u117 117) u121 121),(R Z7503 u85 85),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z941,Z5381,Z941,Z941⟩,⟨Z1834,Z6328,Z1834,Z1834⟩,⟨(R u48 Z2410 48),(R (R Z6989 u25 25) u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3399,Z7608,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3672,(R (R Z7729 u25 25) u89 89),(R u65 Z225 65)⟩,⟨Z1194,Z5560,Z1194,Z1194⟩,⟨Z2019,Z6564,Z2019,Z2019⟩,⟨(R u54 Z2750 54),Z7154,(R u54 Z2750 54),(R u54 Z2750 54)⟩⟩,⟨⟨Z375,Z3863,Z375,Z375⟩,⟨(R u96 Z1452 96),Z5787,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2176,(R (R Z6795 u25 25) u89 89),Z2176,Z2176⟩,⟨Z3015,Z7419,Z3015,Z3015⟩⟩,⟨⟨Z671,Z5111,Z671,Z671⟩,⟨(R u96 Z1645 96),Z6088,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2327,(R Z6910 u74 74),Z2327,Z2327⟩,⟨Z3222,Z7522,Z3222,Z3222⟩⟩,⟨⟨Z999,Z5422,Z999,Z999⟩,⟨Z1860,Z6372,Z1860,Z1860⟩,⟨(R u48 Z2462 48),Z7025,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3464,(R (R (R Z7635 u25 25) u85 85) u89 89),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z281,Z3739,Z7768,Z281⟩,⟨(R u96 Z1229 96),Z5597,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2044 48),Z6639,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2813 u51 51),(R Z7208 u74 74),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z3884,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R Z1516 u85 85),Z5836,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2217,(R Z6819 u85 85),Z2217,Z2217⟩,⟨Z3077,(R (R Z7438 u25 25) u89 89),Z3077,Z3077⟩⟩,⟨⟨(R Z746 u11 11),Z5231,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6134,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2345,(R (R Z6948 u25 25) u89 89),Z2345,Z2345⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7555,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1027,Z5441,Z1027,Z1027⟩,⟨(R (R Z1920 u97 97) u117 117),Z6428,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R u112 Z2483 112),Z7076,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3515,(R Z7660 u85 85),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3614,(R (R Z7693 u25 25) u89 89),(R u65 Z65 65)⟩,⟨Z1103,Z5484,Z1103,Z1103⟩,⟨(R Z1971 u118 118),(R (R Z6494 u25 25) u89 89),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2647,Z7104,Z2647,Z2647⟩⟩,⟨⟨Z309,Z3800,Z309,Z309⟩,⟨(R (R Z1356 u74 74) u89 89),Z5720,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u9 Z2090 9),Z6724,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨(R u49 Z2907 49),(R (R (R Z7242 u25 25) u74 74) u89 89),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z587 u11 11),Z4816,(R Z587 u11 11),(R Z587 u11 11)⟩,⟨(R u96 Z1559 96),(R Z5964 u74 74),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2254 48),Z6845,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3118,Z7486,Z3118,Z3118⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5339,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1796,(R Z6220 u74 74),Z1796,Z1796⟩,⟨(R u112 Z2388 112),(R Z6973 u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3372,Z7590,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z182,Z3649,(R (R Z7711 u25 25) u89 89),Z182⟩,⟨Z1154,Z5534,Z1154,Z1154⟩,⟨Z1996,(R (R Z6526 u25 25) u89 89),Z1996,Z1996⟩,⟨(R u49 Z2692 49),(R (R Z7127 u25 25) u89 89),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R Z347 u67 67),Z3832,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1425 32),Z5757,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2145,(R Z6751 u74 74),Z2145,Z2145⟩,⟨(R (R Z2993 u114 114) u121 121),Z7398,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨(R u9 Z631 9),Z5058,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1604 96),Z6044,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2295,(R (R Z6890 u25 25) u89 89),Z2295,Z2295⟩,⟨Z3158,(R Z7509 u85 85),Z3158,Z3158⟩⟩,⟨⟨Z967,Z5394,Z967,Z967⟩,⟨Z1844,Z6348,Z1844,Z1844⟩,⟨(R u112 Z2430 112),Z6994,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3436,Z7612,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3704,Z7734,(R u65 Z238 65)⟩,⟨(R Z1198 u85 85),Z5564,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2024,Z6588,Z2024,Z2024⟩,⟨(R u54 (R Z2757 u50 50) 54),Z7169,(R u54 (R Z2757 u50 50) 54),(R u54 (R Z2757 u50 50) 54)⟩⟩,⟨⟨Z380,Z3870,Z380,Z380⟩,⟨Z1466,Z5808,Z1466,Z1466⟩,⟨(R Z2185 u74 74),Z6803,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z3025 u51 51),(R (R (R Z7423 u25 25) u85 85) u89 89),(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨Z694,Z5137,Z694,Z694⟩,⟨(R u96 Z1649 96),(R Z6104 u74 74),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2332,(R Z6916 u74 74),Z2332,Z2332⟩,⟨Z3235,Z7531,Z3235,Z3235⟩⟩,⟨⟨Z1005,Z5429,Z1005,Z1005⟩,⟨Z1870,Z6388,Z1870,Z1870⟩,⟨(R u48 Z2471 48),(R (R Z7041 u74 74) u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3489,(R (R (R Z7640 u25 25) u85 85) u89 89),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z286,Z3759,Z7805,Z286⟩,⟨(R u96 Z1241 96),Z5635,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2050 48),Z6660,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u115 Z2831 115),(R Z7217 u74 74),(R u115 Z2831 115),(R u115 Z2831 115)⟩⟩,⟨⟨(R u9 Z466 9),Z4754,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨(R u32 Z1520 32),Z5857,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u75 Z2225 75),(R Z6826 u85 85),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3086,(R (R Z7443 u25 25) u89 89),Z3086,Z3086⟩⟩,⟨⟨(R u75 Z761 75),Z5263,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1749,Z6143,Z1749,Z1749⟩,⟨(R u48 Z2349 48),Z6952,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7569 u85 85),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1036,Z5455,Z1036,Z1036⟩,⟨(R u54 Z1927 54),Z6444,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u49 Z2499 49),Z7081,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3524,(R Z7665 u85 85),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3618,(R (R Z7697 u25 25) u89 89),(R Z87 u74 74)⟩,⟨Z1116,Z5499,Z1116,Z1116⟩,⟨(R Z1975 u118 118),(R (R Z6502 u25 25) u89 89),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7112 u85 85),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3817,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1360,Z5730,Z1360,Z1360⟩,⟨(R u9 Z2099 9),Z6729,(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨Z2952,(R (R (R Z7247 u25 25) u74 74) u89 89),Z2952,Z2952⟩⟩,⟨⟨(R u75 Z599 75),Z4859,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u32 Z1574 32),(R (R Z5988 u25 25) u89 89),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2261 48),Z6860,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3124,Z7491,Z3124,Z3124⟩⟩,⟨⟨Z920,Z5363,Z920,Z920⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z6304 u85 85),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u48 Z2402 48),(R Z6980 u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3384,Z7595,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z186,Z3656,(R (R Z7716 u25 25) u89 89),Z186⟩,⟨Z1163,Z5540,Z1163,Z1163⟩,⟨Z2006,Z6535,Z2006,Z2006⟩,⟨(R u49 Z2699 49),Z7133,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R Z352 u67 67),Z3849,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1432 32),Z5765,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2158,(R (R Z6782 u25 25) u89 89),Z2158,Z2158⟩,⟨(R (R Z2997 u114 114) u121 121),Z7404,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z659,Z5068,Z659,Z659⟩,⟨(R u32 Z1628 32),Z6052,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2309,Z6897,Z2309,Z2309⟩,⟨Z3191,(R (R Z7513 u25 25) u89 89),Z3191,Z3191⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5412,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1848,(R (R Z6357 u25 25) u89 89),Z1848,Z1848⟩,⟨(R u112 Z2434 112),Z7003,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3452,Z7621,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z262,Z3713,Z7750,Z262⟩,⟨(R u32 Z1206 32),Z5576,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2028,Z6604,Z2028,Z2028⟩,⟨Z2790,(R Z7194 u74 74),Z2790,Z2790⟩⟩,⟨⟨Z386,Z3875,Z386,Z386⟩,⟨Z1481,Z5824,Z1481,Z1481⟩,⟨Z2192,Z6808,Z2192,Z2192⟩,⟨(R Z3048 u121 121),(R Z7430 u85 85),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z706,Z5192,Z706,Z706⟩,⟨(R u96 Z1653 96),Z6114,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2336,(R (R Z6935 u25 25) u89 89),Z2336,Z2336⟩,⟨Z3252,Z7536,Z3252,Z3252⟩⟩,⟨⟨Z1014,Z5433,Z1014,Z1014⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z6404 u85 85),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u112 Z2475 112),(R Z7045 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3498,(R Z7644 u85 85),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z290,Z3763,Z7814,Z290⟩,⟨(R u96 Z1247 96),Z5669,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2065 112),Z6696,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2840,(R Z7224 u74 74),Z2840,Z2840⟩⟩,⟨⟨Z475,Z4774,Z475,Z475⟩,⟨(R u32 Z1531 32),Z5865,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2229,(R (R Z6830 u25 25) u89 89),Z2229,Z2229⟩,⟨Z3103,Z7449,Z3103,Z3103⟩⟩,⟨⟨(R u75 Z768 75),Z5306,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R (R Z1759 u97 97) u114 114),Z6158,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u48 Z2360 48),(R Z6959 u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3326,(R Z7575 u85 85),Z3326,Z3326⟩⟩,⟨⟨Z1040,Z5462,Z1040,Z1040⟩,⟨(R u54 Z1932 54),(R (R (R Z6451 u25 25) u85 85) u89 89),(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R u115 (R u113 Z2604 113) 115),Z7085,(R u115 (R u113 Z2604 113) 115),(R u115 (R u113 Z2604 113) 115)⟩,⟨Z3540,(R Z7674 u85 85),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3633,(R (R Z7702 u25 25) u89 89),Z160⟩,⟨(R (R Z1143 u85 85) u118 118),Z5506,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z1984,(R (R Z6509 u25 25) u89 89),Z1984,Z1984⟩,⟨(R u115 Z2664 115),(R (R Z7118 u25 25) u89 89),(R u115 Z2664 115),(R u115 Z2664 115)⟩⟩,⟨⟨Z330,Z3824,Z330,Z330⟩,⟨(R u75 Z1394 75),Z5746,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R Z6737 u25 25) u89 89),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z2965,(R Z7265 u74 74),Z2965,Z2965⟩⟩,⟨⟨Z618,Z4903,Z618,Z618⟩,⟨(R u32 Z1578 32),Z6008,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2275 112),Z6865,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3130,Z7499,Z3130,Z3130⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5372,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1821,Z6312,Z1821,Z1821⟩,⟨(R u48 Z2406 48),(R (R Z6984 u25 25) u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3393,Z7602,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3663,(R (R Z7721 u25 25) u89 89),(R Z190 u67 67)⟩,⟨Z1173,Z5548,Z1173,Z1173⟩,⟨Z2014,Z6542,Z2014,Z2014⟩,⟨(R u54 Z2743 54),Z7142,(R u54 Z2743 54),(R u54 Z2743 54)⟩⟩,⟨⟨Z357,Z3859,Z357,Z357⟩,⟨(R u96 Z1445 96),Z5780,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2165,Z6789,Z2165,Z2165⟩,⟨Z3006,Z7413,Z3006,Z3006⟩⟩,⟨⟨(R Z666 u73 73),Z5093,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1640 32),(R (R Z6059 u25 25) u89 89),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2315,(R (R (R Z6906 u25 25) u74 74) u89 89),Z2315,Z2315⟩,⟨(R Z3206 u118 118),(R (R Z7518 u25 25) u89 89),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z992,Z5416,Z992,Z992⟩,⟨Z1856,Z6361,Z1856,Z1856⟩,⟨(R u48 Z2456 48),Z7018,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3458,Z7631,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3724,Z7758,(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1215 32),Z5582,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2035 48),Z6624,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2807,(R (R Z7203 u74 74) u85 85),Z2807,Z2807⟩⟩,⟨⟨Z404,Z3880,Z404,Z404⟩,⟨Z1508,Z5831,Z1508,Z1508⟩,⟨Z2206,Z6812,Z2206,Z2206⟩,⟨Z3061,(R (R Z7434 u25 25) u89 89),Z3061,Z3061⟩⟩,⟨⟨(R Z723 u74 74),Z5217,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1657 96),(R (R Z6125 u25 25) u89 89),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2341,Z6942,Z2341,Z2341⟩,⟨Z3264,Z7545,Z3264,Z3264⟩⟩,⟨⟨Z1018,Z5437,Z1018,Z1018⟩,⟨Z1906,Z6416,Z1906,Z1906⟩,⟨(R u112 Z2479 112),Z7069,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3506,(R Z7650 u85 85),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z294,Z3769,Z7828,Z294⟩,⟨Z1327,Z5702,Z1327,Z1327⟩,⟨(R u112 Z2073 112),Z6712,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2865,(R (R Z7229 u74 74) u85 85),Z2865,Z2865⟩⟩,⟨⟨(R u75 Z548 75),Z4803,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1535 32),Z5870,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u75 Z2235 75),(R (R Z6835 u25 25) u89 89),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3107,Z7458,Z3107,Z3107⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5323,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1763 u97 97) u114 114),(R (R (R Z6189 u25 25) u74 74) u89 89),(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R u48 Z2364 48),Z6964,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3335,(R (R Z7580 u25 25) u89 89),Z3335,Z3335⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5468,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1946,(R Z6464 u85 85),Z1946,Z1946⟩,⟨(R u115 (R u113 Z2614 113) 115),Z7091,(R u115 (R u113 Z2614 113) 115),(R u115 (R u113 Z2614 113) 115)⟩,⟨Z3586,(R Z7683 u85 85),Z3586,Z3586⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),Z3595,(R (R Z7689 u25 25) u89 89),(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97)⟩,⟨Z1100,Z5477,Z1100,Z1100⟩,⟨Z1959,(R Z6488 u85 85),Z1959,Z1959⟩,⟨Z2628,Z7100,Z2628,Z2628⟩⟩,⟨⟨Z299,Z3794,Z299,Z299⟩,⟨Z1348,Z5713,Z1348,Z1348⟩,⟨Z2086,(R (R Z6720 u25 25) u89 89),Z2086,Z2086⟩,⟨(R u49 Z2898 49),(R (R (R Z7239 u25 25) u74 74) u89 89),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z4809,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u96 Z1556 96),Z5956,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2248 48),Z6841,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3114,Z7472,Z3114,Z3114⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5335,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6204 u74 74),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2385 112),Z6970,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3352,(R (R Z7586 u25 25) u89 89),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z179,Z3642,(R (R Z7708 u25 25) u89 89),Z179⟩,⟨Z1148,Z5528,Z1148,Z1148⟩,⟨Z1993,(R (R Z6519 u25 25) u89 89),Z1993,Z1993⟩,⟨(R u54 (R u49 Z2686 49) 54),(R (R Z7124 u25 25) u89 89),(R u54 (R u49 Z2686 49) 54),(R u54 (R u49 Z2686 49) 54)⟩⟩,⟨⟨Z341,Z3829,Z341,Z341⟩,⟨(R u32 Z1418 32),Z5751,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2138,Z6744,Z2138,Z2138⟩,⟨Z2984,(R Z7277 u74 74),Z2984,Z2984⟩⟩,⟨⟨(R u9 Z625 9),Z5028,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1601 96),Z6032,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2286 112),Z6887,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3154 u121 121),(R Z7504 u85 85),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5389,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1838,Z6336,Z1838,Z1838⟩,⟨(R u48 Z2411 48),(R (R Z6990 u25 25) u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3401,Z7609,Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3675,(R (R Z7730 u25 25) u89 89),(R u65 Z227 65)⟩,⟨(R Z1195 u85 85),Z5561,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2021,Z6568,Z2021,Z2021⟩,⟨(R u54 Z2754 54),Z7156,(R u54 Z2754 54),(R u54 Z2754 54)⟩⟩,⟨⟨Z377,Z3866,Z377,Z377⟩,⟨(R u96 Z1456 96),Z5788,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2179,Z6796,Z2179,Z2179⟩,⟨Z3018,Z7420,Z3018,Z3018⟩⟩,⟨⟨Z676,Z5114,Z676,Z676⟩,⟨(R u96 Z1646 96),Z6089,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2328,(R Z6911 u74 74),Z2328,Z2328⟩,⟨Z3228,Z7524,Z3228,Z3228⟩⟩,⟨⟨Z1001,Z5423,Z1001,Z1001⟩,⟨Z1865,Z6377,Z1865,Z1865⟩,⟨(R u48 Z2463 48),Z7031,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3465,(R (R (R Z7636 u25 25) u85 85) u89 89),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z282,Z3741,Z7776,Z282⟩,⟨(R u96 Z1232 96),Z5603,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2045 48),Z6640,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u115 Z2818 115),(R Z7211 u74 74),(R u115 Z2818 115),(R u115 Z2818 115)⟩⟩,⟨⟨(R (R (R u9 Z429 9) u11 11) u25 25),Z3885,(R (R (R u9 Z429 9) u11 11) u25 25),(R (R (R u9 Z429 9) u11 11) u25 25)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5837,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2218,(R Z6821 u85 85),Z2218,Z2218⟩,⟨Z3078,(R (R Z7440 u25 25) u89 89),Z3078,Z3078⟩⟩,⟨⟨(R Z747 u11 11),Z5236,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6136,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2346,Z6949,Z2346,Z2346⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7561,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1029,Z5442,Z1029,Z1029⟩,⟨(R (R Z1922 u97 97) u117 117),Z6433,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R u112 Z2484 112),Z7078,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3517,(R Z7661 u85 85),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3615,(R (R Z7694 u25 25) u89 89),(R u65 Z67 65)⟩,⟨(R u54 Z1104 54),Z5487,(R u54 Z1104 54),(R u54 Z1104 54)⟩,⟨Z1972,(R (R Z6497 u25 25) u89 89),Z1972,Z1972⟩,⟨Z2648,(R (R (R Z7107 u25 25) u85 85) u89 89),Z2648,Z2648⟩⟩,⟨⟨Z310,Z3810,Z310,Z310⟩,⟨(R (R Z1357 u74 74) u89 89),Z5723,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u9 Z2093 9),Z6725,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨(R u49 Z2910 49),(R (R (R Z7244 u25 25) u74 74) u89 89),(R u49 Z2910 49),(R u49 Z2910 49)⟩⟩,⟨⟨(R Z588 u11 11),Z4818,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1560 96),Z5972,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2255 48),Z6846,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3119,Z7488,Z3119,Z3119⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5353,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u115 Z1797 115),(R Z6224 u74 74),(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨(R u112 Z2389 112),(R Z6974 u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3375,Z7591,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z183,Z3651,(R (R Z7712 u25 25) u89 89),Z183⟩,⟨Z1159,Z5537,Z1159,Z1159⟩,⟨Z1998,(R (R Z6528 u25 25) u89 89),Z1998,Z1998⟩,⟨(R u49 Z2693 49),Z7128,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z348 u67 67),Z3842,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1426 32),Z5759,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2146,(R (R (R Z6753 u25 25) u74 74) u89 89),Z2146,Z2146⟩,⟨(R (R Z2994 u114 114) u121 121),(R Z7399 u85 85),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z634,Z5060,Z634,Z634⟩,⟨(R u96 Z1605 96),Z6045,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2300,Z6892,Z2300,Z2300⟩,⟨(R u54 Z3163 54),(R Z7510 u85 85),(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨(R u115 Z969 115),Z5404,(R u115 Z969 115),(R u115 Z969 115)⟩,⟨Z1845,Z6350,Z1845,Z1845⟩,⟨(R u112 Z2431 112),Z6995,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3437,Z7614,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3708,Z7735,(R Z244 u85 85)⟩,⟨Z1199,Z5565,Z1199,Z1199⟩,⟨Z2025,Z6592,Z2025,Z2025⟩,⟨(R u54 (R Z2759 u50 50) 54),(R Z7189 u74 74),(R u54 (R Z2759 u50 50) 54),(R u54 (R Z2759 u50 50) 54)⟩⟩,⟨⟨Z382,Z3871,Z382,Z382⟩,⟨Z1474,Z5813,Z1474,Z1474⟩,⟨(R Z2186 u74 74),Z6804,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3031,(R Z7425 u85 85),Z3031,Z3031⟩⟩,⟨⟨Z695,Z5143,Z695,Z695⟩,⟨(R u96 Z1650 96),Z6109,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2333,Z6932,Z2333,Z2333⟩,⟨Z3236,Z7532,Z3236,Z3236⟩⟩,⟨⟨Z1009,Z5430,Z1009,Z1009⟩,⟨Z1871,Z6392,Z1871,Z1871⟩,⟨(R u112 Z2472 112),(R (R (R Z7042 u25 25) u74 74) u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3491,(R (R (R Z7641 u25 25) u85 85) u89 89),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z287,Z3760,Z7806,Z287⟩,⟨(R u96 Z1242 96),Z5649,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2058 112),Z6664,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u115 Z2832 115),(R Z7218 u74 74),(R u115 Z2832 115),(R u115 Z2832 115)⟩⟩,⟨⟨(R u9 Z469 9),Z4760,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u32 Z1521 32),Z5859,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2226,(R Z6827 u85 85),Z2226,Z2226⟩,⟨Z3092,Z7444,Z3092,Z3092⟩⟩,⟨⟨(R u75 Z763 75),Z5269,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨Z1751,Z6148,Z1751,Z1751⟩,⟨(R u48 Z2350 48),Z6953,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3318,(R Z7570 u85 85),Z3318,Z3318⟩⟩,⟨⟨Z1037,Z5456,Z1037,Z1037⟩,⟨Z1929,Z6448,Z1929,Z1929⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z7082,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,⟨Z3525,(R Z7666 u85 85),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3619,(R (R Z7698 u25 25) u89 89),Z141⟩,⟨Z1133,Z5501,Z1133,Z1133⟩,⟨(R Z1976 u118 118),(R (R Z6503 u25 25) u89 89),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7114 u85 85),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3820,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1369,Z5731,Z1369,Z1369⟩,⟨(R u9 Z2102 9),(R Z6731 u74 74),(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨Z2958,(R Z7253 u74 74),Z2958,Z2958⟩⟩,⟨⟨(R u75 Z600 75),Z4860,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u32 Z1575 32),Z5992,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2269 112),Z6861,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3125,Z7492,Z3125,Z3125⟩⟩,⟨⟨Z923,Z5369,Z923,Z923⟩,⟨Z1818,(R (R Z6306 u25 25) u89 89),Z1818,Z1818⟩,⟨(R u48 Z2403 48),(R Z6981 u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3385,Z7598,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z187,Z3658,(R (R Z7717 u25 25) u89 89),Z187⟩,⟨Z1164,Z5541,Z1164,Z1164⟩,⟨Z2007,Z6536,Z2007,Z2007⟩,⟨(R u49 Z2700 49),Z7138,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z353,Z3852,Z353,Z353⟩,⟨Z1437,Z5767,Z1437,Z1437⟩,⟨Z2159,Z6783,Z2159,Z2159⟩,⟨Z2999,Z7405,Z2999,Z2999⟩⟩,⟨⟨Z660,Z5088,Z660,Z660⟩,⟨(R u32 Z1629 32),(R Z6056 u85 85),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2310,(R Z6902 u74 74),Z2310,Z2310⟩,⟨Z3194,(R (R Z7514 u25 25) u89 89),Z3194,Z3194⟩⟩,⟨⟨Z989,Z5413,Z989,Z989⟩,⟨Z1851,(R (R Z6358 u25 25) u89 89),Z1851,Z1851⟩,⟨(R u112 Z2435 112),Z7005,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3454,Z7627,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z263,Z3715,Z7755,Z263⟩,⟨(R u32 Z1209 32),Z5577,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2029,Z6608,Z2029,Z2029⟩,⟨Z2795,(R Z7198 u74 74),Z2795,Z2795⟩⟩,⟨⟨Z400,Z3876,Z400,Z400⟩,⟨Z1486,Z5825,Z1486,Z1486⟩,⟨Z2197,Z6809,Z2197,Z2197⟩,⟨Z3052,(R Z7431 u85 85),Z3052,Z3052⟩⟩,⟨⟨(R Z719 u74 74),Z5208,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1654 96),Z6116,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2338,Z6936,Z2338,Z2338⟩,⟨Z3260,Z7540,Z3260,Z3260⟩⟩,⟨⟨Z1015,Z5434,Z1015,Z1015⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z6405 u25 25) u89 89),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u112 Z2476 112),(R Z7047 u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3500,(R Z7646 u85 85),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z291,Z3764,Z7819,Z291⟩,⟨Z1250,Z5671,Z1250,Z1250⟩,⟨(R u112 Z2067 112),Z6700,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u54 Z2841 54),(R Z7225 u74 74),(R u54 Z2841 54),(R u54 Z2841 54)⟩⟩,⟨⟨Z478,Z4799,Z478,Z478⟩,⟨(R u32 Z1532 32),Z5866,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u75 Z2230 75),(R (R Z6831 u25 25) u89 89),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3104,Z7453,Z3104,Z3104⟩⟩,⟨⟨(R u75 Z769 75),Z5309,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨(R Z1760 u97 97),Z6164,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u48 Z2361 48),(R (R Z6960 u25 25) u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3328,(R Z7576 u85 85),Z3328,Z3328⟩⟩,⟨⟨Z1041,Z5463,Z1041,Z1041⟩,⟨(R u54 Z1934 54),(R (R (R Z6452 u25 25) u85 85) u89 89),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u115 (R u113 Z2605 113) 115),Z7086,(R u115 (R u113 Z2605 113) 115),(R u115 (R u113 Z2605 113) 115)⟩,⟨Z3564,(R Z7676 u85 85),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3635,(R (R Z7703 u25 25) u89 89),Z161⟩,⟨(R (R Z1144 u85 85) u118 118),Z5508,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z1988,(R (R Z6510 u25 25) u89 89),Z1988,Z1988⟩,⟨Z2671,(R (R Z7119 u25 25) u89 89),Z2671,Z2671⟩⟩,⟨⟨Z334,Z3825,Z334,Z334⟩,⟨(R u75 Z1403 75),Z5747,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z6738,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨(R Z2967 u50 50),(R Z7266 u74 74),(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨(R u9 Z619 9),Z4953,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u32 Z1580 32),Z6016,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2279 112),Z6870,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3131,Z7500,Z3131,Z3131⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5374,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1822,Z6316,Z1822,Z1822⟩,⟨(R u48 Z2407 48),(R (R Z6985 u25 25) u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3394,Z7603,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3665,(R (R Z7722 u25 25) u89 89),(R Z191 u67 67)⟩,⟨Z1180,Z5551,Z1180,Z1180⟩,⟨Z2016,Z6543,Z2016,Z2016⟩,⟨(R u54 Z2744 54),Z7145,(R u54 Z2744 54),(R u54 Z2744 54)⟩⟩,⟨⟨Z359,Z3860,Z359,Z359⟩,⟨(R u96 Z1446 96),Z5784,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2167,Z6790,Z2167,Z2167⟩,⟨Z3009,Z7414,Z3009,Z3009⟩⟩,⟨⟨(R Z667 u73 73),Z5101,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1642 32),Z6063,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2318,(R Z6907 u74 74),Z2318,Z2318⟩,⟨(R Z3208 u118 118),(R (R Z7519 u25 25) u89 89),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z993,Z5417,Z993,Z993⟩,⟨Z1857,Z6363,Z1857,Z1857⟩,⟨(R u48 Z2457 48),Z7019,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3460,Z7632,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3733,Z7763,(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1218 32),Z5583,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2038 48),Z6628,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2808 u51 51),(R (R (R Z7204 u25 25) u74 74) u89 89),(R Z2808 u51 51),(R Z2808 u51 51)⟩⟩,⟨⟨Z405,Z3881,Z405,Z405⟩,⟨(R (R Z1513 u85 85) u89 89),Z5832,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R Z2211 u11 11),Z6814,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z3073,(R (R Z7435 u25 25) u89 89),Z3073,Z3073⟩⟩,⟨⟨Z724,Z5221,Z724,Z724⟩,⟨(R u96 Z1658 96),(R (R Z6126 u25 25) u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2342,Z6943,Z2342,Z2342⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7546,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1019,Z5438,Z1019,Z1019⟩,⟨Z1912,Z6420,Z1912,Z1912⟩,⟨(R u112 Z2480 112),(R (R Z7071 u25 25) u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3510,(R Z7651 u85 85),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z295,Z3771,Z7829,Z295⟩,⟨(R Z1328 u25 25),Z5704,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R u112 Z2074 112),(R Z6714 u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2887 u118 118),(R (R Z7231 u74 74) u85 85),(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨(R u75 Z557 75),Z4804,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1546 96),Z5871,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2236,(R (R Z6836 u25 25) u89 89),Z2236,Z2236⟩,⟨Z3108,Z7459,Z3108,Z3108⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5329,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1765,(R (R (R Z6190 u25 25) u74 74) u89 89),Z1765,Z1765⟩,⟨(R u112 Z2375 112),Z6965,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3337,(R (R Z7581 u25 25) u89 89),Z3337,Z3337⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5469,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1951,(R Z6468 u85 85),Z1951,Z1951⟩,⟨(R u115 (R u113 Z2615 113) 115),Z7092,(R u115 (R u113 Z2615 113) 115),(R u115 (R u113 Z2615 113) 115)⟩,⟨Z3589,(R Z7684 u85 85),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z62 65),Z3596,(R (R Z7690 u25 25) u89 89),(R u65 Z62 65)⟩,⟨Z1101,Z5480,Z1101,Z1101⟩,⟨Z1963,(R Z6492 u85 85),Z1963,Z1963⟩,⟨Z2645,Z7101,Z2645,Z2645⟩⟩,⟨⟨Z300,Z3795,Z300,Z300⟩,⟨Z1351,Z5714,Z1351,Z1351⟩,⟨(R u9 Z2087 9),Z6721,(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨(R u49 Z2901 49),(R (R (R Z7240 u25 25) u74 74) u89 89),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z4810,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u96 Z1557 96),Z5960,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2249 48),Z6842,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3115,Z7475,Z3115,Z3115⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5336,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6208 u74 74),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2386 112),(R (R (R Z6971 u25 25) u85 85) u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3357,(R (R Z7587 u25 25) u89 89),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z180,Z3644,(R (R Z7709 u25 25) u89 89),Z180⟩,⟨Z1149,Z5529,Z1149,Z1149⟩,⟨Z1994,(R (R Z6520 u25 25) u89 89),Z1994,Z1994⟩,⟨(R u54 (R u49 Z2687 49) 54),(R (R Z7125 u25 25) u89 89),(R u54 (R u49 Z2687 49) 54),(R u54 (R u49 Z2687 49) 54)⟩⟩,⟨⟨Z342,Z3830,Z342,Z342⟩,⟨(R u32 Z1420 32),Z5752,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2141,Z6745,Z2141,Z2141⟩,⟨Z2988,(R Z7279 u74 74),Z2988,Z2988⟩⟩,⟨⟨Z628,Z5053,Z628,Z628⟩,⟨(R u96 Z1602 96),(R Z6035 u74 74),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2287 112),Z6888,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R (R Z3156 u117 117) u121 121),(R Z7506 u85 85),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5391,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1840,Z6340,Z1840,Z1840⟩,⟨(R u112 Z2428 112),(R (R Z6991 u25 25) u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3433,Z7610,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3679,(R (R Z7731 u25 25) u89 89),(R u65 Z231 65)⟩,⟨(R Z1196 u85 85),Z5562,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2022,Z6572,Z2022,Z2022⟩,⟨(R u54 (R Z2755 u50 50) 54),Z7159,(R u54 (R Z2755 u50 50) 54),(R u54 (R Z2755 u50 50) 54)⟩⟩,⟨⟨Z378,Z3868,Z378,Z378⟩,⟨(R u96 Z1457 96),Z5792,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2183,Z6797,Z2183,Z2183⟩,⟨(R Z3020 u51 51),Z7421,(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨Z679,Z5116,Z679,Z679⟩,⟨(R u96 Z1647 96),Z6092,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2329,(R Z6913 u74 74),Z2329,Z2329⟩,⟨Z3229,Z7525,Z3229,Z3229⟩⟩,⟨⟨Z1002,Z5426,Z1002,Z1002⟩,⟨Z1866,Z6380,Z1866,Z1866⟩,⟨(R u48 Z2465 48),Z7032,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3467,(R (R (R Z7637 u25 25) u85 85) u89 89),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z283,Z3756,Z7778,Z283⟩,⟨(R u96 Z1235 96),Z5624,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2047 48),Z6648,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2822,(R (R Z7215 u74 74) u85 85),Z2822,Z2822⟩⟩,⟨⟨(R u9 Z460 9),Z3886,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5849,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u75 Z2219 75),(R Z6823 u85 85),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3080,(R (R Z7441 u25 25) u89 89),Z3080,Z3080⟩⟩,⟨⟨Z748,Z5242,Z748,Z748⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6140,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2347,Z6950,Z2347,Z2347⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R Z7567 u25 25) u85 85) u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1030,Z5453,Z1030,Z1030⟩,⟨(R (R Z1923 u97 97) u117 117),Z6435,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R u112 Z2485 112),Z7079,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3519,(R Z7663 u85 85),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3616,(R (R Z7695 u25 25) u89 89),(R u65 Z68 65)⟩,⟨(R u54 Z1105 54),Z5491,(R u54 Z1105 54),(R u54 Z1105 54)⟩,⟨(R Z1973 u118 118),(R (R Z6498 u25 25) u89 89),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7108 u85 85),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z320,Z3813,Z320,Z320⟩,⟨(R (R Z1358 u74 74) u89 89),Z5727,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2095,Z6727,Z2095,Z2095⟩,⟨Z2946,(R (R (R Z7245 u25 25) u74 74) u89 89),Z2946,Z2946⟩⟩,⟨⟨(R Z590 u11 11),Z4822,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1561 96),Z5980,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2259 48),Z6849,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3120,(R Z7489 u85 85),Z3120,Z3120⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5359,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u115 Z1799 115),(R Z6228 u74 74),(R u115 Z1799 115),(R u115 Z1799 115)⟩,⟨(R u112 Z2390 112),(R Z6975 u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3378,Z7593,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z184,Z3652,(R (R Z7714 u25 25) u89 89),Z184⟩,⟨Z1160,Z5538,Z1160,Z1160⟩,⟨Z2002,(R (R Z6532 u25 25) u89 89),Z2002,Z2002⟩,⟨(R u49 Z2694 49),Z7130,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z349 u67 67),Z3847,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1430 32),Z5760,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2153,(R Z6760 u74 74),Z2153,Z2153⟩,⟨(R Z2995 u121 121),(R (R Z7400 u25 25) u89 89),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R u9 Z637 9),Z5062,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1606 96),Z6046,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2306,Z6894,Z2306,Z2306⟩,⟨(R u54 Z3176 54),(R Z7511 u85 85),(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨(R u115 Z971 115),Z5405,(R u115 Z971 115),(R u115 Z971 115)⟩,⟨Z1846,Z6352,Z1846,Z1846⟩,⟨(R u112 Z2432 112),Z6997,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3439,Z7615,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z247,Z3710,Z7737,Z247⟩,⟨(R Z1200 u85 85),Z5573,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2026,Z6596,Z2026,Z2026⟩,⟨Z2787,(R (R (R Z7191 u25 25) u74 74) u89 89),Z2787,Z2787⟩⟩,⟨⟨Z383,Z3872,Z383,Z383⟩,⟨Z1475,Z5815,Z1475,Z1475⟩,⟨(R Z2188 u74 74),(R Z6806 u85 85),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3044,(R Z7427 u85 85),Z3044,Z3044⟩⟩,⟨⟨Z697,Z5164,Z697,Z697⟩,⟨(R u96 Z1651 96),Z6111,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2334,Z6933,Z2334,Z2334⟩,⟨Z3248,Z7533,Z3248,Z3248⟩⟩,⟨⟨Z1010,Z5431,Z1010,Z1010⟩,⟨Z1873,Z6396,Z1873,Z1873⟩,⟨(R u112 Z2473 112),(R Z7043 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3495,(R (R (R Z7642 u25 25) u85 85) u89 89),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z288,Z3761,Z7812,Z288⟩,⟨(R u96 Z1244 96),Z5652,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2061 112),Z6668,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2833,(R Z7221 u74 74),Z2833,Z2833⟩⟩,⟨⟨Z471,Z4767,Z471,Z471⟩,⟨(R u32 Z1522 32),Z5862,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2227,(R Z6828 u85 85),Z2227,Z2227⟩,⟨Z3094,Z7446,Z3094,Z3094⟩⟩,⟨⟨Z765,Z5288,Z765,Z765⟩,⟨Z1753,Z6156,Z1753,Z1753⟩,⟨(R u48 Z2351 48),Z6955,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3320,(R Z7572 u85 85),Z3320,Z3320⟩⟩,⟨⟨Z1038,Z5459,Z1038,Z1038⟩,⟨(R u54 Z1930 54),(R (R (R Z6449 u25 25) u85 85) u89 89),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u115 (R u113 Z2602 113) 115),(R Z7083 u85 85),(R u115 (R u113 Z2602 113) 115),(R u115 (R u113 Z2602 113) 115)⟩,⟨Z3528,(R Z7669 u85 85),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3620,(R (R Z7699 u25 25) u89 89),Z158⟩,⟨Z1138,Z5502,Z1138,Z1138⟩,⟨Z1977,(R (R Z6504 u25 25) u89 89),Z1977,Z1977⟩,⟨(R u115 Z2659 115),(R Z7116 u85 85),(R u115 Z2659 115),(R u115 Z2659 115)⟩⟩,⟨⟨Z328,Z3821,Z328,Z328⟩,⟨Z1378,Z5743,Z1378,Z1378⟩,⟨(R Z2104 u33 33),Z6735,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2959,(R Z7255 u74 74),Z2959,Z2959⟩⟩,⟨⟨(R u75 Z601 75),Z4875,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u32 Z1576 32),Z5996,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2273 112),Z6862,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3126,Z7493,Z3126,Z3126⟩⟩,⟨⟨Z926,Z5370,Z926,Z926⟩,⟨Z1819,(R (R Z6308 u25 25) u89 89),Z1819,Z1819⟩,⟨(R u48 Z2404 48),(R (R Z6982 u25 25) u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3388,Z7599,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3660,(R (R Z7719 u25 25) u89 89),(R Z188 u67 67)⟩,⟨Z1165,Z5543,Z1165,Z1165⟩,⟨Z2010,Z6540,Z2010,Z2010⟩,⟨(R u54 Z2737 54),Z7139,(R u54 Z2737 54),(R u54 Z2737 54)⟩⟩,⟨⟨Z354,Z3854,Z354,Z354⟩,⟨(R u96 Z1440 96),Z5775,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2162,Z6784,Z2162,Z2162⟩,⟨Z3002,(R Z7411 u85 85),Z3002,Z3002⟩⟩,⟨⟨Z664,Z5089,Z664,Z664⟩,⟨(R u32 Z1636 32),(R (R Z6057 u25 25) u89 89),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2312,(R Z6904 u74 74),Z2312,Z2312⟩,⟨Z3203,(R (R Z7515 u25 25) u89 89),Z3203,Z3203⟩⟩,⟨⟨Z990,Z5414,Z990,Z990⟩,⟨Z1853,(R (R Z6359 u25 25) u89 89),Z1853,Z1853⟩,⟨(R u112 Z2436 112),Z7006,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3455,Z7629,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z267,Z3716,Z7756,Z267⟩,⟨(R u32 Z1210 32),Z5580,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2030,Z6616,Z2030,Z2030⟩,⟨Z2796,(R Z7200 u74 74),Z2796,Z2796⟩⟩,⟨⟨Z401,Z3878,Z401,Z401⟩,⟨(R Z1489 u25 25),Z5827,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2201,Z6810,Z2201,Z2201⟩,⟨Z3054,(R Z7432 u85 85),Z3054,Z3054⟩⟩,⟨⟨(R Z720 u74 74),Z5209,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1655 96),Z6120,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2339,Z6937,Z2339,Z2339⟩,⟨Z3261,Z7542,Z3261,Z3261⟩⟩,⟨⟨Z1016,Z5435,Z1016,Z1016⟩,⟨Z1899,(R (R Z6406 u25 25) u89 89),Z1899,Z1899⟩,⟨(R u112 Z2477 112),(R Z7049 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3501,(R Z7648 u85 85),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z292,Z3765,Z7821,Z292⟩,⟨Z1307,Z5679,Z1307,Z1307⟩,⟨(R u112 Z2070 112),Z6704,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u54 Z2843 54),(R Z7226 u74 74),(R u54 Z2843 54),(R u54 Z2843 54)⟩⟩,⟨⟨(R u75 Z544 75),Z4800,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1533 32),Z5868,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u75 Z2231 75),(R (R Z6832 u25 25) u89 89),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3105,Z7455,Z3105,Z3105⟩⟩,⟨⟨Z774,Z5312,Z774,Z774⟩,⟨(R (R Z1761 u97 97) u114 114),Z6168,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R u48 Z2362 48),Z6961,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3331,(R (R Z7578 u25 25) u89 89),Z3331,Z3331⟩⟩,⟨⟨Z1044,Z5464,Z1044,Z1044⟩,⟨(R u54 Z1940 54),(R Z6456 u85 85),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u115 (R u113 Z2612 113) 115),Z7088,(R u115 (R u113 Z2612 113) 115),(R u115 (R u113 Z2612 113) 115)⟩,⟨Z3566,(R Z7677 u85 85),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3637,(R (R Z7704 u25 25) u89 89),(R (R Z164 u2 2) u3 3)⟩,⟨(R (R Z1145 u85 85) u118 118),Z5521,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1989,(R (R Z6511 u25 25) u89 89),Z1989,Z1989⟩,⟨Z2672,(R (R Z7120 u25 25) u89 89),Z2672,Z2672⟩⟩,⟨⟨Z335,Z3826,Z335,Z335⟩,⟨(R u75 Z1406 75),Z5748,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z6739,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨(R Z2968 u50 50),(R Z7268 u74 74),(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨Z621,Z4959,Z621,Z621⟩,⟨(R u32 Z1582 32),Z6017,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2280 112),Z6878,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3134,(R (R (R Z7501 u25 25) u85 85) u89 89),Z3134,Z3134⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5376,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1826,Z6320,Z1826,Z1826⟩,⟨(R u48 Z2408 48),(R (R Z6986 u25 25) u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3395,Z7604,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3668,(R (R Z7727 u25 25) u89 89),(R Z192 u67 67)⟩,⟨Z1191,Z5555,Z1191,Z1191⟩,⟨Z2017,Z6548,Z2017,Z2017⟩,⟨(R u54 Z2748 54),Z7151,(R u54 Z2748 54),(R u54 Z2748 54)⟩⟩,⟨⟨Z365,Z3861,Z365,Z365⟩,⟨(R u96 Z1450 96),Z5785,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2168,Z6791,Z2168,Z2168⟩,⟨Z3011,Z7416,Z3011,Z3011⟩⟩,⟨⟨(R Z669 u73 73),Z5107,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1643 96),Z6072,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2319,(R Z6908 u74 74),Z2319,Z2319⟩,⟨(R Z3210 u118 118),(R (R Z7520 u25 25) u89 89),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z995,Z5418,Z995,Z995⟩,⟨Z1858,Z6365,Z1858,Z1858⟩,⟨(R u48 Z2459 48),Z7023,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3462,(R (R (R Z7633 u25 25) u85 85) u89 89),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z276,Z3735,Z7766,Z276⟩,⟨(R u32 Z1219 32),Z5585,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2039 48),Z6632,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2809 u51 51),(R Z7206 u74 74),(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z3882,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5833,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R Z2212 u11 11),Z6816,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3074,(R (R Z7436 u25 25) u89 89),Z3074,Z3074⟩⟩,⟨⟨Z739,Z5225,Z739,Z739⟩,⟨Z1712,(R (R Z6127 u25 25) u89 89),Z1712,Z1712⟩,⟨Z2343,Z6944,Z2343,Z2343⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7548,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1023,Z5439,Z1023,Z1023⟩,⟨(R (R Z1918 u97 97) u117 117),Z6422,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u112 Z2481 112),Z7072,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3512,(R Z7654 u85 85),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z296,Z3773,Z7837,Z296⟩,⟨(R Z1329 u25 25),Z5706,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u112 Z2076 112),Z6716,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2890 u118 118),(R (R Z7234 u74 74) u85 85),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z4805,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u96 Z1547 96),Z5872,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2242,(R (R Z6837 u25 25) u89 89),Z2242,Z2242⟩,⟨Z3109,Z7460,Z3109,Z3109⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5330,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1770,(R (R (R Z6191 u25 25) u74 74) u89 89),Z1770,Z1770⟩,⟨(R u112 Z2376 112),Z6967,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3339,(R (R Z7582 u25 25) u89 89),Z3339,Z3339⟩⟩,⟨⟨Z1095,Z5470,Z1095,Z1095⟩,⟨Z1954,(R Z6472 u85 85),Z1954,Z1954⟩,⟨(R u115 (R u113 Z2616 113) 115),(R (R Z7096 u25 25) u89 89),(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩,⟨Z3591,(R Z7685 u85 85),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z64 65),Z3613,(R (R Z7691 u25 25) u89 89),(R u65 Z64 65)⟩,⟨(R u54 Z1102 54),Z5483,(R u54 Z1102 54),(R u54 Z1102 54)⟩,⟨Z1968,(R (R Z6493 u25 25) u89 89),Z1968,Z1968⟩,⟨Z2646,Z7103,Z2646,Z2646⟩⟩,⟨⟨Z308,Z3799,Z308,Z308⟩,⟨(R (R Z1354 u74 74) u89 89),Z5715,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2089,Z6722,Z2089,Z2089⟩,⟨(R u49 Z2904 49),(R (R (R Z7241 u25 25) u74 74) u89 89),(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨Z565,Z4812,Z565,Z565⟩,⟨(R u96 Z1558 96),(R Z5963 u74 74),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2253 48),Z6844,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3117,Z7484,Z3117,Z3117⟩⟩,⟨⟨Z883,Z5337,Z883,Z883⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6212 u74 74),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2387 112),(R Z6972 u85 85),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3359,Z7588,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z181,Z3645,(R (R Z7710 u25 25) u89 89),Z181⟩,⟨Z1152,Z5533,Z1152,Z1152⟩,⟨Z1995,(R (R Z6524 u25 25) u89 89),Z1995,Z1995⟩,⟨(R u54 (R u49 Z2688 49) 54),(R (R Z7126 u25 25) u89 89),(R u54 (R u49 Z2688 49) 54),(R u54 (R u49 Z2688 49) 54)⟩⟩,⟨⟨Z346,Z3831,Z346,Z346⟩,⟨(R u32 Z1424 32),Z5753,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2144,(R Z6749 u74 74),Z2144,Z2144⟩,⟨Z2991,(R Z7287 u74 74),Z2991,Z2991⟩⟩,⟨⟨(R u9 Z630 9),Z5056,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1603 96),(R Z6036 u74 74),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2292,(R Z6889 u85 85),Z2292,Z2292⟩,⟨(R (R Z3157 u117 117) u121 121),(R Z7508 u85 85),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5393,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1843,Z6344,Z1843,Z1843⟩,⟨(R u112 Z2429 112),Z6992,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3434,Z7611,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3684,(R (R Z7732 u25 25) u89 89),(R u65 Z233 65)⟩,⟨(R Z1197 u85 85),Z5563,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2023,Z6580,Z2023,Z2023⟩,⟨(R u54 (R Z2756 u50 50) 54),Z7167,(R u54 (R Z2756 u50 50) 54),(R u54 (R Z2756 u50 50) 54)⟩⟩,⟨⟨Z379,Z3869,Z379,Z379⟩,⟨(R u96 Z1458 96),Z5794,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2184 u74 74),Z6798,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R Z3023 u51 51),Z7422,(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨Z692,Z5122,Z692,Z692⟩,⟨(R u96 Z1648 96),Z6100,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2330,(R Z6914 u74 74),Z2330,Z2330⟩,⟨Z3234,Z7527,Z3234,Z3234⟩⟩,⟨⟨Z1003,Z5427,Z1003,Z1003⟩,⟨Z1869,Z6386,Z1869,Z1869⟩,⟨(R u48 Z2467 48),(R Z7038 u74 74),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3488,(R (R (R Z7639 u25 25) u85 85) u89 89),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z284,Z3758,Z7783,Z284⟩,⟨(R u96 Z1238 96),Z5628,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2048 48),Z6652,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u115 Z2830 115),(R (R (R Z7216 u25 25) u74 74) u89 89),(R u115 Z2830 115),(R u115 Z2830 115)⟩⟩,⟨⟨(R u9 Z465 9),Z4751,(R u9 Z465 9),(R u9 Z465 9)⟩,⟨Z1519,Z5852,Z1519,Z1519⟩,⟨(R u75 Z2224 75),(R Z6825 u85 85),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3081,(R (R Z7442 u25 25) u89 89),Z3081,Z3081⟩⟩,⟨⟨(R Z749 u11 11),Z5257,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6141,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2348,Z6951,Z2348,Z2348⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7568 u85 85),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1031,Z5454,Z1031,Z1031⟩,⟨Z1924,Z6436,Z1924,Z1924⟩,⟨(R u112 Z2487 112),Z7080,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3521,(R Z7664 u85 85),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3617,(R (R Z7696 u25 25) u89 89),(R u65 Z71 65)⟩,⟨(R u54 Z1114 54),Z5492,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R Z1974 u118 118),(R (R Z6501 u25 25) u89 89),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7109 u85 85),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3816,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R Z1359 u74 74),Z5728,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u9 Z2096 9),Z6728,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨Z2950,(R (R (R Z7246 u25 25) u74 74) u89 89),Z2950,Z2950⟩⟩,⟨⟨Z591,Z4848,Z591,Z591⟩,⟨(R u32 Z1573 32),(R (R Z5986 u25 25) u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2260 48),Z6852,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3121,(R (R Z7490 u25 25) u89 89),Z3121,Z3121⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5360,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u115 Z1808 115),Z6300,(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨Z2401,(R Z6979 u85 85),Z2401,Z2401⟩,⟨Z3380,Z7594,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z185,Z3654,(R (R Z7715 u25 25) u89 89),Z185⟩,⟨Z1161,Z5539,Z1161,Z1161⟩,⟨Z2004,Z6533,Z2004,Z2004⟩,⟨(R u49 Z2698 49),Z7131,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨(R Z351 u67 67),Z3848,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1431 32),Z5764,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2156,Z6780,Z2156,Z2156⟩,⟨(R (R Z2996 u114 114) u121 121),Z7402,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z658,Z5065,Z658,Z658⟩,⟨(R u96 Z1608 96),Z6048,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2307,Z6895,Z2307,Z2307⟩,⟨Z3181,(R (R Z7512 u25 25) u89 89),Z3181,Z3181⟩⟩,⟨⟨(R u115 Z980 115),Z5409,(R u115 Z980 115),(R u115 Z980 115)⟩,⟨Z1847,(R Z6356 u85 85),Z1847,Z1847⟩,⟨(R u112 Z2433 112),Z7002,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3451,Z7619,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z261,Z3712,Z7748,Z261⟩,⟨(R u32 Z1203 32),Z5574,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2027,Z6600,Z2027,Z2027⟩,⟨Z2789,(R Z7192 u74 74),Z2789,Z2789⟩⟩,⟨⟨Z385,Z3874,Z385,Z385⟩,⟨Z1480,Z5816,Z1480,Z1480⟩,⟨Z2189,(R (R Z6807 u25 25) u89 89),Z2189,Z2189⟩,⟨(R u115 Z3045 115),(R Z7428 u85 85),(R u115 Z3045 115),(R u115 Z3045 115)⟩⟩,⟨⟨Z705,Z5189,Z705,Z705⟩,⟨(R u96 Z1652 96),Z6112,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2335,(R Z6934 u85 85),Z2335,Z2335⟩,⟨Z3251,Z7535,Z3251,Z3251⟩⟩,⟨⟨Z1012,Z5432,Z1012,Z1012⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z6402 u85 85),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u112 Z2474 112),(R Z7044 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3496,(R Z7643 u85 85),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z289,Z3762,Z7813,Z289⟩,⟨(R u96 Z1245 96),Z5668,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2064 112),Z6672,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2837 u117 117),(R Z7223 u74 74),(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨Z472,Z4769,Z472,Z472⟩,⟨(R u32 Z1523 32),Z5863,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u75 Z2228 75),(R (R Z6829 u25 25) u89 89),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3101,Z7447,Z3101,Z3101⟩⟩,⟨⟨(R u75 Z767 75),Z5291,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z1756,Z6157,Z1756,Z1756⟩,⟨(R u48 Z2352 48),Z6956,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3322,(R Z7574 u85 85),Z3322,Z3322⟩⟩,⟨⟨Z1039,Z5460,Z1039,Z1039⟩,⟨Z1931,(R (R (R Z6450 u25 25) u85 85) u89 89),Z1931,Z1931⟩,⟨(R u115 (R u113 Z2603 113) 115),(R (R Z7084 u25 25) u89 89),(R u115 (R u113 Z2603 113) 115),(R u115 (R u113 Z2603 113) 115)⟩,⟨Z3536,(R Z7672 u85 85),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3632,(R (R Z7701 u25 25) u89 89),Z159⟩,⟨(R Z1142 u85 85),Z5505,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1978,(R (R Z6506 u25 25) u89 89),Z1978,Z1978⟩,⟨(R u115 Z2662 115),(R Z7117 u85 85),(R u115 Z2662 115),(R u115 Z2662 115)⟩⟩,⟨⟨Z329,Z3823,Z329,Z329⟩,⟨(R (R Z1386 u11 11) u25 25),Z5745,(R (R Z1386 u11 11) u25 25),(R (R Z1386 u11 11) u25 25)⟩,⟨Z2110,(R Z6736 u85 85),Z2110,Z2110⟩,⟨Z2962,(R Z7261 u74 74),Z2962,Z2962⟩⟩,⟨⟨(R Z617 u74 74),Z4900,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1577 32),Z6000,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2274 112),Z6863,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3127,Z7497,Z3127,Z3127⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5371,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1820,Z6311,Z1820,Z1820⟩,⟨(R u48 Z2405 48),(R (R Z6983 u25 25) u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3390,Z7601,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3661,(R (R Z7720 u25 25) u89 89),(R Z189 u67 67)⟩,⟨Z1167,Z5547,Z1167,Z1167⟩,⟨Z2013,Z6541,Z2013,Z2013⟩,⟨(R u54 Z2742 54),Z7141,(R u54 Z2742 54),(R u54 Z2742 54)⟩⟩,⟨⟨Z356,Z3858,Z356,Z356⟩,⟨(R u96 Z1444 96),Z5776,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2164,Z6787,Z2164,Z2164⟩,⟨Z3005,(R (R Z7412 u25 25) u89 89),Z3005,Z3005⟩⟩,⟨⟨(R Z665 u73 73),Z5091,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1638 32),(R (R Z6058 u25 25) u89 89),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2313,(R (R Z6905 u74 74) u85 85),Z2313,Z2313⟩,⟨(R Z3205 u118 118),(R (R Z7516 u25 25) u89 89),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z991,Z5415,Z991,Z991⟩,⟨Z1854,(R (R Z6360 u25 25) u89 89),Z1854,Z1854⟩,⟨(R u112 Z2437 112),Z7016,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3456,Z7630,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3719,Z7757,(R (R Z268 u2 2) u5 5)⟩,⟨(R u32 Z1212 32),Z5581,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2032 48),Z6620,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2797,(R Z7202 u74 74),Z2797,Z2797⟩⟩,⟨⟨Z403,Z3879,Z403,Z403⟩,⟨Z1502,Z5830,Z1502,Z1502⟩,⟨Z2203,Z6811,Z2203,Z2203⟩,⟨Z3060,(R Z7433 u85 85),Z3060,Z3060⟩⟩,⟨⟨Z721,Z5211,Z721,Z721⟩,⟨(R u96 Z1656 96),(R Z6124 u85 85),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2340,Z6940,Z2340,Z2340⟩,⟨Z3262,Z7544,Z3262,Z3262⟩⟩,⟨⟨Z1017,Z5436,Z1017,Z1017⟩,⟨Z1901,(R (R Z6408 u25 25) u89 89),Z1901,Z1901⟩,⟨(R u112 Z2478 112),(R Z7051 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3505,(R Z7649 u85 85),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z293,Z3767,Z7822,Z293⟩,⟨Z1325,Z5681,Z1325,Z1325⟩,⟨(R u112 Z2071 112),Z6708,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u54 Z2844 54),(R (R (R (R Z7227 u25 25) u74 74) u85 85) u89 89),(R u54 Z2844 54),(R u54 Z2844 54)⟩⟩,⟨⟨(R u75 Z545 75),Z4802,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1534 32),Z5869,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u75 Z2233 75),(R (R Z6833 u25 25) u89 89),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3106,Z7457,Z3106,Z3106⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5314,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1762 u97 97) u114 114),(R Z6175 u74 74),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R u48 Z2363 48),Z6962,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3333,(R (R Z7579 u25 25) u89 89),Z3333,Z3333⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5467,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R u54 Z1943 54),(R Z6460 u85 85),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u115 (R u113 Z2613 113) 115),Z7089,(R u115 (R u113 Z2613 113) 115),(R u115 (R u113 Z2613 113) 115)⟩,⟨Z3572,(R Z7682 u85 85),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3639,(R (R Z7705 u25 25) u89 89),(R (R Z165 u2 2) u3 3)⟩,⟨(R (R Z1146 u85 85) u118 118),Z5524,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z1990,(R (R Z6512 u25 25) u89 89),Z1990,Z1990⟩,⟨(R Z2680 u114 114),(R (R Z7121 u25 25) u89 89),(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z336,Z3827,Z336,Z336⟩,⟨(R Z1408 u89 89),Z5749,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z6741,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨(R Z2970 u50 50),(R Z7274 u74 74),(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z622,Z4971,Z622,Z622⟩,⟨(R u96 Z1599 96),Z6020,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2281 112),(R Z6884 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R (R Z3152 u117 117) u121 121),(R Z7502 u85 85),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z936,Z5377,Z936,Z936⟩,⟨Z1828,Z6324,Z1828,Z1828⟩,⟨(R u48 Z2409 48),(R (R Z6988 u25 25) u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3397,Z7606,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3670,(R (R Z7728 u25 25) u89 89),(R u65 Z221 65)⟩,⟨Z1193,Z5558,Z1193,Z1193⟩,⟨Z2018,Z6560,Z2018,Z2018⟩,⟨(R u54 Z2749 54),Z7152,(R u54 Z2749 54),(R u54 Z2749 54)⟩⟩,⟨⟨Z366,Z3862,Z366,Z366⟩,⟨(R u96 Z1451 96),Z5786,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2170,(R Z6794 u85 85),Z2170,Z2170⟩,⟨Z3012,Z7417,Z3012,Z3012⟩⟩,⟨⟨(R Z670 u73 73),Z5110,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1644 96),Z6080,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2326,(R Z6909 u74 74),Z2326,Z2326⟩,⟨Z3211,(R (R Z7521 u25 25) u89 89),Z3211,Z3211⟩⟩,⟨⟨Z997,Z5420,Z997,Z997⟩,⟨Z1859,Z6367,Z1859,Z1859⟩,⟨(R u48 Z2461 48),Z7024,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3463,(R (R (R Z7634 u25 25) u85 85) u89 89),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z277,Z3738,Z7767,Z277⟩,⟨(R u32 Z1221 32),Z5586,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2041 48),Z6637,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2810 u51 51),(R Z7207 u74 74),(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z3883,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R Z1515 u89 89),Z5834,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R Z2214 u11 11),(R (R (R Z6818 u25 25) u85 85) u89 89),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3075,(R (R Z7437 u25 25) u89 89),Z3075,Z3075⟩⟩,⟨⟨(R Z745 u11 11),Z5227,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨Z1723,(R (R Z6128 u25 25) u89 89),Z1723,Z1723⟩,⟨Z2344,Z6946,Z2344,Z2344⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7554,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1025,Z5440,Z1025,Z1025⟩,⟨(R Z1919 u97 97),Z6424,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u112 Z2482 112),Z7073,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3514,(R Z7656 u85 85),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z297,Z3774,Z297,Z297⟩,⟨(R Z1330 u25 25),Z5707,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2083,Z6717,Z2083,Z2083⟩,⟨(R Z2892 u118 118),(R (R Z7237 u74 74) u85 85),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z4807,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u96 Z1548 96),Z5930,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2243 48),(R (R Z6838 u25 25) u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3112,Z7468,Z3112,Z3112⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5332,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R (R Z6192 u25 25) u74 74) u89 89),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2377 112),Z6968,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3341,(R (R Z7584 u25 25) u89 89),Z3341,Z3341⟩⟩,⟨⟨Z1096,Z5473,Z1096,Z1096⟩,⟨Z1955,(R Z6480 u85 85),Z1955,Z1955⟩,⟨(R u115 (R u113 Z2617 113) 115),Z7097,(R u115 (R u113 Z2617 113) 115),(R u115 (R u113 Z2617 113) 115)⟩,⟨Z3593,(R Z7687 u85 85),Z3593,Z3593⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39057 ok39057)

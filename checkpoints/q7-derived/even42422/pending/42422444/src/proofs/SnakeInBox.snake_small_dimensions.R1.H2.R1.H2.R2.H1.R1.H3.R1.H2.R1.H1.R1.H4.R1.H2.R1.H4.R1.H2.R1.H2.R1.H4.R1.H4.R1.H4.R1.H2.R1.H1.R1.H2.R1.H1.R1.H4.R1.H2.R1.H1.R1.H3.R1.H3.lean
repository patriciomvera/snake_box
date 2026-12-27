import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s15741 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 738665109035188232) (lf 90117) (lf 90117)) (lf 3959840795) (lf 69826572574799) (lf 6862945487022662680606)) (node (node (lf 82209907429036952849072136) (lf 11006853156) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 116561655931012) (lf 3416479) (lf 9298086850338686091310)) (node (node (lf 86441664369572614550765582) (lf 7305793441184017317910) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 999913480378695822) (lf 3506497) (lf 9372081028500401651824)) (node (node (lf 91277957943850287122137102) (lf 111058056986674) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 8389369933) (lf 3359103) (lf 1157536168062566468))) (node (node (node (lf 4764803079) (lf 882780301540491272) (lf 4764803079) (lf 4764803079)) (lf 8389107765) (lf 1675405039931916340) (lf 9150422816960100646942)) (node (node (lf 47830836371463) (lf 999474) (lf 47830836371463) (lf 47830836371463)) (lf 114912455614661) (lf 3408153) (lf 9371864822732938641460)) (node (node (lf 29140078370853) (lf 84669777723418) (lf 29140078370853) (lf 29140078370853)) (lf 185823505596499) (lf 3457357) (lf 17248206870)) (node (node (lf 7583703057) (lf 108859839103046) (lf 7583703057) (lf 7583703057)) (lf 17114587343) (lf 6862891440528599253016) (lf 1157554860163170378))) (node (node (node (lf 110512261177481) (lf 107761669537806) (lf 110512261177481) (lf 110512261177481)) (lf 12819325103) (lf 1702428837122097210) (lf 9372026945722454507560)) (node (node (lf 10268893321) (lf 13556990026) (lf 10268893321) (lf 10268893321)) (lf 981897982156300426) (lf 3227941) (lf 8855364999165921312826)) (node (node (lf 11678318759) (lf 909817289648783396) (lf 11678318759) (lf 11678318759)) (lf 14564384919) (lf 3490145) (lf 1157533965415399438)) (node (lf 31339638579237) (lf 2105561) (lf 8043492070646436053020) (lf 17247977582))) (node (node (node (lf 13624369291) (lf 10067329046) (lf 13624369291) (lf 13624369291)) (lf 2105529) (lf 1056893) (lf 8855419034664868462636)) (node (node (lf 981886983818403978) (lf 747675611254013966) (lf 981886983818403978) (lf 981886983818403978)) (lf 1062970472298815690) (lf 3195187) (lf 8855419052257054507084)) (node (node (lf 163831125213194) (lf 891803993067012134) (lf 163831125213194) (lf 163831125213194)) (lf 67626206978123) (lf 3424633) (lf 90170759004196)) (node (lf 3825655833) (lf 136355549610152) (lf 7527109337371195686940) (lf 9127804936)))) (node (node (node (node (lf 1089541) (lf 738665111182671880) (lf 1089541) (lf 1089541)) (lf 94905178124558541550665754) (lf 8523735087) (lf 6862972508620426952734)) (node (node (lf 936845490254913672) (lf 111061815083046) (lf 936845490254913672) (lf 936845490254913672)) (lf 4899528711) (lf 3547567) (lf 9298122879135705120814)) (node (node (lf 8191210140627843104910) (lf 909809595886157846) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 5436416017) (lf 3195205) (lf 17248092168)) (node (node (lf 104465417232550) (lf 8188182578) (lf 104465417232550) (lf 104465417232550)) (lf 14832853197) (lf 3539327) (lf 141300398456900))) (node (node (node (lf 2617434119) (lf 891787501197901832) (lf 2617434119) (lf 2617434119)) (lf 12685107357) (lf 16711868599) (lf 8043699237328807100446)) (node (node (lf 100615985504407) (lf 13154238532) (lf 100615985504407) (lf 100615985504407)) (lf 14564270279) (lf 3244315) (lf 8043618185729653817398)) (node (node (lf 95119098552453) (lf 891797394118197274) (lf 95119098552453) (lf 95119098552453)) (lf 64327135158341) (lf 3227987) (lf 17248321572)) (node (node (lf 11879686313) (lf 111058057052234) (lf 11879686313) (lf 11879686313)) (lf 761937) (lf 9371765728147973521432) (lf 141303082745938))) (node (node (node (lf 900812294115631236) (lf 9530359822) (lf 900812294115631236) (lf 900812294115631236)) (lf 516157) (lf 114852675792889672658288700) (lf 8855220876281263800364)) (node (node (lf 32437673631771) (lf 950382) (lf 32437673631771) (lf 32437673631771)) (lf 1679437) (lf 3211559) (lf 8855419042361449857082)) (node (node (lf 22542605918217) (lf 7453367401470543560740) (lf 22542605918217) (lf 22542605918217)) (lf 999917878962077846) (lf 3285391) (lf 141297311170582)) (node (lf 103366442524836) (lf 909383) (lf 9371657643955939688476) (lf 78074452492296))) (node (node (node (lf 43433863553039) (lf 108861986488346) (lf 43433863553039) (lf 43433863553039)) (lf 9445588753034933305504) (lf 2105597) (lf 9371756733043346669614)) (node (node (lf 1279072875734892573) (lf 882783599672721422) (lf 1279072875734892573) (lf 1279072875734892573)) (lf 43435743043599) (lf 3326259) (lf 9298276018015710412876)) (node (node (lf 7315234853) (lf 909818391576526886) (lf 7315234853) (lf 7315234853)) (lf 67626072629275) (lf 3539321) (lf 1157536166049300518)) (node (lf 3825541145) (lf 68727060930605) (lf 9150422815860589019164) (lf 639585921259388936)))) (node (node (node (node (lf 1122437) (lf 747672312316477448) (lf 1122437) (lf 1122437)) (lf 12617998490) (lf 111225898279995991998988336) (lf 6863008537417445982238)) (node (node (lf 14295670937) (lf 11141070886) (lf 14295670937) (lf 14295670937)) (lf 118211393167559) (lf 3293455) (lf 9371927869829187059758)) (node (node (lf 270365) (lf 7453223280784909303834) (lf 270365) (lf 270365)) (lf 14027448465) (lf 3342663) (lf 909801896485855240)) (node (node (lf 104465350049934) (lf 909834885056249924) (lf 104465350049934) (lf 104465350049934)) (lf 6376087583) (lf 6862900443329807499280) (lf 1157554859894734918))) (node (node (node (lf 13745036271621) (lf 74774978641928) (lf 13745036271621) (lf 13745036271621)) (lf 4228341807) (lf 13872528070710125068344) (lf 8855419026968287068190)) (node (node (lf 117658348617879) (lf 13288226886) (lf 117658348617879) (lf 117658348617879)) (lf 7969930299079227113608) (lf 3391773) (lf 9371900852629469298742)) (node (node (lf 98967590576260) (lf 84669777985562) (lf 98967590576260) (lf 98967590576260)) (lf 120960776315076) (lf 3391829) (lf 17248600134)) (node (node (lf 16174686377) (lf 111058862637130) (lf 16174686377) (lf 16174686377)) (lf 1827037) (lf 6198817663272125448220) (lf 141303082811500))) (node (node (node (lf 1812062219) (lf 91269531746326) (lf 1812062219) (lf 1812062219)) (lf 466993) (lf 1153060608667254972) (lf 8043618180232095678508)) (node (node (lf 50031738740763) (lf 7231799294908138962958) (lf 50031738740763) (lf 50031738740763)) (lf 59928551710789) (lf 3162411) (lf 9150666026733141884986)) (node (node (lf 11342766245) (lf 891802893958037540) (lf 11342766245) (lf 11342766245)) (lf 8120901705) (lf 3457393) (lf 1157533966220705818)) (node (lf 11437260579666835849238) (lf 16712081609) (lf 8043555121041219354652) (lf 91268592222216))) (node (node (node (lf 113811198713999) (lf 10335764506) (lf 113811198713999) (lf 113811198713999)) (lf 46734412128261) (lf 3195139) (lf 8043618181331607306286)) (node (node (lf 1302559) (lf 78073111101454) (lf 1302559) (lf 1302559)) (lf 114912858300615) (lf 3506487) (lf 9372081009808703979598)) (node (node (lf 129754989985965) (lf 91267653337126) (lf 129754989985965) (lf 129754989985965)) (lf 122060556427418) (lf 3277179) (lf 141298385240102)) (node (lf 12416639145) (lf 139104396091565) (lf 8043699236229295472668) (lf 6051207670890045292552)))) (node (node (node (node (lf 1613957) (lf 74774173073416) (lf 1613957) (lf 1613957)) (lf 4094124061) (lf 68727597867093) (lf 7822257243650597011486)) (node (node (lf 1237015) (lf 671794) (lf 1237015) (lf 1237015)) (lf 1646665) (lf 3490065) (lf 9372080992216517935150)) (node (node (lf 1319069) (lf 738675009471676442) (lf 1319069) (lf 1319069)) (lf 16174948497) (lf 3244363) (lf 141296371875848)) (node (node (lf 3288702993) (lf 909835981883523142) (lf 3288702993) (lf 3288702993)) (lf 14967070935) (lf 8043618164838932889616) (lf 108859839004705))) (node (node (node (lf 79791760605869319544422404) (lf 74774978920456) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 4228243487) (lf 69827377979451) (lf 9372026940224896368670)) (node (node (lf 10330428900450345598984) (lf 13288554566) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1486237360290619402) (lf 3408159) (lf 9372080996614564446262)) (node (node (lf 3154436103) (lf 84670583521306) (lf 3154436103) (lf 3154436103)) (lf 52232641470487) (lf 3375457) (lf 2105466)) (node (node (lf 168228903354419) (lf 8188231790) (lf 168228903354419) (lf 168228903354419)) (lf 1810649) (lf 7379409283991684235292) (lf 8657993838))) (node (node (node (lf 5033385995) (lf 111060741341206) (lf 5033385995) (lf 5033385995)) (lf 1564833) (lf 14093889002892771967038) (lf 9371864818334892130348)) (node (node (lf 10404369013426501148682) (lf 7453223274187839537166) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 130305886871749) (lf 3326251) (lf 9372026963314640552008)) (node (node (lf 11342766217) (lf 909817292870205476) (lf 11342766217) (lf 11342766217)) (lf 14564384981) (lf 3178869) (lf 141297579933722)) (node (lf 12819292327) (lf 16644964552) (lf 6863008536317934354460) (lf 111059801817096))) (node (node (node (lf 927837191354310794) (lf 108862657576996) (lf 927837191354310794) (lf 927837191354310794)) (lf 117111747322053) (lf 3293443) (lf 8043699246124900122670)) (node (node (lf 34636696870927) (lf 738672805616582678) (lf 34636696870927) (lf 34636696870927)) (lf 122609439662223) (lf 3375425) (lf 9372081014206750490710)) (node (node (lf 7449468967) (lf 107759522054194) (lf 7449468967) (lf 7449468967)) (lf 6241869901) (lf 3416479) (lf 17247649842)) (node (lf 1531963) (lf 138554573168812) (lf 9298140883638609985564) (lf 693629114908885000))))) (node (node (node (node (node (lf 141837671120900) (lf 7231862342004387381256) (lf 141837671120900) (lf 141837671120900)) (lf 8254873651) (lf 69826572574767) (lf 8043537107742221467678)) (node (node (lf 10035389090458612408328) (lf 11140481062) (lf 10035389090458612408328) (lf 10035389090458612408328)) (lf 116561924366468) (lf 3449251) (lf 9371873826633658515502)) (node (node (lf 87421577519247) (lf 882787997719232534) (lf 87421577519247) (lf 87421577519247)) (lf 5436448841) (lf 3522881) (lf 9372081032898448162936)) (node (node (lf 97318524477583) (lf 7382646834) (lf 97318524477583) (lf 97318524477583)) (lf 6241755165) (lf 3383707) (lf 141300398178372))) (node (node (node (lf 1543626759) (lf 882780301943144456) (lf 1543626759) (lf 1543626759)) (lf 4094009373) (lf 2040023) (lf 9297996769550045495326)) (node (node (lf 47832447049751) (lf 108864805060676) (lf 47832447049751) (lf 47832447049751)) (lf 13490512069) (lf 3424537) (lf 9298113875234985246772)) (node (node (lf 1315075283132653572) (lf 882790194863439898) (lf 1315075283132653572) (lf 1315075283132653572)) (lf 1744981) (lf 3490125) (lf 10805788698)) (node (node (lf 11879702701) (lf 108859436679238) (lf 11879702701) (lf 11879702701)) (lf 14966972575) (lf 8043483061248158040088) (lf 141300801060938))) (node (node (node (lf 110512261243017) (lf 108861181181966) (lf 110512261243017) (lf 110512261243017)) (lf 12819292335) (lf 1702429936633724986) (lf 9372080988917983051816)) (node (node (lf 14563877015) (lf 901202) (lf 14563877015) (lf 14563877015)) (lf 113263389532298) (lf 3260709) (lf 9298086856935755857978)) (node (node (lf 12215189671) (lf 90165456814116) (lf 12215189671) (lf 12215189671)) (lf 14967038151) (lf 3514795) (lf 141296774299662)) (node (lf 33538661834789) (lf 2105553) (lf 8855148809891132719132) (lf 8188231713))) (node (node (node (lf 1171471) (lf 91269800181786) (lf 1171471) (lf 1171471)) (lf 1450145) (lf 1056889) (lf 9298140892434703007788)) (node (node (lf 981886983952621706) (lf 747675611656667150) (lf 981886983952621706) (lf 981886983952621706)) (lf 1062970472298815684) (lf 3227955) (lf 9298140910026889052236)) (node (node (lf 163831125229578) (lf 891803993469665318) (lf 163831125229578) (lf 163831125229578)) (lf 67626072694859) (lf 3449251) (lf 141298251022372)) (node (lf 8120639543) (lf 136355549610152) (lf 7600896313666168111132) (lf 6051171642093026263048)))) (node (node (node (node (lf 2483101701) (lf 738665113061720072) (lf 2483101701) (lf 2483101701)) (lf 12752224443) (lf 69826438094895) (lf 8043564129339985739806)) (node (node (lf 10537345157) (lf 11140743206) (lf 10537345157) (lf 10537345157)) (lf 5839118407) (lf 3211529) (lf 8855419035764380090414)) (node (node (lf 8191210140627843072142) (lf 82471157612566) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 7583965201) (lf 3260741) (lf 725162012505718792)) (node (node (lf 96768768655502) (lf 7453376426261984362564) (lf 96768768655502) (lf 96768768655502)) (lf 14832804045) (lf 5829873768000938803216) (lf 107762945048644))) (node (node (node (lf 4764917767) (lf 909801897023062024) (lf 4764917767) (lf 4764917767)) (lf 12685058221) (lf 1761463) (lf 9298077834343338311710)) (node (node (lf 118208171548823) (lf 13154287684) (lf 118208171548823) (lf 118208171548823)) (lf 13490512009) (lf 3277083) (lf 9297996782744185028662)) (node (node (lf 98967590600869) (lf 891797395997245466) (lf 98967590600869) (lf 98967590600869)) (lf 12544308438262711230532) (lf 3277139) (lf 17248337958)) (node (node (lf 11879686289) (lf 111058862358602) (lf 11879686289) (lf 11879686289)) (lf 1056857) (lf 8043618169236979400728) (lf 17247879250))) (node (node (node (lf 900812294652502148) (lf 9530408974) (lf 900812294652502148) (lf 900812294652502148)) (lf 516153) (lf 114852675792889672121417788) (lf 9297942734051098345516)) (node (node (lf 50029859676187) (lf 999534) (lf 50029859676187) (lf 50029859676187)) (lf 44535388921925) (lf 3309863) (lf 9150566947541339553850)) (node (node (lf 10920724719606218145800) (lf 882795695105933348) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 8120901719) (lf 3375473) (lf 141297311449110)) (node (lf 1499191) (lf 909351) (lf 6862945485923151052828) (lf 82472499068936))) (node (node (node (lf 81605370723245044522893318) (lf 111061009776666) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 1613893) (lf 2105593) (lf 7600878309163263246382)) (node (node (lf 12684861595) (lf 891790799330131982) (lf 12684861595) (lf 12684861595)) (lf 61028197556239) (lf 3391797) (lf 9372062994310682837068)) (node (node (lf 11068532865974057410596) (lf 909818391979180070) (lf 11068532865974057410596) (lf 11068532865974057410596)) (lf 121510733373595) (lf 3187075) (lf 141298384912422)) (node (lf 8120639529) (lf 62129722466349) (lf 9297996768450533867548) (lf 639585921662042120)))) (node (node (node (node (lf 11074084997) (lf 747672312719130632) (lf 11074084997) (lf 11074084997)) (lf 12752216218) (lf 13577380161132323012656) (lf 8043600158137004769310)) (node (node (lf 14295670941) (lf 13153894450) (lf 14295670941) (lf 14295670941)) (lf 13826064583) (lf 3375377) (lf 9150666020136072118318)) (node (node (lf 270361) (lf 738675006787321882) (lf 270361) (lf 270361)) (lf 14027432137) (lf 3457353) (lf 909815644542287880)) (node (node (lf 3288719405) (lf 107759522168900) (lf 3288719405) (lf 3288719405)) (lf 8523604055) (lf 8043492064049366286352) (lf 141300532625478))) (node (node (node (lf 22541666230281) (lf 1062924286232985608) (lf 22541666230281) (lf 22541666230281)) (lf 4228341791) (lf 1693423836756377656) (lf 9150566932148176764958)) (node (node (lf 117659959230615) (lf 129755660517446) (lf 117659959230615) (lf 117659959230615)) (lf 1663051) (lf 3440925) (lf 9371927874227233570870)) (node (node (lf 1368103) (lf 84670180638746) (lf 1368103) (lf 1368103)) (lf 1761367) (lf 3359063) (lf 17248911468)) (node (node (lf 16174686353) (lf 7785529426) (lf 16174686353) (lf 16174686353)) (lf 1827025) (lf 6346391615862070296604) (lf 129753177604204))) (node (node (node (lf 122891) (lf 10066739222) (lf 122891) (lf 122891)) (lf 96718788214909369626001440) (lf 69827243663455) (lf 9371783753541599313964)) (node (node (lf 10404368998033204142090) (lf 6051225688587089690638) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 12249124504285802504266) (lf 3244331) (lf 9298239979323086733370)) (node (node (lf 97318121824393) (lf 891802894360690724) (lf 97318121824393) (lf 97318121824393)) (lf 5973286937) (lf 3482023) (lf 1157536165243994138)) (node (lf 101717107859607) (lf 16712081577) (lf 9297933718055750565916) (lf 9127215112))) (node (node (node (lf 113811198828687) (lf 91270471270436) (lf 113811198828687) (lf 113811198828687)) (lf 1459208065542299652) (lf 3227907) (lf 8855274920576303972398)) (node (node (lf 17044242358287) (lf 78073513803790) (lf 17044242358287) (lf 17044242358287)) (lf 114912858300559) (lf 3522871) (lf 9372026969911710318676)) (node (node (lf 1062952877965025444) (lf 891820483057057842) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 999920078253801626) (lf 3309947) (lf 141300398063666)) (node (lf 12416639129) (lf 132507057627309) (lf 8043735265026314502172) (lf 7231799291609604079624)))) (node (node (node (node (lf 1006706695) (lf 7305793433487435923464) (lf 1006706695) (lf 1006706695)) (lf 8389107771) (lf 68727597867061) (lf 7896044219945569435678)) (node (node (lf 30238650343447) (lf 15838576690) (lf 30238650343447) (lf 30238650343447)) (lf 40136939708425) (lf 3522833) (lf 9371765743541136310324)) (node (node (lf 1319065) (lf 882790193923768346) (lf 1319065) (lf 1319065)) (lf 50033618231379) (lf 3260747) (lf 141296371925000)) (node (node (lf 7583703085) (lf 909835983762571334) (lf 7583703085) (lf 7583703085)) (lf 14967070927) (lf 9372026932528314974224) (lf 108860309192774))) (node (node (node (lf 110512261111941) (lf 90169483231246) (lf 110512261111941) (lf 110512261111941)) (lf 8523341871) (lf 68727731871803) (lf 9372080983420424912926)) (node (node (lf 10330573028833030774806) (lf 13556662346) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 120410416455883) (lf 3490079) (lf 8043681238323460374586)) (node (node (lf 3691307015) (lf 7453232293481722200100) (lf 3691307015) (lf 3691307015)) (lf 47834326425623) (lf 3408225) (lf 1157507577135939598)) (node (lf 168229171789875) (lf 1810641) (lf 7526983236581629083676) (lf 17247928430))) (node (node (node (lf 614411) (lf 10067001366) (lf 614411) (lf 614411)) (lf 2105535) (lf 140754602934462) (lf 8855364991469339918380)) (node (node (lf 837756402579759242) (lf 738668409717555214) (lf 837756402579759242) (lf 837756402579759242)) (lf 130306960629963) (lf 3506477) (lf 9372081006510169096264)) (node (node (lf 11342749833) (lf 90168141709348) (lf 11342749833) (lf 11342749833)) (lf 14564384969) (lf 3277173) (lf 1157533966891794468)) (node (lf 12282290327) (lf 16644964520) (lf 8043600157037493141532) (lf 9127477256))) (node (node (node (lf 26939175854089) (lf 111061680865316) (lf 26939175854089) (lf 26939175854089)) (lf 112713432342661) (lf 3318163) (lf 9298077843139431333934)) (node (node (lf 52228882915343) (lf 7231862349700968775702) (lf 52228882915343) (lf 52228882915343)) (lf 999913480378728646) (lf 3408193) (lf 9298239996915272777818)) (node (node (lf 7449600047) (lf 107760327360562) (lf 7449600047) (lf 7449600047)) (lf 8389369947) (lf 3441021) (lf 141303082745906)) (node (lf 33539064487963) (lf 1135039063399170220) (lf 9371927859933582409756) (lf 693629116787933192))))) (node (node (node (node (node (lf 1138821) (lf 7305649318299359805448) (lf 1138821) (lf 1138821)) (lf 67623924949019) (lf 62129856700463) (lf 6862963501421172195358)) (node (node (lf 936845490254913678) (lf 107763280150566) (lf 936845490254913678) (lf 936845490254913678)) (lf 1630279) (lf 3482023) (lf 9298113871936450363438)) (node (node (lf 122606218076303) (lf 891795196973989910) (lf 122606218076303) (lf 122606218076303)) (lf 5436448785) (lf 3547567) (lf 1319041)) (node (node (lf 105015105872015) (lf 8187953202) (lf 105015105872015) (lf 105015105872015)) (lf 8389369885) (lf 3408255) (lf 1157554859760517188))) (node (node (node (lf 2617368583) (lf 891787500392595464) (lf 2617368583) (lf 2617368583)) (lf 8389107757) (lf 17114800343) (lf 9371783745845017919518)) (node (node (lf 47832446984199) (lf 111063828348996) (lf 47832446984199) (lf 47832446984199)) (lf 110514274869385) (lf 3490073) (lf 9372026952319524274228)) (node (node (lf 1315079681179164676) (lf 882790197547794458) (lf 1315079681179164676) (lf 1315079681179164676)) (lf 48933972369477) (lf 3162451) (lf 17248239642)) (node (node (lf 11879702697) (lf 108859839332422) (lf 11879702697) (lf 11879702697)) (lf 778333) (lf 6862900447727854010392) (lf 141300801110090))) (node (node (node (lf 756688309946753156) (lf 111060204470286) (lf 756688309946753156) (lf 756688309946753156)) (lf 12819226783) (lf 68727732084845) (lf 7527055302971760164908)) (node (node (lf 7969822190145161576584) (lf 950354) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 119860459298954) (lf 3309861) (lf 9371873833230728282170)) (node (node (lf 12215238823) (lf 90168141168676) (lf 12215238823) (lf 12215238823)) (lf 14967038103) (lf 3539297) (lf 141296774529038)) (node (lf 64324987412517) (lf 1712289) (lf 9150296715071022415900) (lf 8658042996))) (node (node (node (lf 25840603766799) (lf 10335174682) (lf 25840603766799) (lf 25840603766799)) (lf 2105521) (lf 1056881) (lf 9372026947921477763116)) (node (node (lf 1286173) (lf 78072707956750) (lf 1286173) (lf 1286173)) (lf 1695823) (lf 3277107) (lf 9298239989218691383372)) (node (node (lf 1417261) (lf 891803993872318502) (lf 1417261) (lf 1417261)) (lf 50033349713947) (lf 3473785) (lf 1157532867514368038)) (node (lf 3825639449) (lf 1941613) (lf 8043618171436002656284) (lf 7231763262812585050120)))) (node (node (node (node (lf 4630585349) (lf 738665113464373256) (lf 4630585349) (lf 4630585349)) (lf 104466222637210) (lf 1974385) (lf 6862999530218191224862)) (node (node (lf 12147990681) (lf 11140972582) (lf 12147990681) (lf 12147990681)) (lf 5839052807) (lf 3326217) (lf 9150566940944269787182)) (node (node (lf 1318945) (lf 738675004639838234) (lf 1318945) (lf 1318945)) (lf 14027448525) (lf 3293509) (lf 1157532865501102088)) (node (node (lf 104465417232526) (lf 891820486546735172) (lf 104465417232526) (lf 104465417232526)) (lf 6376087639) (lf 6862891436130552741904) (lf 141300398506052))) (node (node (node (lf 1122313) (lf 909801898902110216) (lf 1122313) (lf 1122313)) (lf 1564735) (lf 139654621479094) (lf 8043708244528061857822)) (node (node (lf 118209782161559) (lf 13154336836) (lf 118209782161559) (lf 118209782161559)) (lf 14027399365) (lf 3293467) (lf 9371846809433940754486)) (node (node (lf 94569275629700) (lf 891797396399898650) (lf 94569275629700) (lf 94569275629700)) (lf 14564368581) (lf 3293523) (lf 13154656324)) (node (node (lf 16174686381) (lf 111058459934794) (lf 16174686381) (lf 16174686381)) (lf 1056849) (lf 9372026936926361485336) (lf 17247928402))) (node (node (node (lf 900812294652559497) (lf 9530458126) (lf 900812294652559497) (lf 900812294652559497)) (lf 516145) (lf 114852675792886373586534460) (lf 9371729710346070769708)) (node (node (lf 50031738724379) (lf 999540) (lf 50031738724379) (lf 50031738724379)) (lf 59928820162635) (lf 3424553) (lf 9298140900131284402234)) (node (node (lf 10920724719606218129416) (lf 7453376408669798318116) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 5973401625) (lf 3408241) (lf 141297311498262)) (node (lf 31339772796951) (lf 581671) (lf 8043537106642709839900) (lf 84671522357256))) (node (node (node (lf 96216999387275) (lf 10335666202) (lf 96216999387275) (lf 96216999387275)) (lf 46734412161093) (lf 2105585) (lf 8855256906177794457646)) (node (node (lf 14832345243) (lf 909805197436993550) (lf 14832345243) (lf 14832345243)) (lf 61028197523471) (lf 3424565) (lf 9372081008709192351820)) (node (node (lf 103365905588388) (lf 909818392381833254) (lf 103365905588388) (lf 103365905588388)) (lf 122060556427466) (lf 3219847) (lf 141298385141798)) (node (lf 8120639513) (lf 68726792233005) (lf 9371783744745506291740) (lf 639585922064695304)))) (node (node (node (node (lf 13221568645) (lf 747672313121783816) (lf 13221568645) (lf 13221568645)) (lf 4094124085) (lf 13577380161132188794928) (lf 7379535385880762466334)) (node (node (lf 116560313417880) (lf 13288128562) (lf 116560313417880) (lf 116560313417880)) (lf 14362935495) (lf 3440913) (lf 9298239972726016966702)) (node (node (lf 270353) (lf 738675008666370074) (lf 270353) (lf 270353)) (lf 14027432081) (lf 3490121) (lf 141296371646472)) (node (node (lf 3288719377) (lf 107759925051460) (lf 3288719377) (lf 3288719377)) (lf 6376054815) (lf 7527046280379342618640) (lf 108862456627270))) (node (node (node (lf 40133852274697) (lf 74774576218120) (lf 40133852274697) (lf 40133852274697)) (lf 8523341883) (lf 13872528070710125068344) (lf 9298140884738121613342)) (node (node (lf 117659959279767) (lf 13288456262) (lf 117659959279767) (lf 117659959279767)) (lf 1486230763086635018) (lf 3473693) (lf 9372026953419035902006)) (node (node (lf 3691323431) (lf 84670583291930) (lf 3691323431) (lf 3691323431)) (lf 48934106587207) (lf 3178841) (lf 2105454)) (node (node (lf 32439284441139) (lf 8188182610) (lf 32439284441139) (lf 32439284441139)) (lf 2105567) (lf 6420178592157042720796) (lf 141303082860652))) (node (node (node (lf 5033287691) (lf 107762206408726) (lf 5033287691) (lf 5033287691)) (lf 1564861) (lf 69827243663423) (lf 8043699245025388494892)) (node (node (lf 10404369013426501156891) (lf 693632415322816526) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 12249124504285802504260) (lf 3260715) (lf 9298276008120105762874)) (node (node (lf 11879653543) (lf 909817290185850916) (lf 11879653543) (lf 11879653543)) (lf 8120901657) (lf 3506545) (lf 141297579606042)) (node (lf 12416639143) (lf 16174882985) (lf 6862972507520915324956) (lf 107761266884616))) (node (node (node (lf 927828394321764490) (lf 11006263332) (lf 927828394321764490) (lf 927828394321764490)) (lf 1459212463588810756) (lf 3252619) (lf 9297996778346138517550)) (node (node (lf 34636696870935) (lf 7305604289999667413014) (lf 34636696870935) (lf 34636696870935)) (lf 113813078204559) (lf 3391803) (lf 9372081013107238862932)) (node (node (lf 1433647) (lf 909834881834975282) (lf 1433647) (lf 1433647)) (lf 120960977551514) (lf 3375485) (lf 141300532297778)) (node (lf 12416622761) (lf 139104127393965) (lf 8855419025868775440412) (lf 6051225685288554807304)))) (node (node (node (node (lf 1543577607) (lf 7453367386077380771848) (lf 1543577607) (lf 1543577607)) (lf 4094074925) (lf 66528305913909) (lf 8043618172535514284062)) (node (node (lf 47830836387863) (lf 901170) (lf 47830836387863) (lf 47830836387863)) (lf 12101460473106039095304) (lf 3211543) (lf 8043618184630142189620)) (node (node (lf 1319057) (lf 891797393312727066) (lf 1319057) (lf 1319057)) (lf 185823237144659) (lf 3293515) (lf 88519813840904)) (node (node (lf 3288670225) (lf 909835984567877702) (lf 3288670225) (lf 3288670225)) (lf 14967038159) (lf 9372080975723843518480) (lf 141300532723782))) (node (node (node (lf 92919001391241) (lf 91268994875406) (lf 92919001391241) (lf 92919001391241)) (lf 8523341855) (lf 69827243499579) (lf 9371765736944066543656)) (node (node (lf 84628054252200188107210760) (lf 13556891722) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 113813212455051) (lf 3522847) (lf 8043699252721969889338)) (node (node (lf 10846928735012546469894) (lf 747687706284572708) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 12617996333166656798742) (lf 3440993) (lf 1157516373229092878)) (node (lf 168229171806259) (lf 2105565) (lf 7600770212876601507868) (lf 8188182561))) (node (node (node (lf 10403045515) (lf 10067230742) (lf 10403045515) (lf 10403045515)) (lf 1548449) (lf 2105473) (lf 9298086849239174463532)) (node (node (lf 981871590655615114) (lf 747675608972312590) (lf 981871590655615114) (lf 981871590655615114)) (lf 8707854109071898132676) (lf 3457327) (lf 9298086866831360507980)) (node (node (lf 6789194545579406164104) (lf 909818389160411174) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1794139) (lf 3252619) (lf 1157536165915082788)) (node (lf 855785096552431766) (lf 16107765928) (lf 9371765730346996776988) (lf 9127706632))) (node (node (node (lf 44531361898505) (lf 11006525476) (lf 44531361898505) (lf 44531361898505)) (lf 116561924391109) (lf 3326211) (lf 9371864819434403758126)) (node (node (lf 52231030431771) (lf 7305649325995941199894) (lf 52231030431771) (lf 52231030431771)) (lf 8191291231262545068174) (lf 3440961) (lf 9372026973210245202010)) (node (node (lf 7449468943) (lf 108859839004722) (lf 7449468943) (lf 7449468943)) (lf 6241869853) (lf 3506557) (lf 17247928370)) (node (lf 34638576115739) (lf 8523751535) (lf 9372026939125384740892) (lf 693629117593239560))))) (node (node (node (node (node (lf 1130628) (lf 7453223270889304653832) (lf 1130628) (lf 1130628)) (lf 8254873627) (lf 8523735119) (lf 8043555122140730982430)) (node (node (lf 7674638256168252850312) (lf 108862791794726) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 5839069255) (lf 3514795) (lf 9371900848231422787630)) (node (node (lf 8191210140627843104918) (lf 909809593604456470) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 7583965257) (lf 3178821) (lf 10805583994)) (node (node (lf 855780697969049742) (lf 7785529394) (lf 855780697969049742) (lf 855780697969049742)) (lf 14832853205) (lf 3506559) (lf 141300398407748))) (node (node (node (lf 4764852231) (lf 891787500795248648) (lf 4764852231) (lf 4764852231)) (lf 8389107741) (lf 17114800311) (lf 8043681222930297585694)) (node (node (lf 10256777044239291965446) (lf 13154009156) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 14027399367) (lf 3522841) (lf 9372080995515052818484)) (node (node (lf 99517413531813) (lf 7453376403172240179226) (lf 99517413531813) (lf 99517413531813)) (lf 51132995625029) (lf 3195219) (lf 11007172644)) (node (node (lf 11879702673) (lf 108859839381574) (lf 11879702673) (lf 11879702673)) (lf 778329) (lf 8043492068447412797464) (lf 141300801159242))) (node (node (node (lf 900803498022609028) (lf 9530130446) (lf 900803498022609028) (lf 900803498022609028)) (lf 17114325167) (lf 68727329366077) (lf 7600842279266732589100)) (node (node (lf 1269787) (lf 999506) (lf 1269787) (lf 1269787)) (lf 119860593516682) (lf 3326245) (lf 9371900854828492554298)) (node (node (lf 1384489) (lf 7305793448880598712356) (lf 1384489) (lf 1384489)) (lf 14430036119) (lf 3424615) (lf 141296774578190)) (node (lf 11363716799950966136868) (lf 9445732885817342951584) (lf 9297870667660967264284) (lf 17247977588))) (node (node (node (lf 43432789811215) (lf 107762474844186) (lf 43432789811215) (lf 43432789811215)) (lf 2105505) (lf 2105599) (lf 9372080991117006307372)) (node (node (lf 10478164998020239958042) (lf 7453367389375915655182) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 61028197556295) (lf 3309875) (lf 9372026965513663807564)) (node (node (lf 3288703013) (lf 909818389697478694) (lf 3288703013) (lf 3288703013)) (lf 67626072694811) (lf 3506553) (lf 1157533967026012198)) (node (lf 8120639541) (lf 68727060930637) (lf 8855274910680699322396) (lf 639585919380340744)))) (node (node (node (node (lf 4630814725) (lf 738665113867026440) (lf 4630814725) (lf 4630814725)) (lf 104466222637210) (lf 62129856946257) (lf 8043591150937750011934)) (node (node (lf 14295474329) (lf 11141021734) (lf 14295474329) (lf 14295474329)) (lf 12027664488512367419398) (lf 3244303) (lf 9298140893534214635566)) (node (node (lf 270367) (lf 7305649328194964455450) (lf 270367) (lf 270367)) (lf 14027448521) (lf 3342661) (lf 1157533965012746248)) (node (node (lf 855780697969049742) (lf 909834884250943556) (lf 855780697969049742) (lf 855780697969049742)) (lf 8523604059) (lf 8043483056850111528976) (lf 1157536168196784198))) (node (node (node (lf 13745036271623) (lf 74774173335560) (lf 13745036271623) (lf 13745036271623)) (lf 4228341815) (lf 2039929) (lf 8043744273325080887326)) (node (node (lf 100066162573463) (lf 111063962566726) (lf 100066162573463) (lf 100066162573463)) (lf 13490495625) (lf 3326235) (lf 9371864823832450269238)) (node (node (lf 98967322140804) (lf 891797396802551834) (lf 98967322140804) (lf 98967322140804)) (lf 14832804037) (lf 3342675) (lf 17248583748)) (node (node (lf 11879653521) (lf 111058862587978) (lf 11879653521) (lf 11879653521)) (lf 106390194915959185433296928) (lf 9372080980121890029592) (lf 141303082762348))) (node (node (node (lf 1138699) (lf 90170020102166) (lf 1138699) (lf 1138699)) (lf 499761) (lf 140754468700348) (lf 9371765739143089799212)) (node (node (lf 32437673615371) (lf 6051207674188580175886) (lf 32437673615371) (lf 32437673615371)) (lf 51132458688581) (lf 3506473) (lf 9371927876426256826426)) (node (node (lf 92919941079177) (lf 891802893555384356) (lf 92919941079177) (lf 92919941079177)) (lf 8120901717) (lf 3441009) (lf 141297579343898)) (node (lf 30239992635415) (lf 196819963920422) (lf 6862963500321660567580) (lf 90169080578056))) (node (node (node (lf 113809185431691) (lf 10335715354) (lf 113809185431691) (lf 113809185431691)) (lf 42336097181701) (lf 3162371) (lf 7600896323561772761134)) (node (node (lf 990895282853224602) (lf 78072708218894) (lf 990895282853224602) (lf 990895282853224602)) (lf 61029271330831) (lf 3359031) (lf 9298239990318203011150)) (node (node (lf 1062952877965025444) (lf 91267250634790) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 999920078253801626) (lf 3244411) (lf 141298385190950)) (node (lf 12416639157) (lf 139104396091597) (lf 8043681221830785957916) (lf 5682272789415183171592)))) (node (node (node (node (lf 1351813) (lf 882780298319118344) (lf 1351813) (lf 1351813)) (lf 4094124077) (lf 1153054011597390000) (lf 7527109338470707314718)) (node (node (lf 116560313417860) (lf 13556596786) (lf 116560313417860) (lf 116560313417860)) (lf 14362984647) (lf 3457297) (lf 9372062977818008420398)) (node (node (lf 1319071) (lf 738675009069023258) (lf 1319071) (lf 1319071)) (lf 14027399313) (lf 3162443) (lf 88519813742600)) (node (node (lf 7583703087) (lf 107760327704644) (lf 7583703087) (lf 7583703087)) (lf 8523603999) (lf 9371765723749927010320) (lf 141300532674630))) (node (node (node (lf 79791760605864921497911300) (lf 74774978871304) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4228309023) (lf 69827377979483) (lf 9371927861033094037534)) (node (node (lf 1253401) (lf 13288505414) (lf 1253401) (lf 1253401)) (lf 1486237360156401674) (lf 3490077) (lf 9372062982216054931510)) (node (node (lf 3691372583) (lf 84670180868122) (lf 3691372583) (lf 3691372583)) (lf 48934106587159) (lf 3318163) (lf 2105460)) (node (node (lf 1378133375436881971) (lf 8188231762) (lf 1378133375436881971) (lf 1378133375436881971)) (lf 1826977) (lf 6862900449926877265948) (lf 7785529377))) (node (node (node (lf 221195) (lf 108861718052886) (lf 221195) (lf 221195)) (lf 1564849) (lf 14093889002893577273406) (lf 8855355984270085161004)) (node (node (lf 10404369013426366930954) (lf 7231862345302922264590) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 130306155323595) (lf 3309867) (lf 9372062984415078187066)) (node (node (lf 12416524455) (lf 909817292064899108) (lf 12416524455) (lf 12416524455)) (lf 103972048106303450790821912) (lf 3539313) (lf 1157554856941944858)) (node (lf 105015642742935) (lf 16711753897) (lf 8043564128240474112028) (lf 108860778528776))) (node (node (node (lf 927837190414786698) (lf 107763145932836) (lf 927837190414786698) (lf 927837190414786698)) (lf 1459212463857246212) (lf 3260675) (lf 9371783754641110941742)) (node (node (lf 52228882915351) (lf 693636814174634006) (lf 52228882915351) (lf 52228882915351)) (lf 122609439694991) (lf 3350935) (lf 9372026971011221946454)) (node (node (lf 3154436111) (lf 107757643006002) (lf 3154436111) (lf 3154436111)) (lf 122060489179290) (lf 3391869) (lf 141300800766002)) (node (lf 12416524441) (lf 138554573168844) (lf 9150566931048665137180) (lf 7305604282303086018568)))) (node (node (node (node (lf 2617319431) (lf 882780301137838088) (lf 2617319431) (lf 2617319431)) (lf 4094074909) (lf 68727329169461) (lf 8855274911780210950174)) (node (node (lf 30238650327047) (lf 950322) (lf 30238650327047) (lf 30238650327047)) (lf 12101460473106039078920) (lf 3375385) (lf 9371783757939645825076)) (node (node (lf 1351717) (lf 84667898675226) (lf 1351717) (lf 1351717)) (lf 185823505580115) (lf 3342667) (lf 17248141326)) (node (node (lf 7583703081) (lf 108859033796678) (lf 7583703081) (lf 7583703081)) (lf 14967038111) (lf 5829873772398985314328) (lf 141300800831562))) (node (node (node (lf 110511187435657) (lf 9529868302) (lf 110511187435657) (lf 110511187435657)) (lf 12819325111) (lf 1702429936701104186) (lf 8043618178033072422952)) (node (node (lf 10330573028833030774792) (lf 13556940874) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 119860593524939) (lf 3178789) (lf 8043708259921224646714)) (node (node (lf 100617059377319) (lf 891802890870865956) (lf 100617059377319) (lf 100617059377319)) (lf 14564384967) (lf 3473761) (lf 1157532865903755278)) (node (lf 1482805) (lf 1810593) (lf 7895918118056491204636) (lf 8658042990))) (node (node (node (lf 13624270987) (lf 10067279894) (lf 13624270987) (lf 13624270987)) (lf 2105533) (lf 1056895) (lf 9371873825534146887724)) (node (node (lf 981886983952629915) (lf 747675610851360782) (lf 981886983952629915) (lf 981886983952629915)) (lf 990906280989769924) (lf 3162419) (lf 9298122895628379537484)) (node (node (lf 163830319906826) (lf 7453367402570055188518) (lf 163830319906826) (lf 163830319906826)) (lf 51133398278171) (lf 3408249) (lf 141298250924068)) (node (lf 3825655861) (lf 16644636840) (lf 7379535384781250838556) (lf 9127755784))) (node (node (node (lf 10035389090458612408334) (lf 11006754852) (lf 10035389090458612408334) (lf 10035389090458612408334)) (lf 112163609419908) (lf 3350935) (lf 8855364992568851546158)) (node (node (lf 86441664369572614550798350) (lf 7453223278585886048278) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 999913480378728590) (lf 3473729) (lf 9372063014101892137072)) (node (node (lf 61026049777679) (lf 111056177938482) (lf 61026049777679) (lf 61026049777679)) (lf 8389369941) (lf 3539325) (lf 17247977522)) (node (lf 4228341787) (lf 7584210991) (lf 9372080982320913285148) (lf 6125057697579801018376))))))
set_option maxRecDepth 524288 in
private def p15741 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x12e42348701044e044422e8721015602b431c808d046e094c080819d00f6190402187088d5f119c236846b0dfe079c23487010836157c22e84348d5b079c088835501750fb608983ec8d43158c25144fd89fa094a34dc113017e020c33ec4a30ac61252333c6f301261a92332c46908ce11b4380846b0dfe106420d86f301221a92279c56903a2122427944ef8b0613ba32cc5430949193e02f80068b53089c074459788da11ac1ec4551875e125e25185630a791216242849687db02fc1f180e887d711b4234846707da0fac380454f86ce28521f5c3eb0ccd0fb6236846707ce0fb433242b188da11ac1e183c105620f6224dc2af04fd0cae236846b02b20f6a183c48909350a7e132832b08ce0c1c23486ed08da1b9c12f8173053d14c61e1826704ca0104044432b9436119c19586a1060e11a4376846d0dce049c14fc29f0cb1144e236846b02a20f6a195c46708d21bb423586eb083611b423583db02a21dbc1e587ba860f0cac234846d07f611ac183812707b50cae195846908ce11ac37586ed0d42106c183812f02a21eec233826504b606243b781790cf90c1e234846d060e0fea275c2731432048a1f1c4b10af212821b7c4850aa10cae234846d07f6005c183c26504be05b214fc3e90e65066e2a98512811b11b4235846908ce117435c86b50d6e0cac356830706a20dbc2d4811303da0234327819b07d210542a78483094613ac05f408d88ce11ac35b832b011a11a435c826504be0a7c20d869b02de11b4235812707c50a7e233846b0d6e0dbc2d481ed08da1ad419586ad06a20c1c04684690d7211741e183bd0f6210d41f385650d5e121428984eb0a620a7a275c46706de16a419586ad005a00d450e859686df0dbc233846b0d6e0cac3568351011a11a435c845d04ca097c3c286b101221a6c11081e7086a157c0b98481023e13aa358c36f08ce11ac35b84690d621ae23c2c36f08ce11b435a846b0d6e023423486b90c9e0fa43d886b18836024434d436f86560dbc00c828086df11a423386b90d6211b435a832b0d5a02341e183bd06de0f9c1368784944b0064141432b88ce0cac51286ae8a6309ac171432b8656023429887b08c7b00341394531811a119c23586b708d21ae41e183bd08321ac41a7c27905c50cae04683c3077a0b8c23384690d7218f423586b708ba09ac13c86b108320d3c1bf84350abe1204298832a944b119c23686b508d21ae41f3808d0e651ace03080068c7b119c23686b508d21ae41f4864f011a11ac35b826504be07ac0f3863d0d36177609381728aef0abc1714561869e10d21b7c2e30d5d0236233846b0d6e11b423483c1077a0fdc046834f06a21ac4356827906610236236846907ee0f94233846b0d6e1ae422e83c1077a0ed4046841908361ac434d83310122024c16c85a90bba044c1c282270ac21204258857701ce112c063836f0d660d9c511c3690f3d1586233846b0d6e07b422e854d8abe10ca046c3e508ce11ac35b846d0d6a11a435c845d0786099c132808d0bba0e141138a21089a09440f581ed0aee18f42d484810a9a1054183830b0d5a165c0218088811b11b41f2846708d61adc35a845d144610d42af85610ace120424184870aee153c252808d0b52044c05f802d143a165c047c1a106161052046c46908ce1ae422e808f011a1ac434d837f04421132511c1ed03ce16a4046869a9443089c1c28435089a157c50fc5790aed28761e1826704ca022250dc46b08da0f6a50cc4c50a1b14dc28644a78912129a01dc03b000d1f1e3e382030ef9285e02a82b4942b080c4eb4a1380ba038a508c3210a57000c295854908ed283e08180dc941b017400345d386c60c7a112c2250436085c2e942258b9e08942f544db89b603a229cc3af0a72115a505c3af08b214e62c0853889d713ac0e34a09827e063a396c72d0e5e09a2503c27907160b7a502c4fb04a5150610181bc8a4712242a241dd827e077226dc3af096215e429d42d5890e15041d7416b844a0e041f6816b05aa136c2a185229407094c22c84f90b03160c2c0449d8ada1272393c31f0abb036429484a98aba12a20d4c1a90456049c394872704d128060d4822b024e05b23b0c7610ec609a24ffc11b13f20f0413445198642146424e49fd895627ee2a484d493f3046c06249f7856e27d6269852893e70f2c44e49f1844e27c222cc45f08b127c6230838504a603a427d89ef8af212c24f6c2530aa2154c27f49eb8a5215be2ae856e93d311b423484670de2100c377464b88d2192c33d49e784ca096c0c449e58786099c132808488e711cc00149cb80b60ae44e5816289b3014c0bb816288ff11fc26c447b89ae11e6001847b08f1278e15c89cb1385149e00b80068a3315b429344d38aba146223ac4d3024611d426044c788fe131a4f0c4bf09a1277e283852493bb0ca418f49db883610644eac1bb13aa0c7a296c5370a5927662a4852a93af0c840de89d58a5a14dc27344bf8ad612fa4e9c1c5037527462a484e4939f0adc0018519139b157423949c9801e048a325c46d08d2272432545178a2e09ca4e5c4d70a3b14dc28e45178a2e141e2b58506939311b423483eb07da1a52325c64b07ce19224e3c125138b000c25f856b08dd270e02b81629383157426949bf879a1e4a4dec3eb07da1bea264c56d099126ee02b817902c5) (q (ReplayFast.packedGroup 6 0x6f2252c3c90ed911de23b8002894700fc23684690d8210e437744918a6e124224fc08b015d126e23484670cde1a0c340866b0872104e20987708933106434344978a9215c2107c25f04b6083a247c497091e1e4a24bc2eb05da1e3a247c2e90f4512362468a230ea912361b383630ea512261b386ce890f11b4234803f0df610e4364441d80b20da415c44138efe073c3a6440580b6278a1fdc44313d60c821cac10301690e260cf846d08ce1b0420186c4867b19cc21c869485c3040c03c4267887a10ec01e41eb8f5e0b9c3c841ab8c92100432341a98ca210e4331419f8816101401f41718dc61b841f48654821703cc011806b0006273424740ef83560212074c31307120f1a062c465082502ae113844a813b005424d408d822a0e0c074406983da0d541d78497017500f604e8011077a0f0c034808d05be193c01e408d84ca097c0558171011902ae234809d08da099412f83fb02da056c50d409d84ca097c04e808d02e2119c23483c304ca099c044859d022a00f4031803f08ba031204ec3c304ca099c0448069007a11a423683bd04be096c16f82e300be027417a80770312144c055409d856201a62338469077a00f400c800700ba097c13380ef0bfe0f0c132846b08da017c03480890b3a00fc088806308ba0274062c3e5011e15542a18499089902761e183bd04ca097c0b882e1011901a615783d8807b00f42cb82a300d20f041de826104be0cc40e4846708d21a9c23587030dea107439b40698b2e01a405b81eb007a11ac23682990a260a8c1ed8147013a1d1c39e873f003e003401c848d09ee143c13a83290e850276236846b007a0f6c151829900d202dc0f5811f0036051c234846708d61c0c130825b0e5e1cdc0068039091a13dc287827304ea0b2420e808d03521a9a034c46908ce07ac1e1826504ce067c043859d0b5e00cc321815108ce11a41e1826504ce067c043859d022a01a404c846b0e060d540f680bb0946158c24a84a50a86155401f830b0342117412d8413089a063c34c817f0e5501a60f5846708d20f0c1328267033e021c2ce8115007a0a141e083b504c2096c062810b0b5e18ec01a80330db6190c04e82910de201a4033873b0136282435c409d88d2119c235870306aa07b437c809d072a02ec24f85830a660cf20f5c19f007a07ac1f0c2a30b2d07ae386871b08d2119c1e083bd0e2a0cc419486f4833f00f41558596807b099412d846708d20f0c133803d010e16741da8301031a01a201ec03d033e0f84233846913ca167408a802d03d6150c24c808283d7119c23489e50b3a00f40cf802d08d61c0c26784870266056432181eb02950f862348467007e099c1e18265061602142ce419f807e11a4233819f0342190c020859c807b119c23484890b5e11ac23683e102b200f42ce848787860ed4132825b090d122605b801113ca011a243c301031e01a6234846700d1120e2aa84818a861262226c1a1061601fa21ac3850b5210d422642a5802a0a9413f44358afa0fae2a184b680fb01f42fd85ed01a2172203ec07d0c4a032c36740ad815a081c100877e86a3122425e40ad8eb2080c3a740698d321bc4034871e811b11b4234808d053d02464f6841480fb0334064863680f7081c0b0403f8e6e119c236803f0bfa11a4380846b0dfe106420d8666807f11a4233846d0e0211ac37f83c304ce0994130825f04b600fc04c807b011227fc2cd85ad00fa0a7c38480330c821cdc20d86a5140202361fd83eb0e6501f6233846b08da1bfc132825b04be098401f809900f627fc2d681ed06aa0f0c13380890b3602342348701044e0e1404884190de6120450386d9006a01f2048c3c3011a0ef417083e508ce11ac23686ff04ca096c12f8261007e026403d89ff0b5a07b41aa84690e021174510407b88ce11b401684350de601ec2d684690e020e14113848108d61bfc1aa835080fb0444056407b89020234234846708da1c041138385022211ac37f845d07860ef4132825f0cca024435280e7096612dc241848709da15f403d844d023e0f940b9807c8903023401f809908da119c1de83b504ce096c06381070c72032c1b986fc886b119c235846d0dfe11a438084190e6d0d4608881ed015b02fc1f180e6811b02b404681e780c2071e0088006815b11b4233808d018e11ac37f826504b6097c130803f013227fc2d681ed06aa11a43808227070a044422e80e7096212042a640ab82da0fe2054c019000d023601f809908da119c1da826704b6041c31c808d0dfa032c392408d876a0ef41b8407d85c20fac14f407b8836079c0e3403f807e1204233846d096211a43808227070a010e08880e8807f119c236811108d61bfc250803f0b5a0d540f680ba807f00fc332874a807f119c235846d0786099c13280430b36022401e803f07c1010e233846b08da1bfc02186f7069614ec25c84690e020e14088845d00f6092c0f1808d0152030431c8395075e040403e870880f7157c233846d08d61bfc02186f70696117433284348087119c23680430d4a157c23586ff08ba02b404681e30cca02442b086f2808712e4250846908ce11b4380811108d61bfc1e1826704ca106c35685ad0d5e0e9c1a586f70e9602ac0568639011a08dc0808063010a166c233846d08d61bfc35783510db20d2c37b83a709421ab42d681e709f6) (ReplayFast.packedGroup 6 0xcac235846d07b6051c0af84c107921c3c3ad81690ab1057e02d825f04ca05b40b789c109a60af415c82cd02d6099c338865f02bd05ae0b181610326140c0b4816a8663073c0dc42b5856a0f9c33f41c98d2e1ae40b687a108d20f041de826104be144c1f0875d0f021e7c19887770f4e1e940e48445038a0ca435142e180ba0b8235cc6b90ed11b1636680c90bf11ae61e587a28d63080c25e466b82da19ac3da417188da11a40b8469384ca098412f825b0e5a0b4434946978d621e8a34ac2bd0a3a1312349c16d0e651a3e1b2831e8d1b016415c4273801e09ca345c75d05ce1d6a344c32904e91a164e881b88c4b05b43d742df807a11b423482df0d01124601f83e7007901ae248806a871310dc312419f8712067a339c3c90f21151602c85448ce305b4132826104be096c3da81690ec119be39981690e5119b62c084568b2f004c2cb466b8f4e0b443c6435186a20eba334c333064117260078276885710ac3e04597829e04b2298c2990b2d13ae00784ea8a2f277c18e42b580b60ad224dc00f0a2d0ad62e482b487f311ec0b1416d88da11a41fc816d04ca097c12d86d90311126617a818c891b014423c442b8796144c3b844138a3a0ada19ec46d08d20cf21ffc469090e100c338840308250fde1b1832085bf100434a42bd80b60ad20b6c73502da09ee20483ff007d05b635c83e10d7209ec0a2816d08da11a41fb82bd0f1211a41e083bd08561e0c198878d0ee60a5c24682bb0d1a10dc344831b0d090af613d814102da11b423483f908d6119c01e86970f12106c500866884f705b4235846707820ef413d803d0d2e0af41f086b8857b1e24198849884f705b439a86b9057a10ac14b829505be09ec1e58764891b1e0c1de83b50f020db41b1868c84f711a423683f707860ef41da825f04b60b6413d82ff06da2834106848d0ce2104e21c868e85bf0f2c3b842bd8d720af41a3846b08ce10b215ec16d0e6a11a423683f70d7211ac23383bd076a10b415e849b08260ff434a8693086e0b7c345877305b20db224dc77d0e96073c3b742df886e1b143a481cf0ed50af6236846b0cda1004360866a833f19cc337416d82da14c4234846d07ee0b7c39a83f90d72119c12f825b0416286c5008129057a0a5c2158347028a126c0cf86730f8e101c01e841b0cd119ce23684670ce619da0b6c25f08d211b41fc826502d914c635c82df08d211b450d853107f2099412f86910db3144c0b646918d6a1cd2298c05f05ea01dc298829285bf09ac236846907ee0f0c1de82de8ce7100433942bd857a001a346c46b08d2119c348868d0d1e1b1621c89da8d830a441ec46b98e6a0f2439846b785d60b9c3a046b582fa05e439e46b187921e3a0d5c46d08ce06aa326c14f0281067e0cf846d08d6119c34984010d2d06ae32f81ab0c99197e0cf846d08ce196c201865e8d5f155420a410980e604220c5c18b031a06940a14109848a042203cc07900ea1ab60d380888d4f05d42a946a58396050a34cc47b02c11a1e0ba81cb09791a0e11581a304d106b60d684168ccf056c15583dc8ccb0c7414c8333052919260a881408b93172428f44b189620512323c201097916a615785a88c87003400e84728c8306f431ec9d108ed18ee4e281228c73002c09f8474854f0a9c149453d8a7a0ad22ffc00d0f9d15ae2b582728bfb055c0e981428bf70ae44fa831e82ab05540a045ed80362342248c49109ad172623f815e85430a8414945af85460a4a2d6c1490ab116a600a82808b3b002c2a1459b893a029a2c1c2a3052915e60fc80da8ae30304008804a8adb07140dc456b8a0e000a2b1c17702bd158600d84788abf11e427381b88a0b108428284de8ab70b4431e45598016048a2a9c1cb0289153615c85498666151e17282968a8b0d94149829505ca0ccc15c89f50a29150e00e847888eb05140a18175028e11d229fc05b06ca1454100852913ae27040e5816302ea051229ec29905ca0a4a23ac47502bd14ce02d85328a77051c0ba81408a6f080429ac1bb02c206fc0b281308a670d9410082b9037a13a428f451586ca0c8226dc36f0a01044e08884da80d3044c0344435822210d20f8c11113e102ae23080aa83bb07c40ee443388c610ca073c11101cd115e22f84568863118c2184083822a020a03fc11500fd10562328414817f044c05f40bb822602ea05cc113017102f608980bc88931184224444b88c2112a208c465082113de2a185148977150c25d447d89ee11f2274c4f709d112be27b84ae895b14dc25645218aa6148226ec55309b90f3e2b183ce89eb15e427a45238a92156a255c5490955122e2b6848a86af15ac1ab45058ad615621e7c547079d0ebe2a283ae8a0314fc1d744ff8a7a0eba1abc53506ad094e280825288df13fc129400388de000a23ec47d000511c6238800281ff043c07f4081822a0202080c10f020103be08e80ee889b0454226408f88ca023a281c19f13d1022608e8088810f04740434085823a0212083c117020d105e23684168213045c084445b88ce116a228c46908a1113e234844e899b158c26644fb837a12e40b044f984a60ebc291850289db13e412944e584a6141428144bd837a058c25cc9fb09c90b86081807484af040c509419180ba0b820c5c18b04ae0642085c05102150ac619582b0896f04fc1ed44b18396))) (q (q (ReplayFast.packedGroup 6 0x4742cc845f021a07a40f6863f0d960f4c364830b07ae031435d855506a60b521adc117023201f41df825d08a20d441a583c504c6105c1fe86c886a3045c08c843d08720ad21a5c117023210dc158c2b10c450d26149829705320ccc12f433d80a6158a195c05108f90c5e16c82c485fb015c23e42df852a0c3c14b406b80d6058a16ec27b06ce1572167c4e30a5206ec18f81bf0646025a166c005141d0af618f89eb08810a7e14c829e8577047408b807585ea01d214fc14707bd092635084fc815b092412580ad008507d6113844880e30c4403841ef83ea07bc0a1427b86ce0c82077c2ab0525012e022804b062e03ba0b6c02705d205b4239426983420c2c062426783da0d5405e867d0101099616582cf09fd09861b3831e84bf0c7412dc9df04e9095602f82f5058508ae0eb814484270cec18e4211829e004c324812f0b2e00b60a1824303de00b20f9c1f3028501c60d38071010900fe1498297073200fa107c3630bf507ae009814f025a08ac09741df8742116a0e4c1f7015d05be1b1816e832f05640a0403f86b600fa0b7c2b913ea0c820b6c4d3142d05ae08e811b0026053c022415d8a5e0c720abc05308f904a64ef831e820308bc0ef8a0481cf0e1450f89ef0896081c07340e9868e0a5a056c3e30175024e0ab81d5028500b60168682807f00b4074403d805a0f1a01dc02d04d100de1088255042500b612f825b04161ce401b803d007600b43e38739006e00f401d802d02da1114101877a807705b415e87ae805b00dc01e803f02da119c132825f04b600b43d883e90ca605bc28981890ede05e433b402d88d6119c01b86d7007a072439c816d005a111420c841b053e1b1c34f8061012603841ae89d50ef500de39c816d08da11a412f825b04161cd401b877b0406065c0b680370e721dec10181c90f621cd412f825b041611b4235843713b60ff436840378e6a097c12d820b0e7200b413280ad007611141e4827b080e1e5c01b8499094502b61fe8734807700ec080873504be096c1058739040607aa01dc46b005a040405680610e72099c39a825f04b6082c236826504c20f6c1ec82cd0312083c1ff82bb007605740b586b5000e04a432542cd88d611b41ed8467085a040439c82670e6a097c12d820b02da00b41328513027e05bc10783ff057609ec32541018e721cd422a845304be096c105802d08da11ac23482650da6100c20086750d8606240c6813300c60bd40398623096e11a423586d508ce0f041da842d0d560d240f1809903a2040425d84f083931ce40b6825f04b61ea43d587ad04161de410181c8857b11143dd42b58d8a18d2158c0cb0bd50a7e0b687570e72119c1de83b50f520dc4244420f8a060b7a0f5c46d08d60f241fe84070eea1b0425141c9888a00f42368469032f0ff4369415f89d206ea01bc33d007d00b60168037032e057c01b802d08da11ac132826107b60f64155842b02b9057e298803702be1e342898671006e11b423583db0a26051c275876283570e5c11e8538832f0f8433541878be218a406486bc82e316cc30380cd0c09057e1f0802c81ff05d42584037805a07240b6846d07860ef41da83e105ba00dc07f815f053e0db40c387a882bf072401683e10d2503fe01683e103921a4c0af803707860ef40b6802d07c20b741da80ff06da065a07fc15f006e0f0c1de816d005a0f8416e817108aa114c236846b07b20724234845d04ca096c1b08369086e1b943748403081e100433d86dd031e01cc14880630c561b7c08780ff06960d420cbc17108da099412d86e10806062433c418786c60ff4370417189220a7a0afc51307860ef40b6802d07c20b741da826504be057c0b7836d08da11a40b886550cc60f9c330415f806e0f0c1de816d005a0f8416e846d039211a41b1815f053e10dc1fe86e482e305942368469137a05c201bc3c3077a05b401683e105ba11b423583d905320f6c0a381c9076a189401b818705a21d7c3d584eb06c605941b68170830f00b41f08786806f072401683e108da11ac1ec82ab07b6051c14c83c3077a05b416e86250a2611b423584690f761e1c38c876d088a0b44006801f0ab61b943748509091600e401b81ed06aa0c2c0d08433018a0dbc2b2415f82da1ea4168878280830ae41728669052d00b60c3802d02be07241de83b502d6083c1b9804102ea0f340cb419f840e058a0cbc16d08d21e443ce875100b6081c1b486cd02c6121c26b83e7082501061da8187005a05ac10783c300820bec056819e808326fc0af402d84be09940b6816f02be04cc0e4846d08d60f0c1de826100c606ac1ed83d90082057401682af05ba1a4c33786450b2a0a7c32b819708060c2c0628483010106ae0af813313cd0106236846b04ca09841ed83d9008205720c3c15f03920f0c1da82fd035604cc132825b030e05b423684690d220f3433f86810f220fa415a41ab83921adc247874482d70174293415f87860ed417d815f094a1d9a0afc25f04ca05b4289816f065611b423583db0392016c0af81eb02d61a2c17381690e1e18e40d5416b82be05b40e481eb08da11ac195851300b60f6c0a387930e321d7c0108169001618ea0afc46d08d60cac28981c904be09940b6816f07b6051c234815f0e321ebc3af81690016196c32e812307ce1a520afc1c902da19cc158826b0a26) (ReplayFast.packedGroup 6 0x12d40464069870a118410f811d0b32046c2d581170c3a037c06283e5021a0464034830b0356104c04785550aae0dbc24084e503ea078431f81a907ae109c35d807d06a60e5c2804267843e03141f883f50d921af41c18267096a010a133c11d0b320c2c0d080c507ca0edc1e284850a420dbc22682d30822018c175824d85660bfc35f421f823a166408d85ab018a093c111821f044e194434e86cd07e21b241268033140218fa126c11d0b320c2c06283e501061204357409183420c2c0484239823204742c785e501be03140cc81a10ba20fc411842378616136c0474231822e04642fa80c90c6107d601980828357037c0d586ca83cb037c08b8119056906b611a84568357045c08c83728353037c08b81190d52184406585d8829b056c09640fd81fa10ec21c863681fb0e2430e40c5818a037e08b811901be1c8a062c14d023203f406280d1023a045c066858b078e170c18584650236167c0d4825d077e11442e3837b027e01f411a8189069a0d542df84230b890626086853882e7046408b811b0b3e0d341aa85bf084a17120a6c0fd0232045c1db8259071e03e622d807c818b047408b83c504c603e42c880c50616105c30f40c5878a098c20b80fd074203141da8355021a045c08c80f90b6e0df41ed813f00fa0e3c16a8555023a164430f83fd04d1047e25380be818b0f6c08b80f901fa04640a680c5023e0e341c7861b084a01f2062c11701f2046407e83a1069a0d4c30d8615084a01f41e883bd022e187c0a6811d0b22098c12c83d70c0200cc0f48083092a12042668555029603140998403031218220a6c117023a1644093c30b0612187c1e88614823f03f408b811901f216dc1be811d0b220e8408682d5075e15f426784a7023e187c1e983d10c0218540f483e2823f03f408b811901f216dc1be811d0b220e840d4825d078a0efc20681a10356114415880ab07ce0fa430b8171023e1864093860d03ca0f8c1a78614824f09741e283bf04c605cc171812704f20f7208fc117023a164412e8263083e18340b9811f024e180401981e9029906ae08b81190b6e09741df81f508a2188a07cc25d077e114408e811901fa032c2c683c70bce0c2c0d08117027e01f422f80f907220e840d4810d05620dec3d983e907ce173c2f081ab076a07b41aa84f905aa111c2b384308357047408c858d07861c7401a80330bbe0f5c2e5413f876e096422d40f9823a046407e80cb0b1a0e8408b824d047a03e407a8239046e01f42ea85d9078e109c2f383b50616099c019813f0b9503f60d683c504c603f420b86c881fb046c0d685ab03561b2c1ed81190bca04742cc81170c3a043412e83bf080201a60d0835503da089c03480fd01ee094c32c80ba80d3089c1c2830b03420d540f684f901ea01a20d5c3db035a046c2d581190bca04742cc81170c3a06a4086825d077e08c40f481e10c7e1aa41e984270d9201f4185845107ae1b1435d838506a606aa1edc1a90e0d08c60d68413081e08c408d85ab0232179408e8599022e18740d4810d04ba0efc1318253140a13f41d58a1f099a1aec1ed863f0066114436283d1070a02ac0a686c9023e0fa40b9865087b706b4209840f04620f6a209c1170c3a046411e823700fa109c354440f823206b42f281170c3a09741df82270803114436243db823616ac08e8599021a094c1d583d70d750eae32c835307c508c608e8599033a068431f83d30d9106b60d4811d022e043408c835b035a032410c859304620e9c1d5834d06a60d5431786270c660f6c212807d07c20ffc272819d0342180c1ea863087ff045c0f483d70c050f862c4845687b7045c08c822f046a184c125c42700f908c608b81ad019204742c9835b0462180c019819d03d20f1c318830b0d3509260f482488463045c0d680c9023a164c1ad81a9021a046412e83bf07c208c412581e103da184c31983d30c620c2c213807d085218bc1c984570b0e0b542288360846306b4064811707b608c4117860b0c2604fe09f826304b206221edc1ad0192047408b8593078a098c1ff81a107b50ffe0d680c907c2047408b859304320d6c08684fd0d420f8c31383ff07ae18ca1ffc1ad0192045c1ad811d0b2604341f0821909fa1a841f1862707aa18c4272857f04ba0efc22881ad043203240d481170232097413183610c6a02ac224841b07d2183c2ee817087c700d405f43e1822e1194231863107a618ca1edc4170c610f0613c878a835b046412e83bf035a11442fc42498066067412480be835b045c08c85c104660d6c10d83c10bee07b41aa81ac878f0f141318416835b118408c811d0b1e04341e284330ad213940cc81a10ba206b42fa43c186b606a43d98119023a163c08b83c10bea0f9c1f481870ba20f0c38e8035006617bc1eb85cc87870f141df8577023a0974131811b009a056c0b943c1823204742c7811b07a60f442e6804d00661c720d4c3b704b2116c0d443bd823a045c2c881a10c3d0ed608b81190c42032c2f442b1822e046415843a1822e046408d85a1019616921b9c5f7019218ca1b0c0c9070a18d21adc1170232046c2d380c90b4506a61df825d08a2047408b8119078a01f41a8834b0b320d6c1b08199034206a40d686c886c304642f283bf04ba11443668385044e045c30e8397047a117c0868a03022e18741cb811b0b56)) (q (ReplayFast.packedGroup 6 0xd40324067805e037c03180cb023200cc2e5811d0b1a0c24032c3d50bbd00ce06280df005e032c03f811d023216341c8804d074207b41aa8463076e045c086825900ce0c142f083ef056200cc21b80f88067032c08c811d0b1a04341d0839100fe019c18285e107de0ac41f98225006606741f28065089603d42bd86a1017901fe08c837b06f20ac41f785e080cf00cc0ce808d075e0c1c0404065823a04642c683e5021a0ea418285e107e60fbc11282b109ca15fc2254063809a037c01783a103da0d54062811d022e04642c885b706fa018c3008033027e019c182830b0c2e187c1f9817104460fb2031c02f022e04642db837d023a164402680df074207b41aa8463018a0f94086813f00fa0e3c03280630c29019e06f802f022e046403e8067071e16dc1be804d07420d5423180c507ca043412e83bf05aa15f40558069889e0ac2033c25d077e113c1a54063822e04742c8810d07aa018a032c0350612047c1d74063846e187a026c02f01be03141f2811d022e043408c811b009a032c1be80cd0b221694310806307ae0f4c30a81270c3e0d4c232808f0aaa0eac16a81e1071e092c0d44063805e037c02680cb022e033430080df005e0134066811b022e032c2d2811d0b2200cc0ce8621018a0f940938083022e04742c8812702361694019819d03d2125424086a10aaa105430f83d101321852026c02f01be03141f2811d023201a4032807f07421634026806306160c242f383d10bbd018e08e81190b1a172c019819d015a0202026c11d023216342e5803303d2045c2db83e500c603cc03385e3009a179c04785550cb202e2026c3b7023a0f1408d83d1009a0c0438580bb868e0a52056c11d023216342e58033033a07a424a84810d42155420a85e707a2177c04cc353017d01fe01780df023a045c08c811b01a2162c2cf807f0b6207a40ce80330132170c1e8804d0b721c5c1a98309015a133c0a580bb0102125435080be817704cc08b811904c60964031817f031e16d2056c119023a045c2c583090236167c1a983b7078a120427b8081053a018c14282ed060216f204cc1170236046406f802f01a2167c08e858b006603141f2808f0a9615542c0809902e601f421e81ac813319640f480be80cb037c0178069018a0f9403283d7015a047408c83a10b1a179c04c85de815b00bc06f80c507ca047408b8119023603442c5859f0b8616e404cc1a10616023c01a85550902020a03fc02f01be045c08c838f071a01f421285be80d3045c08c83b501a21712032c11900ca0f4c2f44065805e037c08b811901a20f4c2e2402f81be047408c80690bca163c017819d0342173411880bb00d200bc06f81190bca04742c781a1046201940ce85cd032a175c12881170b82046c2d1825906aa01fc05e8099013607742ed407f80d200bc11c81e5023204742c781990ba2031406f85e5034208c41f985f10702093c1f284a1143e01fc225408d81e603ec2a880bc80cb046408e858f033a173408d85a3006a0f542f7403184c609640c6402f815a023408c80690bca037c08b85c1019e08cc08e858f03ca03241d2838106fe061c2f9807f027e01f4032802f010219b4249402f823604642d1811d0b1e00d4018802f0bde15ac1e04065822e046403485c1023a163c131825900c601940c685d681930794064807f876e096408b811901be0794034807f0bc9032608c80690bca086c23081170b8208cc08d85a301be03141f2810d089615d42bf858109ca07840f685db0356109c03e839708ad023608c80690bca045c2e082330236168c08e858f01be03141f2810d075a0ea4182830b030e08c41f983ef03ca0894046844b0afe13940f481ed0b9a02ee1e981aa811b037c1db81170232096403fc43901f101a606f8069011a1c140ff807e811b0edc12c845b023a045c06f80690192164c0d08231018a04640cc817107e618a41f8836103ca08641f280fd015615f41f5808c80ff045c06f8069019208641ad810d023209741df807f074e0d341aa83530c5e06ac313842507fe01f427283e1089e0d4203fc11701be01a4064835b018a0f9408c807f03c207b430981ab084e01f405681e506c20d4405585750b02115c1c984290c5d02b612e83bf089d01fe08e811701be01a4064859304320d6c06283e5021a04642378a0504a60dbc1d580ad049201fc05d84f906c20e0c0c383ef012208c205dc0df00d2032408b86030c4e03141f280bb08220f5411840bb80c6045c06f806901920edc08c83c504b20bbc3168301052218bc1c980f880ff04340348219140a02b408e811701be032403f8592815b047408b80df00d203242c98219018a0f9408c83050616061c11883ef01ce079203fc46f090a01fa034c25d077e01a422786cc80d304742cc80bb0ca2066408d85ab022e187406f838500d206ac1aa81ed03e203d40564069823a166405d8651033201a43648461043e046c2d580df021a104c1e983d10c7e1aec0f483ab04a502ee10f811d0b32046c2d581170c3a037c062826703ca11841c281f504a206740d0863f0d920f4c1f981ab0d7a0d541828043022612cc07b86a1017507d613381e5070a04742cc81170c3a03141f283b7078a01a436483f30d7a0c140fa84850a4201fc169806300ce09320fac11d0b32031413381e500d21b241f986bd043e) (ReplayFast.packedGroup 6 0xfa123c34f063906760ce831d0a5e13a429489c10473005c03f409f840a027a0cec3cb033a25b449d809112d506761e5819d0796090c49e419d863a14bc007819d04720b2412a8091048e259212ac96304aa23821a7c52d03c1097e007825e8447088c4be412d825a1c7401642fd9382274429a428983b206140a2426388be118421f41b187be06c420b42238792262207ec00f040e015c1b385290a5e12a44e0856f05fa035c03d8441051205a423080fd00d1060602b834e81eb0f341e4896e80870d9c296831f064e09ec02b84ad01b2035c07980f5014612f427d819304460604131804286e70034129437192a21e5401642dd814609ea03dc05700f5058602b8367040e09ec16e83fb0a5203d407b84a91382116406b81610b0a088c4f7804286030d9c4ce41af86520c02038c14100e20122043c1af010d0dbe011836180aa11e21adc17711dd0d5610282b086a7080c011835182fa014c1fc41e180ae07821a7c2610a5a0782154c00f06520aa4125434d86ca0804299854913ad0d2e00f800d06210d260068542868703cc06c42fb80ae12b4296847905f6007441c42b180520ac20d0c05703410ad601482b4867f16740f0c4e709ae078219ec9af105a08141b3833180ae094e00e864308ee284425489d104a50c06180834886570d8c188c47d06210c4e0e684f88623284428f854c86170b2c27c416d865205b2184c05b04061902183c40b08850c161b18203139503e60e280f881230ca404842c586c60c841fd852909a6101c15c4287826e06f2106c2870419096e012820300a60b1207ec36701f90836194825b0449026612c83bf04ba083404c430186c60b942fd419f80ae067a17fc3cb13510bee02b8367040e09ec17cc0a101b10bbe1e5896685db0bd414b41f583ea15aa0eec05303b90b061b3820504a3014401180f304a211da121c20706ce09ec1fd8529138210244e141a389ae068a018c02d006219220b5c3bb07660c4c1b882c0825b05ac09641ef8a520bb429741eb8796255a0d1c4e700fd053e1b482b6825b07ac326814f0b2e050c09781a3048607bc01d402d8c920544097802d0259027e06c809f03790bb64e084e900fd091e12a88e283bb00940ee41df848e077a07cc32901f10b5610083650a7e0ccc14b82e50a661a9c20242d3838a057c12542c588f613620f0c20103c10aee0e7855e856b015c10082b1839e1902154c4c709d20402085c17d02150a360be816285170d0c17c8296850f0a642a2414b86ca14bc28f85150666052a142c47d049509e600e87e283bb11e40ee4273879622d2134c95d04cf0f2c4c0426389ba12d2129c0d9014606f2128c4ab01b1093e1558544849b08044dd406581e61c9a01fc065007d092e297850f02d909262e48083063d08e6011832a846f0aa419f8294807f095417a803e81cf016407342358a2a0a2c15c41ad835a06f2119c169040206a425c89d28463080c0b141a980ae06a2113c05906ca27dc112c3290d1d087e007887a84370f244d64219879224520ffc32903fd085e1e488c284230ca410941ff851a0a2412f404d835e01320fac083142107c61e488a883db071406f41e9879224da0f2c3c91261078607f816283bb135c19e415f8402057a0e9c02709190726492820112f506e60e781bc835b166c27041ab840a0b720d4c20102c10686100815902861a1c0a0419d8a2e17220ccc1d5028903f619480fc832b076c0a1418f879223a20c4c02b06760312067c29b0652033c13a408186ca0164040418787620eec17d417f879226520b9c02b0a56084a0b8c50d0a3a14f4139416d8cca09d20aec8e106522372052c20109d20bf405281bc8297151c346413f87922352094c29b0ad5049e0ac8142823b08fc08e411f83a607240a1411d8482051208dc1a70319043609286850985033626384e9019904060e280cc81fb04a413a40fb879223ba07cc36504022752073c365056d037e26280d189ce03360668124819f142c4ec8212819b051c35281b881970f2447840c98a5e143c18e828704e90316062852f0a29031602c847c816f0d943464039816e00e205fc2e501dd02f6155829481730d9402c89ce815b071419840ab8a56098204cc371005d02460e2808f840a0d9c4ea408386ba020a01fc03f058d0236015833b05fa0572041c2c905890206295831e80ff015c29b407d80aa05b2035c05300d501d610a810080d3089c21a406780be01d2032c05f0575018e0b58210809b0c44042403586ee0ec41ba403383b60512017c0df0232045c017813f00f900be02680df005e00cc066811702360464068859f03da0d5408e858b08c603141f2810d087a0e3c11a80350b8e0dec10d844b0afa15fc16a84e5060a0c2c0cc85bb0b860fcc0b84035806608d4017804d01be033408b811b023203442cf81ed023a162c23180c507ca043401a83790b760fbc1fa85c302e2085c0484035818a037c0178033019a034401a8235071e10f40268117023604642cf835508c6062201ac119023a045c2c58305061616ec1f785c2806700bc06f825d077e00cc1bd80688067047408c802f01be018c065858d0066179c1c8804d07420d5423180c507ca043411b4033823200bc06f806301960e4402683a106aa118c062810d00fe00cc2e58067075e129c08e81190b1a0e840f68355017e)))) (q (q (ReplayFast.packedGroup 6 0x14c146402f8b0616bc151839d003209fc140830d005d067611581d7048a02ba042c1a70109066e1668a0c832721e40b488b2831327444ec849703760c7c20f844083030d8c101820f063e14a44e0856f060e058a0bdc80b1032071441a417389ae12b406b40bb855602ea0b5c16b11420804438416b840e080c4324161879622a2058c1030161057e06e82290415057602d888882a3076c1a38297052a05140a183d703be10b20a6c30d055a09fa079c2ab009100be01780f2813f00bc04f402d805e00b201ec02f007900ee017803a819f0034067412d85b204b2082c05d020a01e2097c47d0a220a3a096c2a304f904ae173841c82530cec0158a108233004c0a641178d4e1502089c02708f1042e007812481fb0b6413f40f9801605244e3409993a6002c31e402f8132045c08c825d04b200bc105806101b502661db8098805f0edc12e83bf04b2082c1b6802e80ff007c03f40f78676284207ac02102510106296851d008103ce196832f0079039e279843281ab050c0d2814481a7034c49383011331034e06289a106d224a2062c36506c624ba05cc36501a5028e18c80a280970044060804a815b01441a140a58a32029a051c1b30109027e1c38359073200f2032c32904bd00a6014800d0002019204dc3cd04e501961e587dd03ce21b2014c3cd00ca000401483cb125601ee00b86b2805300a404d8329050a00fc03d409b80ca073c014809b00a605dc0ee810b08f205940df84cb027a051c0954065879a01ac046806501370f2c4d1803f11e102360e7802901190246187816a80d31184034408d80a611c408584c902ee04f409081dc8103014c41d407b80a60f2c424406382ee12f2021c0e500f500c615583de80030204006800f00120234018833b000202440318151028600b432481cb0e2605d402140638a7e201a000c031067600ac04680810012003c031864f010200340078009000200c419d809f01e606ac41c809b101d027e040800d001e002401887eb01361f8a031c64f00c6049c0e5883b040203cc0d64081810200c40c4805702e60ca410d4081811a00c404f806301020bec26b84e70471027e018809100560cec04f808112b6015c1b38a10813f020419d809f0536028c05282c1079226e2052c15d11e5028e015833b00be015c0fa409f907203f413d409183420236018808d079a003400780090122204c3ff809b83de0842048c031011a0f34004833b0122056c09781bf01360ca419389710792058204dc21302be14ba048c00f10e5023601880f501030ca4046407f938a16b2032c1c5065202b408584e9009e0192021c0590c8d00c6018804305aa010c0188091013e00c4021809101020d9411285290a5e270426984e90136003402c82b905ca03bc03f880e8137089429784e9040a06e404d409f813e25c40e7834c813f0d9402c8205013e09c4073851b095627444ec80d905ba06f204fc0a30a9e073c4474091841a024415a897081030204007820c8103003c02c8081064e0c9404887c50f8625c401481cf0562042c062847903fa07ec0e083330672131426580bd107205242d6813d03260c2c05c409186ca016410282b104a6093c409408186ca016418f80810a5214bc01484a909d2027c4b84043806202440218133014a003406a88b701370d9410280590652089411382bd0146023c393852504de118420d854f058a043c07b809b06ae0f3c13240a580860d9402c80a506ca01641948225010214a4297801d095213a404f80d4808722dc19482250a5e13a402181bd040a22e2021c1cf00862592048c03106ca0164007809101f202964d3820504a6209c0ac81430396153c0de84e7095a0be423c4091801e016404880a4821700a415d4091801e0ca4048808100522592052c9a706aa258a04bc32905a501ee0df809680d70f2c43f40658a5e143c1244043840a098429784e9037a073c44340318062232c018806502660604194820506ce1ee43db804309ae139c2b983cf00f6270c0dd81bd0886064c10e823b039a13f2032c065133625a40e7854f066602f4416800d067901960328329064e268c102896f039e015c25e816102ee0ccc17688f080cb08141b382610a5e13a40de81cf12c2019446f82f501de204402b837280cb08141b3805100c900c60528329006226c44d38057040200fc479802301e605f44e1806b09ae0b941a480ef107100c60528329006222fa038c0ef05560564008807080630ca40898243066604b417680bd052e0b940858009001e0034018880c8217042c0aec20506ce0cc43f5412d82260ca40968009001e0dc2096c20506ce0ca4096825111d504b602f8007040a0d9c19480570022094c4134113840a0f2c1b3824306660ca44b180bd05da204c0ae800d00a2094a052c19d02260ccc05180a50012003c00680d5017a04b440740d592a6018c41440a5848e0ce419b879b0f32015c10080a50a5e143c18f827704ea0d7c181850103360a741a484d709ce06a44e181bd037608740c9817b0625028e19c833706ce0814130808f057a14a4292852f08c20884254850709d206f405180d48227044c0ce407f801201fa089c3330796044c4b280bd102a0034123c0a50495044e1b3820504c214a44e0856f088610240cf40d58e4e0354000838504ee09d41818112833b091c0ce403f80be) (q (ReplayFast.packedGroup 6 0xc8c04740a580be0b8412c82c2805700ac19d80a48177037411480ba80f3017c1d982f700f105be02d887a82b3007408b415391ae000405a88ce827702d43f841398036094209ac04d12a904be00f831082430d8c12440bf817e064208dc05510750306506810304ae066c114820b047e127a022c0110182049c0ac819703ae046c02240af8182076c019819502a606740578103031900e60108471025e122c19981db00720652077c3c910fd031e26b820302c6082423b40bf8d5a0b8201ec05f025a00f416140bd8fca008c0c140bb823a082a026c87d04ba01340a888c70486216a026c2b3009a1f6a018c031018e018e018889900b602f4077833305ca05bc45040318026005600a804d00c607ac026803110d6018c05d800f017e00445068844817f096c46040bb80c60134018886b1322004410f8a0d04b6239a031c04d00e22222026c015002600c409d80630176016c090804d017a03bc19982e502de04d4426404d82ee013444080bf06090136007804c8177004c02d8063027608ac4638203056202ec42d4063802604ec09c88ad00b600445068063008e2152031c20300c608d4158413b80e2016c44581b1112104e6018812180260262018c015049e00c4063c07104d1025e28281ba806300c404b8013049e031c05d8220812f00c4127825e806300c404b800f018e02141008121021304ec09c84bc812f093c084803180620994136800f012d09b6136824f1112031c05a426d80620004127890884cb093c038895e84bf004c4a440318556093c4d482ef052a049c2148030849f093c038825d91860f2c4454259862a0b8a12ac98f103e08644cb41f383e627e208bc20306920fe4273811684a70bc4153425184020d42123c20306a1087e10f88a48473087444941ab83562212117c22f108108d641d800f1081089641d800b0f91087600687d2835700340d587d08433007411d406f84060872009c01300de001a0d4c1a90449073e02b81ce841305d44e8820883bb008c13c41838bda1fca09ac011141904861008479039e139c14340b3805e2292051c01f0fcd01360bb8053004a028c0ee83f9099602cc09081b50279011e0e380ef0556011c0268570816f0b9c05b40e581ca270416741098796263a07bc3cb117903164a3800111f902660c1823910d6031409a8247021208d410c805b009209441b1809900560f2407b800b0ff50266101804900b61fdc00e80991259086647b88f5043201243f74235809221ac1288929043208d2084c2470211094649783c91271077e2148474826b091c09a40c5830608e4435803302ea02d4128825303be031412a8049006605d43fe830505ce1fea12ac21910e1031649780fd018a081426a81891259077e49481df043224d2129c0b50211094605a803302ea2464489890f121a0c14173891483bf01243fc410983be247205ac03303b603a405a83a30211090e101800b04850866101800b00420862124c01d0621091e017818390ce076411c8247030621a443282a910dd060e123886b1232243448a81810652245a0aac18302a903460e2800b01a1091e4918239122621ac48f8935036e071449941e583ca24a2121c01d043108ee101821980b60c2435383f8826b086448740df838a04d406f41b7801e080c11d81cb036e137c27184bf1382049429d82048477050c0a2814702ea042c4f082048063056401842398472218a07cc01f01f108e61e5886c846b0f243fd41b181de06c405e4231838a0ca44ea41ff80b614ac2e9413580aa044a079c32903fd02ce00789c7026a157a051c02506c100e60598147007101be009815b01de199c079806f014507ee14d81fa842b005c016415f80b6002418840e382be038a0b4c169113506c619982e502dd06b602d8162816b0d1c05a412d85e6085207ec0fd0402081c4be40fd923a080c49740ad854606c204fc207033e27f40564005825a0b640d6809f062e0afc002829101f901fe005807e845f00343e4422b801e21f2113c0530d6100f616d82d7007907260e482070406246a031c20300c5089643b800b0fa907fe0ff847d019107560ea8986844325044888955000223fa10bc2171161078e33281fa814f0cec05340e7884208bc0f180e680eb01d413680c8843b0bac0be89ca842b0bdc01e421380b601061b1804109ae139c108c117040907de00587d283e707dc0f940d18036000c23c84bf01a1083e1e589928413154c2a0420580b608c20fec183039a03520d3c1db0169060602d818081eb003407a405980b2069a082c3b3020902e602c80b8829f01640a741fb801e09d20fac3c91091077e1e4892083b30f2443641b183620f620b9c057040205cc4e141cf84020fe2031c1cf00c5075649b89951366000448541938792064a036c22f00d9018e029806280eb11f4288851f00ea03220e6c1d903aa00ea023c0c1008d06e60058560808f001402341b38726117c50541ad85e20a82088c2d109360ada057c0c1015d02e6088810f017106ae004802d0353003c2ff41a786ca1474296823481ab0a2406a803a829b0614115409d879223b2042c05b00ae21aa024c159009101d6147831b057101b610a81b500ea13d41044015802a02f42d482a501de0d641c5839d029a00f2024c141055e005404e8049062a001c0368084834b22341e488868343) (ReplayFast.packedGroup 6 0x143c0f1402380a202aa00ac015108e00540178066802b01dc00a8023007600f4026882b00ab006c005805300a900f603b80230076014c01e800b003601560dc80c6807b01dc011803b04060054039800f00aa00f40a8836f0f9501ce109802f1039015600a882c807700ec057802f132d008e03b801500e601e410181a109aa125c13189d109a212fc26b852d02fa014c09981bb097a06e40e081c3039605140a1818b028e08b40178055001e2724011835302ce074416f84ef066613b41fb871080e701dc01d80af00e501de03b8071010e003c465820300a602140e5814502ea0fe400d87dc810f01c40298087040601c40298085039605140ba816309ae06e4017881e810f20dc06889b8810b080c02981bd09ce06e43ee407784a601c403b800f010a008e10181a109aa125c13189d100a604cc0dd81bd048e07040e181cb004605140a1818b08ea021c116811d048a059c0e884ef09da043c08a8590810b014c057883101a226da03bc0730406068426a89d109ae01c402981b913a600bc4104073805e22b202ac81d104601541b1807303520c42039c151017901a601887d280cf2104154884a807b139c26b80ff035900de0278006806b003c0f8403380161f62015c00b0fb500860058020803b00740158033006a00dc04c8057006202d40c8804d113100ee4d5804d130900de015803500ba00ca01ac03d006700ac019801d0132231c45888bb113204ac46140338056007432780110012079445880571132017c3ed402b807600ac00e803300ce00d4007809900ae00dc039836705160a2405a845b00ee15140a581af053212bc0b581110172036406b86cf047a01a415e8441064a0c9c2b9851d0a5a05c420e827b0596101c0d94077912e000442c40738132228400080b510c100ae0198067003a00ec04c826b006206a401580b5014a01ca033c033007b007401e4033803a019c01d803300ee034c07e808880ef019c00e8099079222f402c889c80670074019803a80cf00ec00e803300ce193c004801100ee0d9c10380850113225411888b6810b015c1e4889d00be1f7203bc1d910d1019e0c688b880bf0784010c02108f100ce13580ef127e03f44878953018a0d9c0198175033e13540c489508077007401d803d00be00bc449405f81320b54059403d8c9e017c17a82ed00220a4c04881550112019c03b839f030a0544083403b803a00ec0498099007a081c1b3808503c212b428e852d01b209ec13080f106660c8c0d3809500b2053c1648a251145025642c833b115d024e00e803b0132088c0f0851d1196230405b88b88077193c004801900760724433805701260784449409386ce12b4296847901b209ec07880a10666069c42a403b931a0f244cb402b928a0b544ac401d803a00ac01d889900f3013445d405d826a250a01dc03f0057085c00ec05d0056071c0038079012e00ec4508853112e0d8c0af801d0fa501ce47c8801128205bc090403b8056025c03c805d0152071c0d48073014e02bc154828900ba02a40e381a9117e06dc0aa8237012606fc0f9803b01d60254191824b08fe13a410840af85522332053c05d038e02a40d48073110202960b780a504761f3c00e884e814b23fc0ac880680e701740548073014a22b4144805d0152080c452805b0302055411b8093064607cc01d80eb012a06fc0dd84e70faa167442a40a59292252c47d82191005025e01f802a80f30544015403d83062252015c02b113a00ac1e48894805701740e3803d00f20d7402e80a90352029445a80ef05120d7402e8155012600ec075802b10ba0cec190852f09d203340da80968057217419d802b13ae03c42bc40a580ba040c08f81db034e035419980eb0642036c29781f909d2025c077894e812f274c4644079807a017405480bb035201e405280a7012e266a053c953100a23f410c894c814b01e401e80ef00ba02a405d81a900e621743ee80cf135a090c4dc407980ba0a24071803d014a22d402e828901c602ec07781cb01e2017405481a902aa073407580e103f206f4270849d014e04340a380790281029e077817b038a0084053890a812f26944828243104901ce12a8902807b01740e38073007a065404b80bf06da0ee4076838703e602540df805d015206a41ae83c9019a22dc058852f13b9025e039803d032a02bc02e80a90352024c0fe80eb01c207e41e480b1116e071419489d3019a025c26f850f085e12fc344829f021502be02e828902aa05040a3814503960664054803b01d603840fc81bd09be12fc1e480b1015e042a05fc39b020902c64c5898d1202090c40d4073832a017405481c7035201cc02e80a906ba0f2445b81c5019a14bc18f8329114501ce144805d032a038c05281cb0512017405481c703520554049803b01d603840fc81bd09be12fc1e482c700e605040a38125015f071445b40a5828a01e603982c6807b00f4081805d02aa17f40a6803b01d6037405781a7068a0db41dd8187017d00f60ca80c106ba0dac081805d038e01e4327800902aa17f40a6803b01d6036c0fc80a5072a050c1998341028e0c8401e8525097e064c09140a580ba02a40e589d7066602c4061803d025a02920cac0ef10f106464bf8907067e20aa095c12b0a3a078202cc05903c102ee081805d0176095a0c6c3c91195060e1e4889c811f))) (q (q (ReplayFast.packedGroup 5 0x5607b8329003a080c1b185d3031214bc26a84e9002a0812005c01700420f34005897312f625d44bb8031006e0d8c40b8239025d002e0058017004222944538a0d10ce00ac454400b804222ac01088a5114e22b400588408083079c018403d804a028a01dc00d0fb500e600687dc806b00840b04009829600d41b284af09d2002201ac1ef0d1d00ce08c815b009500ae0bc8365040209340728172804f05e41ad4021805e026a00ec3cb1195002e1018363031213540054015826e1502008c2b300c5000e00e800280130c8c004400580d60012005c177040900164398003800a000c07740098402035c02181ba80070014001800b0069000e00a8003000a002c02983c90012260a001c01100060014029811309ce1314080821b05d20f244d9802708fa01d403e4011801600140298113098a139c080817e8007014c00280030792044c005801109ce1314359804502020752005c0490007000c005800507921f72001c0050006060a00ac1f50009000e002800300420274065805b002a1f22010c005000600841e480df1179008600283c91191000e0108005000604cc425818f01f60ca401587ed0406274c27480c880070084002800300a6044c27383c913a6080c4cb80f3136900ae14d81c500760ca406780650a1e142c19a84e90a46274c073856c80070014010800300c2014c45587df118a03d4164829b007a0b0c42f82e5007100860018061015100264c380f312f1000e00181830009000e001802100120892010c00300161f32004c003000a002401580590065002600580210352080400580090fbe07144e984e31382068441982d900561f840478282804308cc1e4883480070014001813f0006001402b805f0f91000e010800500a6009c23b800313a212fc08081e880430084002403d81ea020c094403b865207ea010c1d303c1005601081ec800b001443c800510ea01c400a8005007600f402e8041009a21fa020c04111b1013643d836300dd010608d8040807b0184054887f0d66002401e88d7010201340a888ce809b1f8c0ee8116807b1acc004803d0036091a01ec6b3001201840be8353044e1fc40e5814503160904122819d0116036a01dc0050076236c469802f02a500ee002887f000a005401d801b005e06a4123403b90121f8c40587f506ce05f404f813a802b2204002c005112a001442180150076049c0e5819702ea089a01dc015000a01543eb40159172001600a883f000a005444c806900362284029803103ee0cac44b4005802a226400a8071000a1f4c00d800f02ae00ec194889e800b01c402981f71126094c2c18005015a05a40ef403b8a5e) (ReplayFast.packedGroup 4 0x6402087d10042000c007801b111a091c448400390e6005c00c80091112193c41e800d0006005444140038032000c00981aa802b004c008c7d110c604e4446400d80f621ca004c01900420024006802480130064008805b10e6005c0048a0d0fa2220c00a883c80130064439888b00b6005c441800910c5005600d80148043000c01a88848033026c0d240038032000c010802f0349005600a8890805702344f9402784b627ca001c02d0005009615980310fa1008e10a8002803b00744f9400b808e2172003c021000e083c003800b0796260c1e683cb002e267c3278013004e00f4417800d039e1acc4984007806a002c0038013079a22541e6802910ae005c3278032800f0f2c0058007043a005c327898711ca26243598329004a008c49040078016005c01083cb079a193c0038025003e1fa2003c02b00721acc003804f08f211f40d1852f0a1e05b449b402b8c9e00ec01581bf0262059402180370d31010e00687d68077080c4d2402b8376139c27189c109b208bc01b8478802b11dc239820305f9002e00a889f079a0054005889900420ca413388a1112a00c411c87d3003e07fa00ac00b079a005446288bf00b6233445b836300620d2c3ef401580160f3400a82ff1162231c018803b003b016c10181090406016c184813707f1)) (q (ReplayFast.packedGroup 2 0xc3ee400985ea230c074802910b9000e4f9801f02ee073c0298149037203e403f802707f2132c0b387bf0f7a01b409e4001910600240108003001e0064445886300022144006883d008e0042006c88b001e00fc444820d111d00260108003001e00644458009107a00fc444815d112206bc44740099106) (ReplayFast.packedGroup 1 0x4600041e5800710fe00840008003001e0f2c45e801d1195000e000801913e60f2c003802100122124002800f000600ac0054003801e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15741 : (runProg 6 (evenMask 217) (s15741,get4 s15741 0) p15741).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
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
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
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
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6691 := (m.poolC false [54, 57] [63] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6699 := (m.poolC false [54, 60] [63] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h6 h9 h21 h50 h51 h57 h67 h70 h73 h74 h85 h116 h119 h121 h123
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
  have u52 := (R u116 Z2628 116)
  have u122 := (R u123 (R u121 (R u113 Z2921 113) 121) 123)
  have u125 := (R u123 (R u121 (R u113 Z2930 113) 121) 123)
  have u105 := (R u123 (R u121 (R u113 Z2933 113) 121) 123)
  have u89 := (R u123 (R u121 (R u113 Z2934 113) 121) 123)
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s15741 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z6795 u89 89),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u21 Z1483 21),Z2795,Z5197⟩,⟨⟨Z378,(R (R (R Z6958 u6 6) u70 70) u125 125),Z378,Z378⟩,(R (R Z1762 u97 97) u114 114),Z3331,Z5564⟩,⟨⟨Z749,Z7353,Z749,Z749⟩,(R Z2028 u119 119),Z3618,Z5871⟩,⟨⟨Z1173,(R (R Z7708 u89 89) u119 119),Z1173,Z1173⟩,(R u48 Z2362 48),Z3880,Z6540⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6845 u122 122),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u32 Z1532 32),(R (R Z2970 u50 50) u57 57),Z5265⟩,⟨⟨Z530,(R (R (R (R Z6991 u6 6) u70 70) u89 89) u125 125),Z530,Z530⟩,Z1845,Z3433,Z5624⟩,⟨⟨Z894,(R (R Z7440 u89 89) u119 119),Z894,Z894⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3675,(R (R Z6040 u6 6) u70 70)⟩,⟨⟨(R u32 Z1221 32),(R (R Z7781 u105 105) u125 125),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 Z2435 112),Z4910,Z6612⟩⟩,⟨⟨⟨Z186,(R (R Z6891 u6 6) u70 70),Z186,Z186⟩,(R u96 Z1600 96),(R (R Z3130 u53 53) u57 57),Z5414⟩,⟨⟨(R u74 Z593 74),(R (R (R Z7015 u6 6) u70 70) u125 125),(R u74 Z593 74),(R u74 Z593 74)⟩,(R Z1919 u97 97),Z3491,Z5728⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R Z7514 u89 89),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,(R u123 Z2225 123),Z3762,Z6136⟩,⟨Z1309,(R u112 Z2482 112),Z5068,(R (R Z6700 u119 119) u125 125)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R (R Z6931 u6 6) u70 70) u125 125),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u96 Z1654 96),(R u48 (R u32 Z3280 32) 48),Z5499⟩,⟨⟨(R Z669 u73 73),(R Z7104 u122 122),(R Z669 u73 73),(R Z669 u73 73)⟩,(R Z1974 u70 70),Z3555,Z5807⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),(R Z7601 u119 119),(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,Z2303,Z3860,(R Z6398 u125 125)⟩,⟨(R u32 Z1419 32),(R u116 (R Z2679 u115 115) 116),Z5139,(R (R (R Z6730 u6 6) u70 70) u125 125)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z6799 u105 105),Z35,Z35⟩,Z1489,(R u51 Z2805 51),Z5224⟩,⟨⟨(R Z405 u70 70),(R (R Z6963 u6 6) u70 70),(R Z405 u70 70),(R Z405 u70 70)⟩,(R u51 Z1775 51),Z3339,Z5575⟩,⟨⟨Z774,(R Z7374 u122 122),Z774,Z774⟩,(R u48 Z2048 48),Z3633,(R (R Z5956 u6 6) u70 70)⟩,⟨⟨(R (R Z1196 u85 85) u119 119),(R (R (R Z7729 u89 89) u119 119) u125 125),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,(R u112 Z2376 112),Z3886,(R Z6560 u122 122)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z6855 u125 125),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u96 Z1548 96),(R u123 Z3035 123),Z5280⟩,⟨⟨Z544,(R (R (R Z6997 u6 6) u70 70) u119 119),Z544,Z544⟩,(R u116 Z1852 116),Z3445,Z5658⟩,⟨⟨Z921,(R Z7454 u105 105),Z921,Z921⟩,Z2144,Z3701,(R (R Z6048 u6 6) u70 70)⟩,⟨⟨(R u96 Z1238 96),(R (R Z7799 u105 105) u119 119),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u48 Z2462 48),Z5001,(R Z6636 u105 105)⟩⟩,⟨⟨⟨(R Z190 u67 67),(R (R (R Z6897 u6 6) u70 70) u119 119),(R Z190 u67 67),(R Z190 u67 67)⟩,(R u32 Z1627 32),Z3181,Z5427⟩,⟨⟨Z621,(R (R (R (R Z7031 u6 6) u70 70) u119 119) u122 122),Z621,Z621⟩,Z1924,Z3500,Z5743⟩,⟨⟨Z992,Z7523,Z992,Z992⟩,(R Z2237 u105 105),Z3823,(R Z6268 u105 105)⟩,⟨(R (R Z1355 u89 89) u122 122),(R u51 (R u49 Z2587 49) 51),Z5072,(R (R Z6713 u6 6) u70 70)⟩⟩,⟨⟨⟨Z310,(R (R Z6937 u6 6) u70 70),Z310,Z310⟩,(R u96 Z1658 96),(R u112 (R u96 Z3306 96) 112),Z5520⟩,⟨⟨(R (R Z697 u6 6) u10 10),(R Z7133 u119 119),(R (R Z697 u6 6) u10 10),(R (R Z697 u6 6) u10 10)⟩,Z1990,Z3561,Z5814⟩,⟨⟨(R u21 Z1102 21),(R Z7608 u119 119),(R u21 Z1102 21),(R u21 Z1102 21)⟩,Z2315,Z3864,Z6420⟩,⟨(R u32 Z1430 32),Z2749,Z5145,(R Z6744 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z6814 u119 119),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R (R (R Z1517 u85 85) u89 89) u125 125),Z2864,Z5247⟩,⟨⟨(R u74 Z501 74),(R (R (R Z6970 u6 6) u70 70) u125 125),(R u74 Z501 74),(R u74 Z501 74)⟩,Z1796,Z3388,Z5580⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z7403,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u112 Z2065 112),Z3651,Z5997⟩,⟨⟨(R (R Z1200 u85 85) u119 119),(R Z7747 u125 125),(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,(R u48 Z2405 48),Z4773,Z6584⟩⟩,⟨⟨⟨Z152,(R (R Z6868 u105 105) u125 125),Z152,Z152⟩,(R u32 Z1574 32),(R Z3075 u59 59),Z5303⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R (R (R Z7002 u6 6) u70 70) u105 105),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,Z1866,Z3452,Z5692⟩,⟨⟨(R (R Z934 u81 81) u114 114),(R (R Z7470 u105 105) u119 119),(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,(R (R Z2183 u105 105) u122 122),Z3708,(R (R Z6068 u6 6) u70 70)⟩,⟨⟨(R u96 Z1245 96),(R (R Z7816 u122 122) u125 125),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u112 Z2472 112),Z5057,(R Z6680 u122 122)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z6919 u6 6) u70 70),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u32 Z1636 32),(R Z3208 u125 125),Z5459⟩,⟨⟨Z634,Z7058,Z634,Z634⟩,Z1930,Z3517,Z5747⟩,⟨⟨(R u116 Z1019 116),(R Z7536 u122 122),(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R u48 Z2259 48),Z3829,Z6316⟩,⟨(R Z1385 u59 59),(R u116 Z2671 116),Z5097,(R (R Z6718 u6 6) u70 70)⟩⟩,⟨⟨⟨Z336,(R (R (R Z6945 u6 6) u70 70) u125 125),Z336,Z336⟩,Z1730,Z3319,Z5537⟩,⟨⟨Z724,(R (R Z7167 u119 119) u122 122),Z724,Z724⟩,Z2004,Z3578,Z5837⟩,⟨⟨(R (R Z1145 u70 70) u85 85),(R (R Z7631 u122 122) u125 125),(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,(R (R Z2344 u105 105) u125 125),Z3870,(R Z6448 u125 125)⟩,⟨(R u96 Z1444 96),Z2775,Z5160,Z6765⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z6835 u89 89) u119 119),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u32 Z1522 32),Z2958,Z5261⟩,⟨⟨Z512,(R (R (R (R Z6985 u6 6) u70 70) u89 89) u105 105),Z512,Z512⟩,Z1818,Z3397,Z5586⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z7410 u125 125),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R u112 Z2076 112),Z3665,(R Z6016 u119 119)⟩,⟨⟨(R u32 Z1215 32),(R Z7769 u105 105),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u112 Z2428 112),Z4854,(R Z6597 u125 125)⟩⟩,⟨⟨⟨Z165,(R (R Z6882 u122 122) u125 125),Z165,Z165⟩,(R u32 Z1580 32),Z3109,Z5309⟩,⟨⟨(R Z586 u10 10),(R (R (R Z7008 u6 6) u70 70) u125 125),(R Z586 u10 10),(R Z586 u10 10)⟩,(R (R Z1897 u33 33) u53 53),Z3462,Z5707⟩,⟨⟨(R u51 Z955 51),(R (R Z7485 u119 119) u125 125),(R u51 Z955 51),(R u51 Z955 51)⟩,Z2202,Z3758,(R (R (R Z6100 u6 6) u70 70) u125 125)⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z7850 u119 119) u122 122) u125 125),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R u112 Z2477 112),Z5063,(R (R Z6691 u119 119) u122 122)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z6924 u6 6) u70 70),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u96 Z1646 96),(R Z3236 u59 59),Z5480⟩,⟨⟨(R Z644 u9 9),Z7087,(R Z644 u9 9),(R Z644 u9 9)⟩,Z1956,Z3525,Z5785⟩,⟨⟨(R u116 Z1025 116),(R Z7545 u125 125),(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R u112 Z2269 112),Z3842,(R Z6348 u125 125)⟩,⟨(R u123 Z1404 123),(R u116 (R (R Z2675 u114 114) u115 115) 116),Z5127,(R (R Z6723 u6 6) u70 70)⟩⟩,⟨⟨⟨(R Z352 u67 67),(R (R Z6950 u6 6) u70 70),(R Z352 u67 67),(R Z352 u67 67)⟩,Z1749,Z3325,Z5554⟩,⟨⟨Z738,(R Z7309 u89 89),Z738,Z738⟩,Z2021,Z3614,Z5862⟩,⟨⟨(R u21 Z1161 21),(R (R Z7693 u89 89) u119 119),(R u21 Z1161 21),(R u21 Z1161 21)⟩,(R u48 Z2350 48),Z3875,(R (R Z6508 u89 89) u105 105)⟩,⟨Z1466,(R (R Z2782 u114 114) u117 117),Z5185,(R Z6786 u105 105)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z6796,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,(R u21 Z1484 21),Z2796,Z5203⟩,⟨⟨(R Z379 u6 6),(R (R (R Z6960 u6 6) u70 70) u89 89),(R Z379 u6 6),(R Z379 u6 6)⟩,(R (R Z1763 u97 97) u114 114),Z3333,Z5565⟩,⟨⟨Z761,(R Z7358 u119 119),Z761,Z761⟩,(R u48 Z2041 48),Z3619,Z5872⟩,⟨⟨Z1180,(R (R (R Z7714 u89 89) u105 105) u119 119),Z1180,Z1180⟩,(R u48 Z2363 48),Z3881,(R Z6544 u105 105)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z6847 u125 125),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u32 Z1533 32),(R u123 (R u121 Z3028 121) 123),Z5266⟩,⟨⟨Z531,(R (R Z6992 u6 6) u70 70),Z531,Z531⟩,(R u116 Z1847 116),Z3434,Z5636⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R Z7446 u105 105),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,Z2136,Z3677,(R (R Z6042 u6 6) u70 70)⟩,⟨⟨(R u96 Z1229 96),(R (R Z7791 u119 119) u122 122),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u112 Z2436 112),Z4916,(R Z6616 u119 119)⟩⟩,⟨⟨⟨Z187,(R (R Z6892 u6 6) u70 70),Z187,Z187⟩,(R u96 Z1603 96),(R (R Z3131 u53 53) u57 57),Z5417⟩,⟨⟨(R u74 Z595 74),(R (R (R (R Z7018 u6 6) u70 70) u105 105) u119 119),(R u74 Z595 74),(R u74 Z595 74)⟩,(R (R Z1920 u97 97) u117 117),Z3493,Z5730⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R (R Z7515 u89 89) u105 105),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,(R u123 Z2232 123),Z3763,(R Z6144 u105 105)⟩,⟨Z1312,(R u112 Z2484 112),Z5069,(R (R Z6705 u122 122) u125 125)⟩⟩,⟨⟨⟨Z300,(R (R Z6933 u6 6) u70 70),Z300,Z300⟩,(R u96 Z1655 96),(R u48 (R u32 Z3283 32) 48),Z5501⟩,⟨⟨(R Z670 u73 73),(R Z7106 u125 125),(R Z670 u73 73),(R Z670 u73 73)⟩,(R Z1976 u70 70),Z3557,Z5809⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),(R Z7602 u122 122),(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,Z2312,Z3861,(R Z6400 u125 125)⟩,⟨(R u32 Z1420 32),(R u116 (R Z2680 u114 114) 116),Z5140,Z6734⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z6802 u119 119),(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R (R Z1514 u85 85) u89 89) u125 125),Z2807,Z5230⟩,⟨⟨(R u74 Z496 74),(R (R (R Z6964 u6 6) u70 70) u105 105),(R u74 Z496 74),(R u74 Z496 74)⟩,(R u51 Z1782 51),Z3352,Z5577⟩,⟨⟨Z775,(R (R Z7392 u119 119) u122 122),Z775,Z775⟩,(R u48 Z2050 48),Z3637,Z5966⟩,⟨⟨(R (R Z1197 u85 85) u119 119),Z7733,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,(R u112 Z2385 112),Z4751,(R Z6566 u125 125)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z6856 u105 105),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u96 Z1556 96),(R u123 (R u121 Z3041 121) 123),Z5283⟩,⟨⟨Z545,(R (R (R Z6998 u6 6) u70 70) u122 122),Z545,Z545⟩,(R u116 Z1854 116),Z3446,Z5661⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R Z7457 u119 119),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,(R Z2162 u10 10),Z3703,(R (R Z6052 u6 6) u70 70)⟩,⟨⟨(R u96 Z1241 96),(R (R Z7802 u105 105) u125 125),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u48 Z2466 48),Z5007,(R (R Z6640 u105 105) u119 119)⟩⟩,⟨⟨⟨(R Z191 u67 67),(R (R (R Z6898 u6 6) u70 70) u122 122),(R Z191 u67 67),(R Z191 u67 67)⟩,(R u32 Z1628 32),Z3182,Z5429⟩,⟨⟨Z622,(R (R (R (R Z7033 u6 6) u70 70) u119 119) u125 125),Z622,Z622⟩,Z1925,Z3505,Z5744⟩,⟨⟨(R Z1014 u52 52),(R Z7530 u125 125),(R Z1014 u52 52),(R Z1014 u52 52)⟩,(R u48 Z2248 48),Z3826,(R Z6284 u122 122)⟩,⟨Z1360,(R u51 (R u49 Z2588 49) 51),Z5077,(R (R Z6715 u6 6) u70 70)⟩⟩,⟨⟨⟨Z326,(R (R Z6938 u6 6) u70 70),Z326,Z326⟩,Z1712,(R u112 (R u96 Z3309 96) 112),Z5524⟩,⟨⟨(R u74 Z703 74),(R Z7142 u122 122),(R u74 Z703 74),(R u74 Z703 74)⟩,Z1993,Z3564,Z5815⟩,⟨⟨(R Z1121 u6 6),(R Z7609 u122 122),(R Z1121 u6 6),(R Z1121 u6 6)⟩,Z2330,Z3866,(R Z6424 u105 105)⟩,⟨(R u32 Z1431 32),Z2750,Z5146,(R Z6745 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z6815 u122 122),(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R (R Z1518 u85 85) u89 89) u125 125),(R Z2865 u52 52),Z5253⟩,⟨⟨(R u74 Z504 74),(R (R (R Z6982 u6 6) u70 70) u89 89),(R u74 Z504 74),(R u74 Z504 74)⟩,(R (R (R Z1814 u67 67) u97 97) u115 115),Z3392,Z5581⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7404 u105 105),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u112 Z2067 112),Z3656,Z5998⟩,⟨⟨(R u32 Z1203 32),(R (R Z7750 u105 105) u119 119),(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R u48 Z2407 48),Z4779,(R Z6588 u119 119)⟩⟩,⟨⟨⟨Z158,(R Z6874 u119 119),Z158,Z158⟩,(R u32 Z1575 32),(R (R Z3077 u52 52) u59 59),Z5304⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R (R Z7004 u6 6) u70 70),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,Z1871,Z3454,Z5701⟩,⟨⟨Z936,(R (R Z7471 u105 105) u122 122),Z936,Z936⟩,Z2189,Z3716,(R (R Z6084 u6 6) u70 70)⟩,⟨⟨(R u96 Z1247 96),(R (R (R Z7827 u105 105) u119 119) u122 122),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u112 Z2474 112),Z5058,(R Z6686 u125 125)⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),(R (R (R Z6921 u6 6) u70 70) u89 89),(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,(R u32 Z1642 32),Z3225,Z5463⟩,⟨⟨(R Z640 u9 9),Z7068,(R Z640 u9 9),(R Z640 u9 9)⟩,(R Z1948 u6 6),Z3521,Z5748⟩,⟨⟨Z1021,(R Z7538 u125 125),Z1021,Z1021⟩,(R u48 Z2260 48),Z3830,Z6320⟩,⟨Z1394,(R u116 Z2672 116),Z5100,(R (R (R Z6720 u6 6) u70 70) u89 89)⟩⟩,⟨⟨⟨Z346,(R (R Z6946 u6 6) u70 70),Z346,Z346⟩,(R (R Z1735 u33 33) u50 50),Z3321,Z5538⟩,⟨⟨Z735,(R (R Z7171 u122 122) u125 125),Z735,Z735⟩,Z2007,Z3579,Z5849⟩,⟨⟨(R Z1147 u70 70),(R Z7688 u89 89),(R Z1147 u70 70),(R Z1147 u70 70)⟩,(R Z2345 u125 125),Z3871,(R Z6496 u89 89)⟩,⟨(R u96 Z1445 96),Z2776,Z5173,Z6769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z6839,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u32 Z1523 32),Z2959,Z5262⟩,⟨⟨Z518,(R (R (R Z6987 u6 6) u70 70) u89 89),Z518,Z518⟩,Z1822,Z3399,Z5597⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z7434 u89 89),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z2084,Z3666,(R Z6020 u122 122)⟩,⟨⟨(R u32 Z1216 32),(R Z7772 u119 119),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u112 Z2429 112),Z4900,(R Z6599 u125 125)⟩⟩,⟨⟨⟨Z183,(R (R Z6887 u6 6) u70 70),Z183,Z183⟩,(R u32 Z1581 32),Z3115,Z5312⟩,⟨⟨(R Z588 u10 10),(R (R (R Z7009 u6 6) u70 70) u105 105),(R Z588 u10 10),(R Z588 u10 10)⟩,Z1899,Z3465,Z5712⟩,⟨⟨(R u51 Z956 51),Z7493,(R u51 Z956 51),(R u51 Z956 51)⟩,Z2204,Z3759,Z6108⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R u112 Z2478 112),Z5064,(R (R Z6692 u119 119) u122 122)⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),(R (R (R Z6925 u6 6) u70 70) u105 105),(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,(R u96 Z1647 96),(R (R Z3261 u119 119) u125 125),Z5484⟩,⟨⟨(R Z665 u73 73),(R Z7088 u105 105),(R Z665 u73 73),(R Z665 u73 73)⟩,Z1958,Z3533,Z5788⟩,⟨⟨(R u116 Z1031 116),(R (R Z7565 u122 122) u125 125),(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R u112 Z2273 112),Z3847,Z6368⟩,⟨(R u123 Z1406 123),(R u116 (R (R Z2676 u114 114) u115 115) 116),Z5133,(R (R (R Z6724 u6 6) u70 70) u105 105)⟩⟩,⟨⟨⟨Z359,(R (R Z6951 u6 6) u70 70),Z359,Z359⟩,Z1751,Z3326,Z5557⟩,⟨⟨Z739,Z7310,Z739,Z739⟩,(R Z2024 u119 119),Z3615,Z5864⟩,⟨⟨(R u21 Z1163 21),(R (R Z7696 u89 89) u125 125),(R u21 Z1163 21),(R u21 Z1163 21)⟩,(R u48 Z2351 48),Z3876,(R Z6516 u89 89)⟩,⟨Z1472,(R Z2786 u114 114),Z5186,(R Z6789 u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z6797,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1485,Z2797,Z5211⟩,⟨⟨(R Z403 u70 70),(R (R Z6961 u6 6) u70 70),(R Z403 u70 70),(R Z403 u70 70)⟩,Z1765,Z3335,Z5570⟩,⟨⟨Z765,(R Z7366 u119 119),Z765,Z765⟩,(R u48 Z2045 48),Z3620,(R (R Z5879 u6 6) u70 70)⟩,⟨⟨Z1191,(R (R (R Z7717 u89 89) u105 105) u125 125),Z1191,Z1191⟩,(R u48 Z2364 48),Z3882,Z6552⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z6852 u119 119),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u32 Z1534 32),(R u123 Z3031 123),Z5267⟩,⟨⟨Z532,(R (R Z6993 u6 6) u70 70),Z532,Z532⟩,Z1848,Z3437,Z5649⟩,⟨⟨(R (R Z907 u17 17) u50 50),(R Z7452 u125 125),(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,Z2138,Z3697,(R (R Z6044 u6 6) u70 70)⟩,⟨⟨(R u96 Z1232 96),(R (R Z7793 u119 119) u125 125),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u48 Z2456 48),Z4926,(R Z6620 u122 122)⟩⟩,⟨⟨⟨(R Z188 u67 67),(R (R Z6893 u6 6) u70 70),(R Z188 u67 67),(R Z188 u67 67)⟩,(R u96 Z1606 96),Z3163,Z5422⟩,⟨⟨Z616,(R (R (R (R Z7019 u6 6) u70 70) u105 105) u122 122),Z616,Z616⟩,(R (R Z1922 u97 97) u117 117),Z3495,Z5731⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R (R Z7521 u89 89) u125 125),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,(R u123 Z2234 123),Z3764,(R Z6156 u119 119)⟩,⟨Z1316,(R u112 Z2485 112),Z5070,(R (R Z6707 u122 122) u125 125)⟩⟩,⟨⟨⟨Z308,(R (R (R Z6935 u6 6) u70 70) u89 89),Z308,Z308⟩,(R u96 Z1656 96),(R u48 (R u32 Z3284 32) 48),Z5505⟩,⟨⟨Z671,(R (R Z7124 u89 89) u119 119),Z671,Z671⟩,Z1977,Z3559,Z5812⟩,⟨⟨Z1095,(R Z7604 u125 125),Z1095,Z1095⟩,Z2313,Z3862,Z6412⟩,⟨(R u32 Z1425 32),Z2734,Z5143,Z6738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z6803 u122 122),(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1515 u89 89) u125 125),Z2840,Z5236⟩,⟨⟨(R u74 Z497 74),(R (R (R Z6967 u6 6) u70 70) u119 119),(R u74 Z497 74),(R u74 Z497 74)⟩,(R u51 Z1785 51),Z3359,Z5578⟩,⟨⟨Z777,(R Z7400 u89 89),Z777,Z777⟩,(R u112 Z2058 112),Z3639,Z5992⟩,⟨⟨(R (R Z1198 u85 85) u119 119),(R Z7740 u125 125),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,(R u48 Z2402 48),Z4757,(R Z6568 u125 125)⟩⟩,⟨⟨⟨Z141,(R Z6859 u119 119),Z141,Z141⟩,Z1572,(R u123 (R Z3050 u115 115) 123),Z5287⟩,⟨⟨Z548,(R (R (R Z7000 u6 6) u70 70) u125 125),Z548,Z548⟩,(R u116 Z1856 116),Z3447,Z5671⟩,⟨⟨(R (R Z932 u81 81) u114 114),(R Z7458 u122 122),(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,(R u74 Z2177 74),Z3704,(R (R Z6062 u6 6) u70 70)⟩,⟨⟨(R u96 Z1242 96),(R (R Z7812 u119 119) u122 122),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u48 Z2468 48),Z5053,(R (R Z6644 u105 105) u122 122)⟩⟩,⟨⟨⟨(R Z192 u67 67),(R (R (R Z6900 u6 6) u70 70) u125 125),(R Z192 u67 67),(R Z192 u67 67)⟩,(R u32 Z1629 32),Z3184,Z5430⟩,⟨⟨Z628,(R (R (R (R Z7035 u6 6) u70 70) u122 122) u125 125),Z628,Z628⟩,Z1927,Z3510,Z5745⟩,⟨⟨(R Z1015 u52 52),Z7531,(R Z1015 u52 52),(R Z1015 u52 52)⟩,(R u48 Z2249 48),Z3827,(R Z6292 u125 125)⟩,⟨Z1363,(R u51 (R u49 Z2591 49) 51),Z5083,(R (R Z6716 u6 6) u70 70)⟩⟩,⟨⟨⟨Z329,(R (R (R Z6942 u6 6) u70 70) u119 119),Z329,Z329⟩,Z1723,(R u112 (R u96 Z3310 96) 112),Z5528⟩,⟨⟨(R u74 Z704 74),(R Z7148 u119 119),(R u74 Z704 74),(R u74 Z704 74)⟩,Z1996,Z3566,Z5816⟩,⟨⟨(R (R Z1142 u70 70) u85 85),(R Z7611 u125 125),(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,(R (R Z2342 u105 105) u125 125),Z3868,(R Z6436 u119 119)⟩,⟨(R u32 Z1432 32),Z2754,Z5147,(R Z6747 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z6817 u125 125),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u32 Z1520 32),(R Z2866 u52 52),Z5258⟩,⟨⟨(R u74 (R Z508 u73 73) 74),(R (R (R Z6983 u6 6) u70 70) u89 89),(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,(R (R (R Z1815 u67 67) u97 97) u115 115),Z3394,Z5582⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7407 u119 119),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u112 Z2071 112),Z3658,(R Z6004 u105 105)⟩,⟨⟨(R u32 Z1209 32),(R (R Z7763 u119 119) u122 122),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u48 Z2408 48),Z4804,(R Z6590 u122 122)⟩⟩,⟨⟨⟨Z159,(R (R Z6878 u119 119) u122 122),Z159,Z159⟩,(R u32 Z1576 32),(R Z3078 u52 52),Z5305⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R (R (R Z7005 u6 6) u70 70) u119 119),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,(R (R Z1894 u33 33) u53 53),Z3455,Z5704⟩,⟨⟨(R u51 Z945 51),(R (R Z7473 u105 105) u125 125),(R u51 Z945 51),(R u51 Z945 51)⟩,Z2191,Z3725,(R (R (R Z6088 u6 6) u70 70) u119 119)⟩,⟨⟨Z1255,(R (R (R Z7829 u105 105) u119 119) u125 125),Z1255,Z1255⟩,(R u112 Z2475 112),Z5059,(R Z6688 u125 125)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z6922 u6 6) u70 70),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u96 Z1643 96),Z3226,Z5476⟩,⟨⟨(R Z641 u9 9),(R Z7078 u119 119),(R Z641 u9 9),(R Z641 u9 9)⟩,(R Z1950 u6 6),Z3522,Z5750⟩,⟨⟨(R u116 Z1022 116),(R Z7539 u105 105),(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R u48 Z2261 48),Z3831,(R Z6324 u105 105)⟩,⟨(R u123 Z1395 123),(R u116 Z2673 116),Z5104,(R (R Z6721 u6 6) u70 70)⟩⟩,⟨⟨⟨(R Z348 u67 67),(R (R (R Z6948 u6 6) u70 70) u89 89),(R Z348 u67 67),(R Z348 u67 67)⟩,(R (R Z1736 u33 33) u50 50),Z3322,Z5540⟩,⟨⟨Z736,Z7298,Z736,Z736⟩,Z2016,Z3591,Z5852⟩,⟨⟨Z1148,(R Z7689 u89 89),Z1148,Z1148⟩,(R (R Z2346 u105 105) u125 125),Z3873,(R Z6500 u89 89)⟩,⟨(R u96 Z1450 96),Z2780,Z5183,Z6779⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z6840,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u32 Z1530 32),Z2962,Z5263⟩,⟨⟨Z519,(R (R (R (R Z6988 u6 6) u70 70) u89 89) u119 119),Z519,Z519⟩,(R Z1843 u52 52),Z3424,Z5603⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z7435 u89 89),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3668,(R Z6026 u125 125)⟩,⟨⟨(R u32 Z1218 32),(R Z7775 u125 125),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u112 Z2432 112),Z4903,(R Z6600 u125 125)⟩⟩,⟨⟨⟨Z184,(R (R Z6888 u6 6) u70 70),Z184,Z184⟩,(R u32 Z1582 32),Z3121,Z5362⟩,⟨⟨Z590,(R (R (R Z7012 u6 6) u70 70) u119 119),Z590,Z590⟩,Z1901,Z3467,Z5720⟩,⟨⟨(R Z957 u17 17),(R Z7500 u125 125),(R Z957 u17 17),(R Z957 u17 17)⟩,(R Z2214 u59 59),Z3760,Z6120⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R u112 Z2479 112),Z5065,(R (R Z6697 u119 119) u125 125)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R (R Z6928 u6 6) u70 70) u119 119),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u96 Z1650 96),Z3264,Z5486⟩,⟨⟨(R Z666 u73 73),(R Z7100 u105 105),(R Z666 u73 73),(R Z666 u73 73)⟩,Z1971,Z3540,Z5794⟩,⟨⟨Z1036,(R Z7580 u89 89),Z1036,Z1036⟩,Z2295,Z3854,Z6372⟩,⟨(R Z1407 u89 89),(R u116 (R (R Z2677 u114 114) u115 115) 116),Z5137,(R (R (R Z6727 u6 6) u70 70) u119 119)⟩⟩,⟨⟨⟨Z360,(R (R (R Z6952 u6 6) u70 70) u105 105),Z360,Z360⟩,(R (R Z1759 u97 97) u114 114),Z3327,Z5558⟩,⟨⟨Z740,Z7311,Z740,Z740⟩,Z2025,Z3616,Z5865⟩,⟨⟨(R u21 Z1164 21),(R (R Z7704 u89 89) u125 125),(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u48 Z2352 48),Z3878,(R (R Z6524 u89 89) u122 122)⟩,⟨Z1478,(R u51 Z2792 51),Z5189,(R Z6792 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),Z6798,(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97)⟩,(R u21 Z1486 21),(R u51 Z2804 51),Z5217⟩,⟨⟨Z404,(R (R Z6962 u6 6) u70 70),Z404,Z404⟩,(R u51 Z1773 51),Z3337,Z5571⟩,⟨⟨Z773,(R Z7370 u105 105),Z773,Z773⟩,(R u48 Z2047 48),Z3632,(R Z5951 u125 125)⟩,⟨⟨(R Z1195 u85 85),(R (R (R Z7727 u89 89) u119 119) u122 122),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u112 Z2375 112),Z3885,(R Z6556 u119 119)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z6853 u122 122),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u32 Z1535 32),(R u123 Z3032 123),Z5272⟩,⟨⟨(R Z538 u9 9),(R (R (R Z6994 u6 6) u70 70) u105 105),(R Z538 u9 9),(R Z538 u9 9)⟩,(R u116 Z1850 116),Z3439,Z5652⟩,⟨⟨Z920,Z7453,Z920,Z920⟩,Z2141,Z3699,(R (R Z6046 u6 6) u70 70)⟩,⟨⟨(R u96 Z1235 96),(R (R Z7795 u122 122) u125 125),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u48 Z2457 48),Z4932,(R Z6628 u125 125)⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R (R Z6894 u6 6) u70 70) u105 105),(R Z189 u67 67),(R Z189 u67 67)⟩,(R u96 Z1607 96),Z3176,Z5423⟩,⟨⟨Z618,(R (R (R (R Z7021 u6 6) u70 70) u105 105) u125 125),Z618,Z618⟩,(R (R Z1923 u97 97) u117 117),Z3496,Z5737⟩,⟨⟨Z989,Z7522,Z989,Z989⟩,(R u123 Z2235 123),Z3787,(R Z6160 u122 122)⟩,⟨(R Z1333 u10 10),(R u112 Z2487 112),Z5071,(R (R Z6708 u122 122) u125 125)⟩⟩,⟨⟨⟨Z309,(R (R Z6936 u6 6) u70 70),Z309,Z309⟩,(R u96 Z1657 96),(R u112 (R u96 Z3300 96) 112),Z5508⟩,⟨⟨(R Z694 u10 10),Z7129,(R Z694 u10 10),(R Z694 u10 10)⟩,Z1989,Z3560,Z5813⟩,⟨⟨(R u21 Z1096 21),(R Z7605 u105 105),(R u21 Z1096 21),(R u21 Z1096 21)⟩,Z2314,Z3863,Z6416⟩,⟨(R u32 Z1426 32),Z2748,Z5144,(R Z6741 u105 105)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z6805 u125 125),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1516 u85 85) u125 125),Z2843,Z5242⟩,⟨⟨(R u74 Z498 74),(R (R (R Z6968 u6 6) u70 70) u122 122),(R u74 Z498 74),(R u74 Z498 74)⟩,(R Z1787 u33 33),Z3385,Z5579⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z7402,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u112 Z2061 112),Z3641,Z5996⟩,⟨⟨(R Z1199 u119 119),(R Z7744 u119 119),(R Z1199 u119 119),(R Z1199 u119 119)⟩,(R u48 Z2404 48),Z4763,Z6572⟩⟩,⟨⟨⟨Z146,(R (R Z6865 u105 105) u119 119),Z146,Z146⟩,(R u32 Z1573 32),Z3052,Z5298⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R (R Z7001 u6 6) u70 70),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,(R u116 Z1860 116),Z3449,Z5679⟩,⟨⟨(R (R Z933 u81 81) u114 114),(R Z7460 u125 125),(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,(R u74 Z2180 74),Z3706,(R (R Z6064 u6 6) u70 70)⟩,⟨⟨(R u96 Z1244 96),(R (R Z7814 u119 119) u125 125),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u48 Z2471 48),Z5056,(R Z6676 u119 119)⟩⟩,⟨⟨⟨Z194,(R (R Z6918 u6 6) u70 70),Z194,Z194⟩,(R u32 Z1633 32),(R (R Z3207 u122 122) u125 125),Z5453⟩,⟨⟨Z632,Z7054,Z632,Z632⟩,Z1929,Z3514,Z5746⟩,⟨⟨Z1018,(R Z7535 u119 119),Z1018,Z1018⟩,(R u48 Z2254 48),Z3828,(R Z6308 u89 89)⟩,⟨Z1374,(R (R (R u51 Z2600 51) u52 52) u59 59),Z5091,(R (R Z6717 u6 6) u70 70)⟩⟩,⟨⟨⟨Z330,(R (R (R Z6943 u6 6) u70 70) u122 122),Z330,Z330⟩,Z1725,Z3317,Z5534⟩,⟨⟨(R Z721 u70 70),(R (R Z7154 u105 105) u119 119),(R Z721 u70 70),(R Z721 u70 70)⟩,Z1997,Z3572,Z5833⟩,⟨⟨(R Z1143 u85 85),(R (R Z7627 u119 119) u122 122),(R Z1143 u85 85),(R Z1143 u85 85)⟩,(R Z2343 u105 105),Z3869,(R Z6440 u122 122)⟩,⟨(R u96 Z1440 96),Z2774,Z5152,Z6764⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z6829 u89 89),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R u32 Z1521 32),(R Z2890 u119 119),Z5259⟩,⟨⟨(R u74 (R Z510 u73 73) 74),(R (R (R Z6984 u6 6) u70 70) u89 89),(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,(R (R (R Z1817 u67 67) u97 97) u115 115),Z3395,Z5585⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z7408 u122 122),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R u112 Z2074 112),Z3661,(R Z6014 u119 119)⟩,⟨⟨(R u32 Z1210 32),(R (R Z7765 u119 119) u125 125),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u48 Z2411 48),Z4848,(R Z6592 u122 122)⟩⟩,⟨⟨⟨Z164,(R (R Z6880 u119 119) u125 125),Z164,Z164⟩,(R u32 Z1578 32),Z3108,Z5306⟩,⟨⟨Z565,(R (R (R Z7006 u6 6) u70 70) u122 122),Z565,Z565⟩,(R (R Z1896 u33 33) u53 53),Z3456,Z5706⟩,⟨⟨(R u51 Z954 51),(R (R Z7483 u119 119) u122 122),(R u51 Z954 51),(R u51 Z954 51)⟩,Z2193,Z3756,(R (R (R Z6092 u6 6) u70 70) u122 122)⟩,⟨⟨(R (R Z1275 u9 9) u17 17),(R (R (R Z7831 u105 105) u122 122) u125 125),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,(R u112 Z2476 112),Z5062,(R (R Z6689 u119 119) u122 122)⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),(R (R Z6923 u6 6) u70 70),(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,(R u96 Z1645 96),(R Z3234 u59 59),Z5477⟩,⟨⟨(R Z643 u9 9),Z7085,(R Z643 u9 9),(R Z643 u9 9)⟩,Z1953,Z3524,Z5751⟩,⟨⟨(R u116 Z1024 116),(R Z7542 u119 119),(R u116 Z1024 116),(R u116 Z1024 116)⟩,Z2266,Z3832,Z6332⟩,⟨Z1403,(R u116 Z2674 116),Z5110,(R (R Z6722 u6 6) u70 70)⟩⟩,⟨⟨⟨(R Z349 u67 67),(R (R Z6949 u6 6) u70 70),(R Z349 u67 67),(R Z349 u67 67)⟩,(R (R Z1737 u33 33) u50 50),Z3323,Z5541⟩,⟨⟨Z737,(R Z7306 u125 125),Z737,Z737⟩,Z2018,Z3613,Z5859⟩,⟨⟨(R u21 Z1160 21),(R (R Z7690 u89 89) u105 105),(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R (R Z2347 u105 105) u125 125),Z3874,(R Z6504 u89 89)⟩,⟨(R u96 Z1456 96),(R (R Z2781 u114 114) u117 117),Z5184,Z6784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z6844 u119 119),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u32 Z1531 32),Z2965,Z5264⟩,⟨⟨Z529,(R (R (R (R Z6989 u6 6) u70 70) u89 89) u122 122),Z529,Z529⟩,(R Z1844 u52 52),Z3432,Z5607⟩,⟨⟨Z883,(R (R Z7437 u89 89) u105 105),Z883,Z883⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3670,(R (R Z6032 u6 6) u70 70)⟩,⟨⟨(R u32 Z1219 32),(R (R Z7778 u105 105) u119 119),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u112 Z2434 112),Z4904,(R Z6604 u105 105)⟩⟩,⟨⟨⟨Z185,(R (R (R Z6890 u6 6) u70 70) u89 89),Z185,Z185⟩,(R u96 Z1599 96),(R (R Z3127 u53 53) u57 57),Z5368⟩,⟨⟨(R Z591 u10 10),(R (R (R Z7013 u6 6) u70 70) u122 122),(R Z591 u10 10),(R Z591 u10 10)⟩,(R (R Z1918 u97 97) u117 117),Z3488,Z5727⟩,⟨⟨Z967,(R Z7513 u89 89),Z967,Z967⟩,(R u123 Z2223 123),Z3761,Z6132⟩,⟨Z1307,(R u112 Z2480 112),Z5067,(R (R Z6699 u119 119) u125 125)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R (R Z6929 u6 6) u70 70) u122 122),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u96 Z1651 96),(R u48 (R u32 Z3274 32) 48),Z5487⟩,⟨⟨(R Z667 u73 73),(R Z7103 u119 119),(R Z667 u73 73),(R Z667 u73 73)⟩,(R Z1972 u70 70),Z3553,Z5805⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z7589,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,Z2302,Z3859,(R Z6388 u119 119)⟩,⟨(R u32 Z1414 32),(R u116 (R (R Z2678 u114 114) u115 115) 116),Z5138,(R (R (R Z6728 u6 6) u70 70) u122 122)⟩⟩,⟨⟨⟨(R Z377 u6 6),(R (R (R Z6955 u6 6) u70 70) u119 119),(R Z377 u6 6),(R Z377 u6 6)⟩,(R (R Z1761 u97 97) u114 114),Z3328,Z5562⟩,⟨⟨Z748,Z7312,Z748,Z748⟩,(R Z2027 u119 119),Z3617,Z5870⟩,⟨⟨Z1167,(R (R Z7705 u89 89) u105 105),Z1167,Z1167⟩,(R u48 Z2360 48),Z3879,(R (R Z6532 u89 89) u125 125)⟩,⟨(R u21 Z1480 21),(R u51 Z2794 51),Z5192,Z6793⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15741 ok15741)
